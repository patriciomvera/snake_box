import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 8560289152679581302844) (lf 57349)) (node (lf 125906229502117) (lf 8486529178191163850776) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 135802974158896) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110620845065368920025317422) (lf 6936642382528994508814) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 9298113862040845713436) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076869) (lf 9445363544462503018504) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547861) (lf 999877188910776334) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 319511) (lf 9150449846254446313516) (lf 319511) (lf 319511)) (node (lf 69825364418591) (lf 891787497708224520) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224522429) (lf 9445795896623801139220) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186381) (lf 1035945575126450262) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 1112497968739041288) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870067985174806694) (lf 738667309266403340) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260685) (lf 8560289139485441769508) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597573) (lf 3490139) (lf 1071984262045827140) (lf 1597573)) (node (lf 11745419427) (lf 7084306414808068325404) (lf 11745419427) (lf 11745419427)) (node (lf 97926681115943859833552900) (lf 135805658841136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 70926084202601) (lf 8191048001141289992206) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 95668115988614) (lf 3277185) (lf 95668115988614) (lf 95668115988614)) (node (lf 91277957943850287122137102) (lf 756691606333358110) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215151126) (lf 6051198663690790535176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926620893241) (lf 8781713106670514438158) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 84122774184073) (lf 107213927350316) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361316282518) (lf 9372080991117006307372) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 2105567) (lf 8781641045777941495816) (lf 2105567) (lf 2105567)) (node (lf 115457138711704186634747966) (lf 8191201130125690634266) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882915351) (lf 139651063988336) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021045) (lf 135799081664524) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257893) (lf 1062926485121531916) (lf 15638257893) (lf 15638257893)) (node (lf 3178785) (lf 5906137136) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 8560289170271767347292) (lf 2483200005)) (node (lf 128104447402149) (lf 9297933718055750565916) (lf 128104447402149) (lf 128104447402149)) (node (lf 745549) (lf 130853897093188) (lf 745549) (lf 745549)) (node (lf 2056437) (lf 891790796242944014) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 810740299420041256) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241869851) (lf 8191047997842755108872) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 8781388850795878055956) (lf 17114833147) (lf 17114833147))) (node (node (lf 120409073885339) (lf 1026927929504596020) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 9298276011418640646208) (lf 12953526441) (lf 12953526441)) (node (lf 59930162274341) (lf 639588118806249484) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023808625) (lf 8560289133987883630618) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 532511) (lf 7822176175558769311768) (lf 532511) (lf 532511)) (node (lf 9298023808194401697948) (lf 98415820537870) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846282987) (lf 1062926485121695756) (lf 16846282987) (lf 16846282987)) (node (lf 3326257) (lf 127550328864816) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 15772115119) (lf 7822257242551085383708) (lf 15772115119) (lf 15772115119)) (node (lf 7315496973) (lf 1062971569863491678) (lf 7315496973) (lf 7315496973)) (node (lf 8121131109) (lf 9445579720543152078862) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 1144021518205829148) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 9150548923247225389096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718556701) (lf 74771354484744) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 8560136008302017871892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069845) (lf 1026927930309902400) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001394393243) (lf 1135043453861691504) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008066820260004) (lf 8559955859918876213260) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 17249050873) (lf 8707709969688055742500) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528357437477) (lf 9297969744653746339864) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 1062947928685772826) (lf 17114341567) (lf 17114341567)) (node (lf 139104127639781) (lf 8560280119092047478796) (lf 139104127639781) (lf 139104127639781)) (node (lf 3326269) (lf 1153051255569743920) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 990900775847247940) (lf 548869)) (node (lf 8412526037914533249156) (lf 9150620972045170425880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 120958292295728) (lf 140750441906360) (lf 140750441906360)) (node (lf 140203773485287) (lf 8117234003248553295886) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3020005381) (lf 3539321) (lf 3020005381) (lf 3020005381)) (node (lf 15906218149) (lf 9298185919634883772444) (lf 15906218149) (lf 15906218149)) (node (lf 102762974726248130400632900) (lf 639585917098639368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1152999578523074574) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 8412670155297269645356) (lf 1515687) (lf 1515687)) (node (lf 12913288357382309134366) (lf 1044909887320522760) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 139104127525053) (lf 846761396367917082) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 1135024766928781398) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 1112519958971924488) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731273498665) (lf 8191093036038052151308) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326223) (lf 9445777891021384646692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3277149) (lf 8707854103567829532742) (lf 1335443)) (node (lf 15503515783) (lf 756690506821730332) (lf 15503515783) (lf 15503515783)) (node (lf 12027736546106338197510) (lf 1112510066856788028) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722695729) (lf 9445426598155821203470) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95668115988614) (lf 878294296514854936) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384938639) (lf 9298023791147809767454) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 666607517547266056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643491687329514818043960) (lf 693635709696950292) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101165338640532) (lf 878300895061114926) (lf 101165338640532) (lf 101165338640532)) (node (lf 3825639449) (lf 9298023803242437673012) (lf 3825639449) (lf 3825639449)) (node (lf 6778806307) (lf 8707908112678497615880) (lf 6778806307) (lf 6778806307)) (node (lf 141304358887615) (lf 84668301475866) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218076303) (lf 5829873772398985314328) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 98415686647820) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712016101) (lf 7305757406889440149516) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 129749620391984) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 9445777921807710224476) (lf 10000343173)) (node (lf 828755251310133384) (lf 7895990175650529263644) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876611) (lf 120958292295768) (lf 876611) (lf 876611)) (node (lf 2056439) (lf 1044913185855242254) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 9297996775047603634216) (lf 7583703081) (lf 7583703081)) (node (lf 14832853203) (lf 738665108900970504) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 891794094777827348) (lf 17114816747) (lf 17114816747))) (node (node (lf 837756402579759250) (lf 1135014320561684532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 1035944470044786772) (lf 16711622825) (lf 16711622825)) (node (lf 107598678058756990325784612) (lf 8707502790911056789516) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926889590849) (lf 891802890870849572) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 532505) (lf 756688307798474776) (lf 532505) (lf 532505)) (node (lf 1564735) (lf 1112519959374577678) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 8117459182130410602508) (lf 1941613) (lf 1941613)) (node (lf 3473717) (lf 999920069864292400) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (node (lf 128655344107682) (lf 7822284264148849655836) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 5682227753418909384712) (lf 7449862223) (lf 7449862223)) (node (lf 8389566549) (lf 999877188910612494) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190661) (lf 954870333990141982) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 9150611973642008690728) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788972978204) (lf 999873890375565320) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 114852675792889672121417788) (lf 990873288056537108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946329101) (lf 1135014321366990912) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 135799081689100) (lf 1548349) (lf 1548349)) (node (lf 61029808365639) (lf 693631311650439180) (lf 61029808365639) (lf 61029808365639)) (node (lf 1157564759124410560) (lf 1062939679261229092) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88255274414894044227608610) (lf 7896071238244798824472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 135800692441124) (lf 12819226783) (lf 12819226783)) (node (lf 138554371817700) (lf 8560289126291302236172) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440961) (lf 1044938474622844988) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 129749620555844) (lf 286731)) (node (lf 2751782947) (lf 6641539521041959993372) (lf 2751782947) (lf 2751782947)) (node (lf 680003) (lf 135804584968240) (lf 680003) (lf 680003)) (node (lf 139654017663206) (lf 8781316789903305113614) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 94568470126724) (lf 3391869) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460010125) (lf 1116978477548830748) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960574963860) (lf 639585919782993928) (lf 120960574963860) (lf 120960574963860)) (node (lf 974935) (lf 8781641049076476379150) (lf 974935) (lf 974935))) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 9150548925446248644652) (lf 1466535) (lf 1466535)) (node (lf 17114587351) (lf 8707754990291166740488) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513899808129212) (lf 990876586591256602) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990878240020267148) (lf 1135032463510175844) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 95509714830349899919622172) (lf 639588120886624268) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66528037642341) (lf 9445471633052583362572) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 103359999082544) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3211615) (lf 9445795924111591833670) (lf 1089541)) (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 16576610372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111225898279995991999184944) (lf 7305649321597894688782) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 122889) (lf 878304192119652376) (lf 122889) (lf 122889)) (node (lf 3288719405) (lf 774711502401011752) (lf 3288719405) (lf 3288719405)) (node (lf 66526426865689) (lf 8707529810309797806088) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812360888) (lf 9445426601454356086804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 1035935128356700206) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 954868681635692608) (lf 8120705081) (lf 8120705081)) (node (lf 15772475619) (lf 9445795890026731372552) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106302) (lf 990876586591584282) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999886538786652302) (lf 7895909108658213191704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139101174472877) (lf 1112511163147206668) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117020816129425576) (lf 8560136003903971360780) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408169) (lf 990900775847247920) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 9445777922907221852254) (lf 11074183301)) (node (lf 1044936279962452104) (lf 9150368772665060474908) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925315) (lf 135805524607064) (lf 1925315) (lf 1925315)) (node (lf 2056403) (lf 846754799835119630) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 878307490923020316) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 8486367057400671240232) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 738665111585325064) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 1044916484390125588) (lf 16846119099) (lf 16846119099))) (node (node (lf 981886983952621714) (lf 1026927929907249210) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751533025091634) (lf 1035945569556414550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081112293) (lf 6051198665889813790732) (lf 134706081112293) (lf 134706081112293)) (node (lf 14167680482238152966208) (lf 1044925280483147812) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 1351843) (lf 7822194189957278826520) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 98416223518740) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930605) (lf 9445624755439914237964) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 1153042459476590640) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2751668233) (lf 3539313) (lf 2751668233) (lf 2751668233)) (node (lf 26941055082509) (lf 864776897878818844) (lf 26941055082509) (lf 26941055082509)) (node (lf 102157552558725185994768402) (lf 630578719186059272) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852433461) (lf 1152999578522910734) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 107212987826206) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 1134999473396514856) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353243) (lf 1152996279987863560) (lf 16980353243) (lf 16980353243)) (node (lf 141304224768189) (lf 9445624759837960749076) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6241361933) (lf 1026937276360065108) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311931) (lf 630578722608611336) (lf 68723839311931) (lf 68723839311931)) (node (lf 128108608643271) (lf 693631314334793740) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 990882084149723172) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552483) (lf 8412670144302153367576) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362575921) (lf 1112516662316040228) (lf 4362575921) (lf 4362575921)) (node (lf 138554371768492) (lf 8707908114877520871436) (lf 138554371768492) (lf 138554371768492)) (node (lf 3195205) (lf 999902477678215228) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 1062970465587003460) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 711654510547943452) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565911115702338) (lf 135805256138800) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1144045712696983726) (lf 693632412504244238) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 94568470126724) (lf 3408255) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062952877763625100) (lf 9372062967922403770396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 8707502788712033533960) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 8781650056275731136526) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 954870334929666092) (lf 5972893717) (lf 5972893717)) (node (lf 2023615) (lf 1116987273641852972) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 1071931485487562760) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023825007) (lf 1071941381091885082) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1302559) (lf 1135033563021803622) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 1112473779751305228) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196226605860044900) (lf 76971719917580) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195163) (lf 1062952873400696880) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 1062977062656868440) (lf 4630585349)) (node (lf 89464347826474012186542088) (lf 7822194192156302082076) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1908873) (lf 127555362160708) (lf 1908873) (lf 1908873)) (node (lf 958563) (lf 8707601871202370748430) (lf 958563) (lf 958563))) (node (node (lf 401421) (lf 1026927927625547800) (lf 401421) (lf 401421)) (node (lf 7583703087) (lf 9150368779262130241576) (lf 7583703087) (lf 7583703087)) (node (lf 1549304248486494232) (lf 6936669400828223897608) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2056315) (lf 8117306064141126238228) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 1144021519413788718) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 1035933474928508992) (lf 12953526453) (lf 12953526453)) (node (lf 59930430972003) (lf 639588116121894924) (lf 59930430972003) (lf 59930430972003)) (node (lf 2105473) (lf 1153006175592841242) (lf 2105473) (lf 2105473))) (node (node (lf 2080612377) (lf 7822131139562495524888) (lf 2080612377) (lf 2080612377)) (node (lf 139100905971869) (lf 1152998479011700748) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906726115) (lf 76971720081420) (lf 15906726115) (lf 15906726115)) (node (lf 3375405) (lf 1071965570347876400) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 4764917767) (lf 4764917767)) (node (lf 12550774947) (lf 7084360458003596869660) (lf 12550774947) (lf 12550774947)) (node (lf 7315497029) (lf 1062970470351863900) (lf 7315497029) (lf 7315497029)) (node (lf 1728691) (lf 8191201123528620867598) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237074) (lf 1035935127148740636) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466515) (lf 9371810772940340330536) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 8707601867903835865096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 846758098370002964) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 4093878299) (lf 1135014320964337722) (lf 4093878299) (lf 4093878299)) (node (lf 12819341499) (lf 9150621013826612281444) (lf 12819341499) (lf 12819341499)) (node (lf 1099008067021611234) (lf 7305577262904345001996) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002305) (lf 846766894463025188) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1859747) (lf 9371720692151699734552) (lf 1859747) (lf 1859747)) (node (lf 8523341855) (lf 1153019920830693396) (lf 8523341855) (lf 8523341855)) (node (lf 110016382146554406048989228) (lf 1062926485121859596) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440955) (lf 1062977062656868400) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10268778629) (lf 3539315) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416781) (lf 8412670146501176623132) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 8190984947447971807240) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 8707754993589701623822) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230220957885309060) (lf 878296496611885096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353181) (lf 8191201120230085984264) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 1153002877057957908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 1117009268907638868) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 98415417884680) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266394310) (lf 8707556834106585333772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326217) (lf 1153011673150980132) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 9298113859841822457880) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 135802302988336) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129856897071) (lf 9445804899425009385484) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342661) (lf 8191345264005464424508) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 8707863105269526151228) (lf 90117)) (node (lf 6641602578041397330052) (lf 1026904285441196056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 12013207600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332567638062) (lf 666610814739972110) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122891) (lf 3449251) (lf 122891) (lf 122891)) (node (lf 11068316686594672459788) (lf 9371900838335818137628) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 51133264076821) (lf 5460875831733246869512) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 1044913185855569934) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 954870334661230632) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 9298023798844391161900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12913288357382577635406) (lf 74772696825864) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 139104664527069) (lf 9445804903823055896596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 117655261069323) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 135798813556744) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 9445732855025110859812) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3178845) (lf 1153049056546455620) (lf 1204359)) (node (lf 15503515811) (lf 7822176177757792567324) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 140749501890608) (lf 1630279) (lf 1630279)) (node (lf 62129856913457) (lf 8559982882616152113166) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10604372102) (lf 3309953) (lf 10604372102) (lf 10604372102)) (node (lf 11745419407) (lf 9371702681051725103134) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951430) (lf 666607514862911496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943320) (lf 9445795893325266255886) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101715094446217) (lf 1116999921515298860) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 7084387492795500675124) (lf 1515577) (lf 1515577)) (node (lf 2105565) (lf 8707863076682223829000) (lf 2105565) (lf 2105565)) (node (lf 115457138711704186634616894) (lf 8560136011600552755226) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 1135043458626453624) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 1112492471449255948) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608659625) (lf 1071933684510490636) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326241) (lf 120952453627952) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 8707863122861712195676) (lf 4630683653)) (node (lf 101716168319113) (lf 9371720694350722990108) (lf 101716168319113) (lf 101716168319113)) (node (lf 876621) (lf 135805658841156) (lf 876621) (lf 876621)) (node (lf 2007267) (lf 78071231545358) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1144021517937393688) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 9297969753449839362088) (lf 7583703085) (lf 7583703085)) (node (lf 6376087579) (lf 8707556831907562078216) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 9445471637450629873684) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008776339) (lf 1035935128759353396) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 9372062987713613070400) (lf 12953526425) (lf 12953526425)) (node (lf 107598678076773038304280644) (lf 8117206980551277395980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023808577) (lf 9445795899922336022554) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 237593) (lf 7895963151853741735960) (lf 237593) (lf 237593)) (node (lf 9298023808194401632412) (lf 135799215882254) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1958123) (lf 1071933684510654476) (lf 1958123) (lf 1958123)) (node (lf 3375413) (lf 129749620555824) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (node (lf 102266259734690) (lf 8412553052910864777244) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989319) (lf 1112518865231642718) (lf 6375989319) (lf 6375989319)) (node (lf 8121131093) (lf 891790796243107854) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108525670547) (lf 878294296917508126) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568007182266614972436) (lf 9371909852132142661672) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492372788973043788) (lf 891787497708060680) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 68726792364093) (lf 8707709960891962720276) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 1035935129564659776) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325083) (lf 1144050653250650224) (lf 12819325083) (lf 12819325083)) (node (lf 1099008067021611172) (lf 8707529812508821061644) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304224751809) (lf 90165859614756) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528894308389) (lf 7822257240352062128152) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 98417296932900) (lf 12819325103) (lf 12819325103)) (node (lf 130307900350637) (lf 8707854071681992327180) (lf 130307900350637) (lf 130307900350637)) (node (lf 3350935) (lf 1153052355081388080) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3244363) (lf 1153030364848504900) (lf 90119)) (node (lf 8412526040113556504708) (lf 1116976278525575192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 120954265763888) (lf 1597507) (lf 1597507)) (node (lf 131407411994799) (lf 8191020979543525720078) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3020136461) (lf 3187075) (lf 3020136461) (lf 3020136461)) (node (lf 12684992653) (lf 9371972895929856196636) (lf 12684992653) (lf 12684992653)) (node (lf 121510330785941) (lf 6936615357632695353352) (lf 121510330785941) (lf 121510330785941)) (node (lf 991351) (lf 8191345238716696985614) (lf 991351) (lf 991351))) (node (node (lf 10671546503) (lf 107213658914856) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 954857686519414828) (lf 1515671) (lf 1515671)) (node (lf 14967070935) (lf 1062924286098440200) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513900345131228) (lf 84666959134746) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730837) (lf 1035953271707844708) (lf 121508719730837) (lf 121508719730837)) (node (lf 33538661785629) (lf 1153057303420731400) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642343) (lf 8560027917512914272268) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 9445795905419894161444) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3293533) (lf 9445723866517553774662) (lf 1597587)) (node (lf 1384489) (lf 9150341751067296202780) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1071960077420576828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 70926084186161) (lf 738668407435853838) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1006739465) (lf 878296495538143256) (lf 1006739465) (lf 1006739465)) (node (lf 131404458745999) (lf 8412670147600688250910) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526426882133) (lf 8117233999950018412552) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 693635711039127572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828746454143238280) (lf 878307492130979886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639541) (lf 9298023806540972556346) (lf 8120639541) (lf 8120639541)) (node (lf 7181492323) (lf 8781695088973470040072) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824383) (lf 999883785980379162) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606218043535) (lf 6641530511643681980440) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138589) (lf 135799081992204) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835899561) (lf 846753701665669132) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 130849266237488) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 8781713149551467921500) (lf 11074084997)) (node (lf 1044936279962468516) (lf 8412499009715336232988) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 135804450734168) (lf 876635) (lf 876635)) (node (lf 2023651) (lf 1062927584633159694) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1220629) (lf 1220629)) (node (lf 7583834161) (lf 7822284270745919422504) (lf 7583834161) (lf 7583834161)) (node (lf 16846135515) (lf 6936714436824497684488) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 81369766428692) (lf 17114816731) (lf 17114816731))) (node (node (lf 981871590655615122) (lf 1144021519816441908) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 1135023662652325972) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304034852) (lf 8781289767206029213708) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926889525313) (lf 90165859450916) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1297071879068287000) (lf 9150341748868272947224) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362592315) (lf 98416223191060) (lf 4362592315) (lf 4362592315)) (node (lf 68726792478765) (lf 8191246158425383026700) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522869) (lf 1044956066809086000) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124066) (lf 7896071240443822080028) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989263) (lf 6051162634893771505672) (lf 6375989263) (lf 6375989263)) (node (lf 8389566517) (lf 1044913185855406094) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136316053) (lf 963877533244899358) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 1035920280788975656) (lf 103915996881045) (lf 103915996881045)) (node (lf 105181121517887267174711324) (lf 1044909887320358920) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 114852675792886373586534460) (lf 1044916484390289428) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4093878293) (lf 1144021520621748288) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 135805524607027) (lf 35738222026805) (lf 35738222026805)) (node (lf 61029808136231) (lf 6936669403027247153164) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260675) (lf 1071946878650187812) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 864774698855563288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 98417297260580) (lf 17114325167) (lf 17114325167)) (node (lf 130307833233580) (lf 8707863078881247084556) (lf 130307833233580) (lf 130307833233580)) (node (lf 3522881) (lf 1062952873400762428) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 140746079010884) (lf 286739)) (node (lf 3154452519) (lf 7822131141761518780444) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 127550328561712) (lf 1630403) (lf 1630403)) (node (lf 131407344877742) (lf 9445399576558056931342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10470137988) (lf 3416479) (lf 10470137988) (lf 10470137988)) (node (lf 130304812884133) (lf 1134992876326748188) (lf 130304812884133) (lf 130304812884133)) (node (lf 134154714497172) (lf 8117206978352254140424) (lf 134154714497172) (lf 134154714497172)) (node (lf 2040055) (lf 9445723835731228196878) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 878297596391964716) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 9371909854331165917228) (lf 1466519) (lf 1466519)) (node (lf 14967038111) (lf 990866690986934280) (lf 14967038111) (lf 14967038111)) (node (lf 9335178535360133824700) (lf 999883785980215322) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873428) (lf 1144039662764933220) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 95509714830349899516968988) (lf 1112467182681440268) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 62129454227497) (lf 846753699786522636) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326229) (lf 990895278289027120) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3244383) (lf 1044956066809086040) (lf 872488965)) (node (lf 57727649128457) (lf 6641602571436743295004) (lf 57727649128457) (lf 57727649128457)) (node (lf 1908935) (lf 120958292295748) (lf 1908935) (lf 1908935)) (node (lf 13577380161132323209264) (lf 738668410120208398) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 401423) (lf 878307490654584856) (lf 401423) (lf 401423)) (node (lf 3288719401) (lf 6862972514117985091624) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248486510676) (lf 8781316786604770230280) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153058410315284664) (lf 738671705970737172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 32437673631771) (lf 107214061568046) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 9298113881832055013440) (lf 3825541145) (lf 3825541145)) (node (lf 15504007331) (lf 5460875833932270125068) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099733975230) (lf 999883785980543002) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459926) (lf 702645112269930520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472861) (lf 1112516660705427468) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 8707709956493916209164) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 999907975236206640) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3178861) (lf 9445795937305731367006) (lf 1105927)) (node (lf 11745468579) (lf 9297942725255005323292) (lf 11745468579) (lf 11745468579)) (node (lf 1925339) (lf 130853897093208) (lf 1925339) (lf 1925339)) (node (lf 2056371) (lf 7305757407988951777294) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 954870333855924252) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 864783494948585512) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 8117306057544056471560) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 1062930883168043028) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286173) (lf 1035935129162006586) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 1117010363386036310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307766132901) (lf 666609713886167052) (lf 130307766132901) (lf 130307766132901)) (node (lf 14167680481138641338432) (lf 1062939679261065252) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 15235063971) (lf 7895981166252251250712) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 990890334245060628) (lf 8523341883) (lf 8523341883)) (node (lf 68726792429613) (lf 990868890010189836) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 1044957166320730160) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061028098481635332) (lf 3359091) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416805) (lf 9298023790048298139676) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 7305541231908302716936) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 891790797451083790) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957885309074) (lf 1116999920575774750) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 1144006672785473576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853149) (lf 846751501300236296) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180253) (lf 990873288056700948) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241624093) (lf 1035944475614822484) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504365) (lf 1112466082901360648) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608643239) (lf 8117261023746805940236) (lf 128108608643239) (lf 128108608643239)) (node (lf 3383707) (lf 1044925280483475492) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063587) (lf 8486457120597125791768) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 1062947929356861476) (lf 70922862567473) (lf 70922862567473)) (node (lf 1957999) (lf 9445777877827245113356) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 1044938474623008828) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1153042459476590660) (lf 1106053)) (node (lf 11745435815) (lf 9150296715071022415900) (lf 11745435815) (lf 11745435815)) (node (lf 11953868503918561476612) (lf 129754385449008) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856946281) (lf 7305604285601620901902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 9372080982320913285148) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 8781289765007005958152) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 9445732842930482954254) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 963877534184423468) (lf 48929945329673) (lf 48929945329673)) (node (lf 1368215) (lf 1135001672419770412) (lf 1368215) (lf 1368215)) (node (lf 1144036915530088606) (lf 1152996279988191240) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023726687) (lf 1153006175592513562) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2080595983) (lf 1144040762276560998) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472891) (lf 76969236889612) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282160193960349040680) (lf 990868890009862156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244315) (lf 1071960072789655600) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1071984262045827160) (lf 1409392645)) (node (lf 89464347826477860678582280) (lf 8412490002516081475612) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15570878600) (lf 135805256138820) (lf 15570878600) (lf 15570878600)) (node (lf 811091) (lf 8781388847497343172622) (lf 811091) (lf 811091))) (node (node (lf 401417) (lf 1035935126880305176) (lf 401417) (lf 401417)) (node (lf 3288703017) (lf 9297942731852075089960) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 693629113969360904) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 8191093040436098662420) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421711769747) (lf 878304193998700596) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 1116998268758130752) (lf 12416622761) (lf 12416622761)) (node (lf 59930430971973) (lf 6936615359831718608908) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841401) (lf 8191345245313766752282) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 253981) (lf 6420223625954293252120) (lf 253981) (lf 253981)) (node (lf 139100905906333) (lf 1153057303689166860) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846266603) (lf 990868890010025996) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 1153030364848504880) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (node (lf 15772115117) (lf 7822230220953321111580) (lf 15772115117) (lf 15772115117)) (node (lf 5167947789) (lf 1071977669606621276) (lf 5167947789) (lf 5167947789)) (node (lf 9224480056518695862450) (lf 8560136005003482988558) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840616371454885892) (lf 107212853608476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 8412670153098246389800) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 8781388844198808289288) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 846758099712180244) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241361947) (lf 1144021520219095098) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559963) (lf 1117018059967430756) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074085041039229092) (lf 666609716570521612) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067257) (lf 8117414159328276348964) (lf 17249067257) (lf 17249067257))) (node (node (lf 1351717) (lf 7084360455804573614104) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 98416625844250) (lf 12953575611) (lf 12953575611)) (node (lf 110016824881924623630434348) (lf 1071933684510818316) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522875) (lf 1071984262045827120) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11342520453) (lf 3252619) (lf 11342520453) (lf 11342520453)) (node (lf 33538124849165) (lf 8486457122796149047324) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 8781541969884674048014) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 878297596123529256) (lf 5838675991) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 7084387488397454164012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103053717661) (lf 8707709954294892953608) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 8191345242015231868948) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 1135023667417153620) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 135798813229064) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394278) (lf 9445426597056309575692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178765) (lf 8191345250811324891172) (lf 3178765) (lf 3178765))) (node (node (lf 125905692598437) (lf 9371900836136794882072) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744829) (lf 12013043760) (lf 141300197744829) (lf 141300197744829)) (node (lf 69826572574767) (lf 5682263785514463297550) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162439) (lf 8560280145480326545468) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 9445732868219250393148) (lf 155653)) (node (lf 8412526040113757855906) (lf 9150611964845915668504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922748) (lf 16576610352) (lf 140750441922748) (lf 140750441922748)) (node (lf 110621361578709332299202606) (lf 7305577264003856629774) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 12684992677) (lf 1026906484464451612) (lf 12684992677) (lf 12684992677)) (node (lf 48933972254741) (lf 5682236760618164142088) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 1062927584633487374) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429659287) (lf 963877533915988008) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 9371810775139363586092) (lf 1515699) (lf 1515699)) (node (lf 12913148743045081579550) (lf 990866690986770440) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 139104664527037) (lf 738675004505620506) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730843) (lf 117660831318102) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 1112511162878771208) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129454243941) (lf 738667310608580620) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326221) (lf 8707908128071660404772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3195229) (lf 1153051255569743940) (lf 1335431)) (node (lf 11745419399) (lf 8412471988117571960860) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504854511682) (lf 140754065293360) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084202545) (lf 8707556835206096961550) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11678113926) (lf 878287699444989976) (lf 11678113926) (lf 11678113926)) (node (lf 12819226767) (lf 7084324430306089467934) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553951382) (lf 6936642379230459625480) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 9445804900524521013262) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828746454143238280) (lf 1135014320024813612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 9297996781644673400884) (lf 4362543157) (lf 4362543157)) (node (lf 17181688028) (lf 8781650052977196253192) (lf 17181688028) (lf 17181688028)) (node (lf 141304358985967) (lf 8707709964190497603610) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 87421577519247) (lf 1144050657881211000) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 135799081828364) (lf 139100906021037) (lf 139100906021037)) (node (lf 16712016103) (lf 1152998479011119116) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 122052099473456) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 8707908158857985982556) (lf 4630814725)) (node (lf 128105521160357) (lf 6862972507520915324956) (lf 128105521160357) (lf 128105521160357)) (node (lf 647235) (lf 1112510067527876678) (lf 647235) (lf 647235)) (node (lf 2007251) (lf 990869989521489934) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 878288799225069596) (lf 14161191059) (lf 14161191059)) (node (lf 4362477609) (lf 8412553059507934543912) (lf 4362477609) (lf 4362477609)) (node (lf 104576584825608357357961242) (lf 8781343808202534502408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 846758097833033748) (lf 16980599003) (lf 16980599003))) (node (node (lf 120407194820755) (lf 107214464221236) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 9372081002112122585152) (lf 16711688377) (lf 16711688377)) (node (lf 107598678076773038304280612) (lf 8190993956846249820172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023743041) (lf 846766893926055972) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 4362313753) (lf 8412471985918548705304) (lf 4362313753) (lf 4362313753)) (node (lf 9298010295745849426076) (lf 990890333842407438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1925347) (lf 1152998479011282956) (lf 1925347) (lf 1925347)) (node (lf 3391797) (lf 130849266401328) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3260783) (lf 10134610055) (lf 10134610055)) (node (lf 128654538801314) (lf 837755300114546716) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449731143) (lf 5239505895649074839560) (lf 7449731143) (lf 7449731143)) (node (lf 8121131061) (lf 78071231709198) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516339658901) (lf 878300893987373086) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 8486529186987256873000) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839352759550854397980) (lf 74772696662024) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 114852675792889672658419772) (lf 9445579723841686962196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237069837) (lf 107215269527616) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845856923) (lf 1144052852273938544) (lf 16845856923) (lf 16845856923)) (node (lf 1892455) (lf 9445399575458545303564) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 990882084149559332) (lf 17249050817) (lf 17249050817))) (node (node (lf 55528894341157) (lf 9297996766251510611992) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 98417297096740) (lf 12819325087) (lf 12819325087)) (node (lf 139104127639725) (lf 8781641047976964751372) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375425) (lf 990895278289092668) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 120952453791812) (lf 155655)) (node (lf 8412526040113757855876) (lf 1134990677303492632) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 565315) (lf 135804450734128) (lf 565315) (lf 565315)) (node (lf 140203773485231) (lf 8559955861018387841038) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5167751181) (lf 3219847) (lf 5167751181) (lf 5167751181)) (node (lf 15906349229) (lf 1035913683719208988) (lf 15906349229) (lf 15906349229)) (node (lf 134705007206549) (lf 639585918440816648) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 8560280120191559106574) (lf 1040503) (lf 1040503))) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 9150539918246993887276) (lf 2023609) (lf 2023609)) (node (lf 17114587355) (lf 1071931485487398920) (lf 17114587355) (lf 17114587355)) (node (lf 9445872513900345131196) (lf 891797393312710682) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730829) (lf 125357412712548) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 639588116323221516) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243881) (lf 8707601870102859120652) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195157) (lf 103358656905264) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3342685) (lf 9445732873716808532038) (lf 1597603)) (node (lf 26940786647049) (lf 9297915703657241051164) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909063) (lf 135802974158916) (lf 15503909063) (lf 15503909063)) (node (lf 70926084153393) (lf 6936714440123032567822) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 122893) (lf 878297595049787416) (lf 122893) (lf 122893)) (node (lf 1071961176664227982) (lf 7084324435803647606824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106603545) (lf 8191020976244990836744) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956283577) (lf 8117261028144852451348) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101165338640520) (lf 954870335063883822) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543145) (lf 7896161332227578953792) (lf 4362543145) (lf 4362543145)) (node (lf 15504023779) (lf 9445777875628221857800) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 1153006175592677402) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592719) (lf 7084252369413516525592) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472885) (lf 990890333708189708) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638241449) (lf 8117414146134136815628) (lf 15638241449) (lf 15638241449)) (node (lf 3326245) (lf 140746078847024) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 9445804943405474496604) (lf 10000375941)) (node (lf 1044928033423917192) (lf 8486285986010308657180) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99740291233317385855844362) (lf 135805256138840) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 2023635) (lf 1071934784022118414) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191848) (lf 7896071247040891846696) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832853147) (lf 738665110243147784) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 990873288056373268) (lf 17114816699) (lf 17114816699))) (node (node (lf 981886983952629915) (lf 878307492936286266) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 1144030862041284692) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307766132963) (lf 9445372553860781031436) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926621089857) (lf 990882084149395492) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1335331) (lf 9297915701458217795608) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 98416223354900) (lf 4362592303) (lf 4362592303)) (node (lf 68727060930661) (lf 8560181039900245147660) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 1062970465587003440) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 630578717843881992) (lf 7449731087) (lf 7449731087)) (node (lf 7852564565) (lf 1062927584633323534) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136348821) (lf 1026927928028200990) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460773) (lf 9150620980841263448104) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492372788570325020) (lf 1062924286098276360) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 141304224768237) (lf 1153002877057794068) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241361941) (lf 963886881576763476) (lf 6241361941) (lf 6241361941)) (node (lf 35738222026797) (lf 630578718045208584) (lf 35738222026797) (lf 35738222026797)) (node (lf 108203214782563847118798886) (lf 693631312992616460) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 1153011673150816292) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 9298023787849274884120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 990890335318802468) (lf 17114325151) (lf 17114325151)) (node (lf 138554371817644) (lf 8781650055176219508748) (lf 138554371817644) (lf 138554371817644)) (node (lf 3547567) (lf 1153024867290349628) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 999920069864292420) (lf 548883)) (node (lf 6912548903) (lf 7895918118056491204636) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 127555362160688) (lf 1728707) (lf 1728707)) (node (lf 139654017663150) (lf 693632411162066958) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11543879812) (lf 3359103) (lf 11543879812) (lf 11543879812)) (node (lf 130303739076749) (lf 1144000075715706908) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 8190993954647226564616) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089207) (lf 8560289127390813863950) (lf 2089207) (lf 2089207))) (node (node (lf 48929945346057) (lf 878300894926897196) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564839) (lf 8486529189186280128556) (lf 1564839) (lf 1564839)) (node (lf 17114587295) (lf 999873890375893000) (lf 17114587295) (lf 17114587295)) (node (lf 9445872510601273245884) (lf 1044919782925008922) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 990895282651873420) (lf 126456924340326) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187765) (lf 1112470481216372748) (lf 106115557187765) (lf 106115557187765)) (node (lf 66527500738601) (lf 76970377740300) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490073) (lf 999902477677985840) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1062970465587003480) (lf 1409359877)) (node (lf 89464347826477860678582308) (lf 6862963500321660567580) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630345) (lf 135804450734148) (lf 1630345) (lf 1630345)) (node (lf 13577380161132188991536) (lf 8117306060842591354894) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 106505) (lf 954870333587488792) (lf 106505) (lf 106505)) (node (lf 62125695688745) (lf 7822203205952626606120) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549287205854937112) (lf 6051225685288554807304) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1121531563521933496) (lf 738671707312914452) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85232590831888008332066826) (lf 1116999921649516590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 9371900858127027437632) (lf 8120639529) (lf 8120639529)) (node (lf 8634112179769926238370) (lf 5682236762817187397644) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881518900173848766) (lf 1044919782925336602) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999903581552459918) (lf 9150287705672744402968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103915996946589) (lf 1112518859728715788) (lf 103915996946589) (lf 103915996946589)) (node (lf 7449976939) (lf 9445579719443640451084) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 1044943972181000240) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 9445804944504986124382) (lf 4764803079)) (node (lf 12550791341) (lf 9371729701549977747484) (lf 12550791341) (lf 12550791341)) (node (lf 15705260226) (lf 135805658841176) (lf 15705260226) (lf 15705260226)) (node (lf 1859795) (lf 846754801177296910) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 963877533110681628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 9150449844055423057960) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 8191093033839028895752) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 1071938082557001748) (lf 2072701) (lf 2072701))) (node (node (lf 1946378261) (lf 107214866874426) (lf 1946378261) (lf 1946378261)) (node (lf 11585104750433446281242) (lf 1144031961552912470) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 134705812644005) (lf 6936642381429482881036) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304359002361) (lf 1071946878650023972) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1368227) (lf 8412490000317058220056) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 1112510064172433428) (lf 4228243487) (lf 4228243487)) (node (lf 110016824881924623630630988) (lf 999876089399148556) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359035) (lf 1062971565098647600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350157) (lf 9371810766343270563868) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698586323) (lf 630578720528236552) (lf 14698586323) (lf 14698586323)) (node (lf 16712114405) (lf 8117459183229922230286) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230218758660702340) (lf 1135014319085289502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 6862999537914772619308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353237) (lf 846751502642413576) (lf 16980353237) (lf 16980353237)) (node (lf 139105067180221) (lf 1044916484390453268) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 116555749425163) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 806222407751811080) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407277777095) (lf 8191048000041778364428) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178761) (lf 1062939679261392932) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130211) (lf 954846691403137048) (lf 125905424130211) (lf 125905424130211)) (node (lf 8657575997) (lf 1071955128611618852) (lf 8657575997) (lf 8657575997)) (node (lf 62129856929839) (lf 8781713105571002810380) (lf 62129856929839) (lf 62129856929839)) (node (lf 3260741) (lf 1062952873400926268) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1153043558988234820) (lf 1204357)) (node (lf 11342766215) (lf 6346436651858344083484) (lf 11342766215) (lf 11342766215)) (node (lf 11953940561512599404548) (lf 135805524607024) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 70926084202605) (lf 693632413846421518) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3154370575) (lf 3473791) (lf 3154370575) (lf 3154370575)) (node (lf 61026184060943) (lf 6346436652957855711262) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232775721031) (lf 9445372551661757775880) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926621122649) (lf 8707908115977032499214) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5972893705) (lf 1026927928967725100) (lf 5972893705) (lf 5972893705)) (node (lf 2023591) (lf 1144008871808729132) (lf 2023591) (lf 2023591)) (node (lf 1827037) (lf 8560280116893024223240) (lf 1827037) (lf 1827037)) (node (lf 70927023726655) (lf 846761396904886298) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6375596059) (lf 136352529055856) (lf 6375596059) (lf 6375596059)) (node (lf 103916399665325) (lf 98415686320140) (lf 103916399665325) (lf 103916399665325)) (node (lf 13282196226605860028456) (lf 999876089398820876) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277083) (lf 1153024867290284080) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 1153051255569743960) (lf 2483134469)) (node (lf 89464347826477860678565896) (lf 774704905331245084) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 647245) (lf 129754385449028) (lf 647245) (lf 647245)) (node (lf 111830139851395718072385586) (lf 846754799298150414) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 107212585173016) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 9371729708147047514152) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376104027) (lf 693629115311538184) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 8560027921910960783380) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008792731) (lf 878307492533633076) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 1135012667536048192) (lf 12416622745) (lf 12416622745)) (node (lf 59930430971941) (lf 639588117464072204) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841393) (lf 8560280126788628873242) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 253977) (lf 6641584554839210524696) (lf 253977) (lf 253977)) (node (lf 7084401006900703232156) (lf 806225706689396750) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941739) (lf 999876089398984716) (lf 1941739) (lf 1941739)) (node (lf 3457327) (lf 120952453791792) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 12550791331) (lf 9297969746852769595420) (lf 12550791331) (lf 12550791331)) (node (lf 7315628109) (lf 1112519964609069148) (lf 7315628109) (lf 7315628109)) (node (lf 2007157) (lf 8707709957593427836942) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 1116999920441557020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 954855487496159272) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605909) (lf 9445471630853560107016) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492541) (lf 8117414150532183326740) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15944730714125) (lf 954870336271843392) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107355) (lf 1117019159479058534) (lf 12685107355) (lf 12685107355)) (node (lf 1062977070778040484) (lf 8117234002149041668108) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358969537) (lf 8191201135623248773156) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528088969251) (lf 7822230218754297856024) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 98416626008090) (lf 12953575599) (lf 12953575599)) (node (lf 110016824868412175078228012) (lf 1152998479011446796) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3277117) (lf 1153049056546455600) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11342651529) (lf 3375481) (lf 11342651529) (lf 11342651529)) (node (lf 59927477723173) (lf 954848890426392604) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 8707493781512778776584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 9445624756539425865742) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 466983) (lf 9297996777246626889772) (lf 466983) (lf 466983)) (node (lf 1135028616763703452) (lf 8781496930589865377800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653533) (lf 8560280123490093989908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186389) (lf 1144030866671910996) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 846775145363636232) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076843046387410583718) (lf 738667307924226060) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195149) (lf 8560280132286187012132) (lf 3195149) (lf 3195149))) (node (node (lf 125906229469349) (lf 963853890657894424) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728441) (lf 16576446512) (lf 141300197728441) (lf 141300197728441)) (node (lf 69826438324327) (lf 6051198666989325418510) (lf 69826438324327) (lf 69826438324327)) (node (lf 3211591) (lf 8707854098070271393852) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 8781695117560772362300) (lf 286725)) (node (lf 8412490009117514285188) (lf 1035911484695953432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 120952453488688) (lf 140750441922744) (lf 140750441922744)) (node (lf 110621361574202983892762670) (lf 666610816082149390) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 9150611967044938924060) (lf 11611185293) (lf 11611185293)) (node (lf 51132995510293) (lf 6051171642093026263048) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040562678857908) (lf 1071934784022446094) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 7896161321232462676012) (lf 1564857) (lf 1564857)) (node (lf 12913288357382577569822) (lf 999873890375729160) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 139104664395965) (lf 8560027925209495666714) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 1117010368419266646) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 1112516660436992008) (lf 68723839311917) (lf 68723839311917)) (node (lf 66527500755045) (lf 8117306059743079727116) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162383) (lf 8781695104366632828964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3244381) (lf 8560280150977884684358) (lf 1597575)) (node (lf 15503581351) (lf 8486258964412544385052) (lf 15503581351) (lf 15503581351)) (node (lf 12027664488512300269574) (lf 103366106054716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084186217) (lf 8781343811501069385742) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11678236815) (lf 878288798956634136) (lf 11678236815) (lf 11678236815)) (node (lf 16040452239) (lf 783713204097630238) (lf 16040452239) (lf 16040452239)) (node (lf 1108003719927611542) (lf 666607516205088776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445950812216) (lf 6051225691885624573972) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84122707067016) (lf 1144021519279570988) (lf 84122707067016) (lf 84122707067016)) (node (lf 3825639465) (lf 7822284277342989189172) (lf 3825639465) (lf 3825639465)) (node (lf 6913040483) (lf 9445732839631948070920) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887647) (lf 9445579727140221845530) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014032031887) (lf 1144052856904466556) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 1112497969007476748) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257833) (lf 846753700323491852) (lf 15638257833) (lf 15638257833)) (node (lf 3195173) (lf 127550328700976) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 8781695135152958406748) (lf 9463472261)) (node (lf 128104447385737) (lf 7822203199355556839452) (lf 128104447385737) (lf 128104447385737)) (node (lf 745551) (lf 1112518863621029958) (lf 745551) (lf 745551)) (node (lf 2007219) (lf 999877188910448654) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 837761897184313384) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967087323) (lf 9445426594857286320136) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 81368424251412) (lf 16980598971) (lf 16980598971))) (node (node (lf 120409073901723) (lf 1116999922052169780) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 1026937270790029396) (lf 12416524441) (lf 12416524441)) (node (lf 107598382910851810972958756) (lf 8559928838321111941132) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889590897) (lf 90164517273636) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 532509) (lf 8486258962213521129496) (lf 532509) (lf 532509)) (node (lf 9298023808193998979228) (lf 1071955127135223822) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056427) (lf 891789697939456012) (lf 2056427) (lf 2056427)) (node (lf 3424565) (lf 140746079010864) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124076) (lf 9297996768450533867548) (lf 128655344124076) (lf 128655344124076)) (node (lf 5302181903) (lf 5460866824533992112136) (lf 5302181903) (lf 5302181903)) (node (lf 8389566565) (lf 990869989521653774) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108525703317) (lf 878307491057238046) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 1026913081534218280) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492372788973043740) (lf 990866690986606600) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 81369766592532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569883) (lf 1116999922857476160) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 9372081032898448162936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029942616135) (lf 6051225687487578062860) (lf 61029942616135) (lf 61029942616135)) (node (lf 17249018049) (lf 1044925280483311652) (lf 17249018049) (lf 17249018049))) (node (node (lf 88253503491431971867082756) (lf 7822284261949826400280) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 90167939989540) (lf 17114325179) (lf 17114325179)) (node (lf 139104127590573) (lf 9445723834631716569100) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408193) (lf 999902477678051388) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286727) (lf 3293515) (lf 127550328864836) (lf 286727)) (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 122057803939888) (lf 581699) (lf 581699)) (node (lf 140203773452463) (lf 8707529813608332689422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017453136196747268) (lf 3375485) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906218125) (lf 9150620974244193681436) (lf 15906218125) (lf 15906218125)) (node (lf 134155184283858) (lf 7305550239107557474312) (lf 134155184283858) (lf 134155184283858)) (node (lf 974951) (lf 8707854072781503954958) (lf 974951) (lf 974951))) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 9371900847131911159852) (lf 1564851) (lf 1564851)) (node (lf 14967070879) (lf 1152996279988027400) (lf 14967070879) (lf 14967070879)) (node (lf 9445872513900345000124) (lf 84668301312026) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 846763051944411276) (lf 1117018065000661092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570810909) (lf 806222408020246540) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500754985) (lf 8781388846397831544844) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227925) (lf 891816085010481200) (lf 3227925) (lf 3227925)))) (node (node (node (lf 873787397950718084) (lf 3162463) (lf 8707908146763358076998) (lf 873787397950718084)) (node (lf 57727649128485) (lf 9371702679952213475356) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503777927) (lf 12013207620) (lf 15503777927) (lf 15503777927)) (node (lf 13577380161132323242088) (lf 738668408778031118) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3288457229) (lf 878300893584719896) (lf 3288457229) (lf 3288457229)) (node (lf 26941189365801) (lf 8412490009113151242280) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882073) (lf 8559955857719852957704) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284712) (lf 8191048004439824875540) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165338624136) (lf 1026927929101942830) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362543129) (lf 8412670166292385923136) (lf 4362543129) (lf 4362543129)) (node (lf 15772459235) (lf 8781713103371979554824) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 9445624763136495632410) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 855771350710796430) (lf 7822122132363240767512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557073053) (lf 1112510063635562508) (lf 106115557073053) (lf 106115557073053)) (node (lf 16712016041) (lf 8191201122429109239820) (lf 16712016041) (lf 16712016041)) (node (lf 3375401) (lf 108857557303344) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 8707908159957497610334) (lf 11074117765)) (node (lf 1044936279962468488) (lf 783712104586002460) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794243) (lf 129754385449048) (lf 1794243) (lf 1794243)) (node (lf 2056419) (lf 1152999578522746894) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 8412580081105698816040) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 7305649318299359805448) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 999880487445331988) (lf 16846250171) (lf 16846250171))) (node (node (lf 981886983818403986) (lf 954870335869190202) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 9372081013107238862932) (lf 1531963) (lf 1531963)) (node (lf 130307497681061) (lf 5682263784414951669772) (lf 130307497681061) (lf 130307497681061)) (node (lf 14167680482238421401664) (lf 999889283538354212) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 11208532131) (lf 9371702677753190219800) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 135799618699284) (lf 4362592287) (lf 4362592287)) (node (lf 62129722662957) (lf 8707754992490189996044) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408183) (lf 1071977664975962160) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 8486367050803601473564) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 6936606350433440595976) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 1071934784022282254) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641530511650192507012) (lf 1035935127282958366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 1116985074618597416) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853205) (lf 1071931485487235080) (lf 14832853205) (lf 14832853205)) (node (lf 141304224768221) (lf 8117459186528457113620) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4093878285) (lf 1026937269984591883) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026781) (lf 806221308240166920) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407277777123) (lf 7305604284502109274124) (lf 131407277777123) (lf 131407277777123)) (node (lf 3514795) (lf 9445624768634053771300) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608580) (lf 7896161310237346398232) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 1044933530847346724) (lf 1581121) (lf 1581121)) (node (lf 1135037413930598572) (lf 9445732841830971326476) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178821) (lf 8707755018878469062716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 1044956066809086020) (lf 548899)) (node (lf 6912598055) (lf 8412426952121298173980) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 127551335628848) (lf 1859779) (lf 1859779)) (node (lf 139654017630382) (lf 6936669404126758780942) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11544002701) (lf 3383707) (lf 11544002701) (lf 11544002701)) (node (lf 130304812884109) (lf 9298275991627431346204) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283796) (lf 8559928836122088685576) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023655) (lf 8707863079980758712334) (lf 2023655) (lf 2023655))) (node (node (lf 1677893641) (lf 878307491996762156) (lf 1677893641) (lf 1677893641)) (node (lf 1564823) (lf 1026915280557473836) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 1062924286098604040) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 1062934181702926362) (lf 2089087) (lf 2089087))) (node (node (lf 990895282651824268) (lf 1117019164512288870) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557187757) (lf 806229005090111500) (lf 106115557187757) (lf 106115557187757)) (node (lf 66528037642281) (lf 891789696731316236) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162395) (lf 1044938474622779440) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 1044957166320730200) (lf 2483101701)) (node (lf 89464347790445215167578120) (lf 7084324429206577840156) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15637995657) (lf 135804584968260) (lf 15637995657) (lf 15637995657)) (node (lf 1007733) (lf 8560027918612425900046) (lf 1007733) (lf 1007733))) (node (node (lf 3288440841) (lf 963877532842246168) (lf 3288440841) (lf 3288440841)) (node (lf 4362477615) (lf 8412499016312405999656) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248486510616) (lf 693629112627183624) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153058410315186360) (lf 738671708655091732) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897477251082) (lf 1135014320159031342) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639513) (lf 9298185939426093072448) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 6051171644292049518604) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 1062934181703254042) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552427150) (lf 6198817661073102192664) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971885) (lf 1152998479011143692) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040960235) (lf 891789696731480076) (lf 16040960235) (lf 16040960235)) (node (lf 3522857) (lf 1062958370958917680) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 9445795942803289505896) (lf 4764852231)) (node (lf 15772016813) (lf 6862999529118679597084) (lf 15772016813) (lf 15772016813)) (node (lf 6241755205) (lf 1112511168515915868) (lf 6241755205) (lf 6241755205)) (node (lf 1859763) (lf 8117414147233648443406) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 1026927927893983260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 9298023796645367906344) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 8560027915313891016712) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607277) (lf 1153002877057630228) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1946378253) (lf 1116999922454822970) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751532957909018) (lf 1035953266137808996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134706081079461) (lf 666609715228344332) (lf 134706081079461) (lf 134706081079461)) (node (lf 17249067261) (lf 1153011673150652452) (lf 17249067261) (lf 17249067261))) (node (node (lf 15235080355) (lf 9150359763266782461976) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 1112518860265586708) (lf 8523341871) (lf 8523341871)) (node (lf 110016824881924623630630956) (lf 1044912086343942156) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1153043558988234800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268778631) (lf 3506547) (lf 10268778631) (lf 10268778631)) (node (lf 59927477755949) (lf 7896161312436369653788) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 8117197971152999383048) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 8560181040999756775438) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230220957683957892) (lf 1144021518340046878) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 7084360466799689891884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803997) (lf 8117414143935113560072) (lf 14832803997) (lf 14832803997)) (node (lf 139105067049149) (lf 1062930883168370708) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 116561319690324) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 1112470480947937288) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407143297191) (lf 8559982881516640485388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260681) (lf 1071946878650351652) (lf 3260681) (lf 3260681))) (node (node (lf 125905692565667) (lf 9150539907251877609496) (lf 125905692565667) (lf 125905692565667)) (node (lf 8657575985) (lf 103366105989168) (lf 8657575985) (lf 8657575985)) (node (lf 69826572574823) (lf 9445795892225754628108) (lf 69826572574823) (lf 69826572574823)) (node (lf 3293509) (lf 1153024867290513468) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1062977062656868420) (lf 1335429)) (node (lf 15503532199) (lf 6420223628153316507676) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 130853897093168) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856946225) (lf 8117261024846317568014) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81605370723245044522893318) (lf 3539327) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11142328850567662002214) (lf 6420223629252828135454) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 48934106488855) (lf 5682263782215928414216) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621024345) (lf 8781695092272004923406) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054252196339615170568) (lf 1035935128222482476) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2023575) (lf 9372062976718496792620) (lf 2023575) (lf 2023575)) (node (lf 17248805085) (lf 8707854069482969071624) (lf 17248805085) (lf 17248805085)) (node (lf 115457138711704186634747998) (lf 8117414153830718210074) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6375596047) (lf 138551552344176) (lf 6375596047) (lf 6375596047)) (node (lf 103916399665309) (lf 76973800292364) (lf 103916399665309) (lf 103916399665309)) (node (lf 136904835916005) (lf 1044912086343614476) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326235) (lf 108856349327408) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 1153052355081388120) (lf 4630618117)) (node (lf 92919941079177) (lf 9150359765465805717532) (lf 92919941079177) (lf 92919941079177)) (node (lf 630851) (lf 135805524607044) (lf 630851) (lf 630851)) (node (lf 2023669) (lf 78069889368078) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1116999920173121560) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 8412526037910170271784) (lf 4362477613) (lf 4362477613)) (node (lf 8255152219) (lf 8117261021547782684680) (lf 8255152219) (lf 8255152219)) (node (lf 8523833403) (lf 8707601874500905631764) (lf 8523833403) (lf 8523833403))) (node (node (lf 120407194837147) (lf 954870335466537012) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 1144019866925006912) (lf 16711622837) (lf 16711622837)) (node (lf 57731139018789) (lf 7305550241306580729868) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841345) (lf 8707854079378573721626) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4362330137) (lf 7084306412609045069848) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808194401697964) (lf 806229005224329230) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040943843) (lf 1044912086343778316) (lf 16040943843) (lf 16040943843)) (node (lf 3211569) (lf 122052099637296) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 15772016803) (lf 7084387479601361141788) (lf 15772016803) (lf 15772016803)) (node (lf 6241755149) (lf 1044957171353976926) (lf 6241755149) (lf 6241755149)) (node (lf 8389599349) (lf 8781496933888400261134) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 963862686750916648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605853) (lf 846751500763267080) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889361469) (lf 8191201126827155750932) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025429) (lf 963877535526600768) (lf 33537051025429) (lf 33537051025429)) (node (lf 16845873339) (lf 1144040757645934694) (lf 16845873339) (lf 16845873339)) (node (lf 1099005867797004452) (lf 8191020978444014092300) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 17249067201) (lf 8560136017098110894116) (lf 17249067201) (lf 17249067201))) (node (node (lf 29140078370853) (lf 9150395792063801491480) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 135800021352474) (lf 12953575583) (lf 12953575583)) (node (lf 110016824881924623227781164) (lf 8191345237617185357836) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3309885) (lf 1071986461069115440) (lf 3309885) (lf 3309885)))) (node (node (node (lf 756688309476966532) (lf 3408249) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403915789) (lf 9150539909450900865052) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 8781280757807751200776) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 990869989521817614) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 878304193193394216) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 864785693971841068) (lf 516135) (lf 516135)) (node (lf 1826911) (lf 9445579717244617195528) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 8707854076080038838292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572230805) (lf 1026938375871692886) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 1112492471180820488) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076870068535266164902) (lf 6936714439023520940044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 8707854084876131860516) (lf 3244301) (lf 3244301))) (node (node (lf 125905424130181) (lf 9371909843336049639448) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624304824) (lf 108863664209968) (lf 106115624304824) (lf 106115624304824)) (node (lf 69826438291503) (lf 666610813397794830) (lf 69826438291503) (lf 69826438291503)) (node (lf 3227975) (lf 9445723861019995635772) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p32834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a3e7cda70a7636c23bcc7e30ef10c0e37184e8841b0c0c31e88750f9d0816106801f0409467e03382a9014946760d28320a337132432d47d386061fb43e94799911a1e628b8c2a722e146461a083fe9e3f134c0d491909ad73c7c6b5815b1b593c7e0ab81711e3d1df6446877ca33302ec67d5197882a11528cacfe50db63fb28c9c4cd08a941ae16a906a888b010c2238445087a121c275841b105320a443387f4a32345ac0a5518f8d961cca8c6c6e30bb5462e12b8454a3130a94190518780ba012403f5185817237ba8c1d16702490d9e16a83e506cd46061308454a2ff05bc0ac81731ae545f615380a8a28f06a48a350a78d26429a8bdc2d506cd45e615385c304c945de36e86e31d2545d632d85bf082e11523cbc79701ae222c3c55173817231fa441c1d104d1129e34c84a69093220c42447c18fc61f028b8c5c30c2945be026817b018603da8b6c15122d7008c051515b854e170c8ad47a18f2e1e840e55141854e45028b4c02708a944ce0d491328f1b22343c65167862e0ffa8b2c101217d1e3e43d878ea2c71e5c44587eea2c30744104515f882e171422a515d8b8e171432d47a191161e823d1c7e30f45442634c91088b7f17042df865aa2b709ac01280a8a2b300ac22a51578e4e18528aac04f050e02628a9c4170cb545462e18454a29f0744101514d86860ffa8a5c2a72293017405251478146006c04950bb850e42ea89ec04f03a244f23eec8670fb91e163f18784a28b00940525143854e0292412c88d104945062e1826b005a115289fd09709d144f61438202a2770a9c2e190cea27305cc274471581861c5289bc05d014544d62e1826aa267030c898c4d3029515d62ba8612909f213c20e512f8eda1fda3cec8670f3944b60e88298a257074413546f18de21bec32d51298a7a3d8a893c1d1040d44962ed912390b620aa890c2d905ae00ba837d06f0bb5447e10a905890b720dc42d511d868e04b288dc1090949437e34a83e721bd1cce34a8732a2330d2412751178d761a3439e85fb0e41445616980e5067a0bda408c811089943ce1f084008d671a4c35950af8d2642ba35bc6930d6d2256879889490ab223442a507f8d2641fa870d0e105c1444e1a5907ea22305c4788435385a20d4a44bc8971129443e26181a30269443618b84068fe322343f8510b826a41c43bd50af8b5e42ba884c473094d441e3c287e30ff106be18d81ae8f8f220c3e3510581a20b823eac8970fa9440e0b28eaaa203087c2be50ff9aae055c75550fd8a9a196a775c0d11dd543ee0da82e0a1f31a4c2d586b0a1bb1a4c86e50f787be101a40bc6510e1d1f2e1f5861289431a2c33184a10d5243cc40b47718ee21f2a170c2cf05c1205634a86c10e5d1dbe4498814823f1dbc08f50f585a60eb419c867f05ed43ce44b887ca1df0cd434590ee8f6b21bc3da50f18fd222064418880910f19ec38742a1813a0a823b7c76f110d0bee16982faa1df08ec35490ed8f6a21bc44250eb866a1a2c167866503be1aa416f81b58f8a21fa0d8c1b1062e06d2874c67f0e1d1fae3b887eaa1cf3cf40ab8de0a1cb1a4c33a90e306121ac2439c6930cf20cfc35847738ee621cc31e50e38a5a15f2870c7e70f8b224c3e250df8d9a1cca3e6c7730f9a0c0a3d9c8830f65211644b8844a1bb19cc358486d90de21b286dc6c10cb51e5634182f88edf1dbc3ca50d985aa1a54366865a85eb0b4c17a42f985a60be286bcfa90db63e8a1a8c2d106a1435642288970f5d434e3608730a1a316f4867c1d104c9433606b90cb8fea1e4643387908e2b13340a542f385a60bca388c7150c821c42852c69321952b3633e871295971a4c85245638d2e088c299857a8abb2b5456684ab159510262ae86430ac504be24084851c11049e097830b024d101620483070809432e1a486770d692d8659d8b610e7e2d8a864c0c30295431e3408558a18b1d7c1f08732a1870d1c12750c1809a024a85fc3430259213e3fb859b0edb1db442750bd852a42ee0278094a173215c3f9c87b0fe542de18a8400a16b01340c48092a1670d1435b47d189721eee3f8888d10350a8615083030f76220c3e850b18d2642be1a486b6892f14ec3138b5a892312443228496a15b1904328848e8f7b21bc3de4251843e15fa126c24d06120942855c3490d6942a60758492a14f0d2c35b50a586961ad2851c2270a5a15ea850c6750d5d1efe3be888d0f7d427e314909d88b214ec2ec509b8672100a84cc781212f219c4145095881a11642a080450839424e33d865aa12316f422a508f8b6e1152846c045081a10740f6908b8fee1eae41b87aaa113133c32d508787d20c82842c5b70bd5420e14785eaa103134c22a507f8ce61aca83ec01f20f70a3c04a5079808a08bc29f81eaa0ef0d0c2034875912621d23fdc88b0ff541d630f85d8a0e70c0c3e188970f9941b61f686c120d91e1e4458786a0e3222c3cb506f90b620dc3c147a990f61ea2250c46f094141b634a85150eae1cca835c3e70d9a0d9a834c66d0b9e41820fac1f503fe00ba833c3430251183e34a860f20cb089c2c0429f8bf2085c14f4aeda0ca2d742c98aeca0cb16142c48aeea0c7087c2bd50618b0a149c2a2505f864a0b3c0f2837f05bd417608284a480d701ac218505b864a0dac1fc50598a4e15b2351c68b0d45277e192832f13bd) (ReplayFast.packedGroup 6 0x53a953c6930b614a968e984bd24a94a8e14d80a6a543046c06b529f8f5a21728eac0bf23a9445e206853b0c52445a94ec4d3036d4a6e2e19080a53316dc30a52718d0649c28fbc5c323ed4a5e06083208f531ea40f548079146201a94ad1f50a094a4e2409266a5231b1c8bd528f84e64a3a930c04524c14a3e2da9279249d4a3684581eaa51700e4944c457250f120492892859052106a941c1ab01454a0601180f4a4ff0094132527d8a5a196a93dc4d10b8e115293cc85b100d49de0228541084149d62409267000a468a939c04d02f6024a938c20105e949be340865aa4cf115c933841aa4db011c935c183012549a622b848723be499e41491d2a4cb1b6c276526386561a92930d1e1211641e2916c0bf008648b4920878b088241c409a525f88b2106a919c0bf2465497636683e70e61496e1f2814ea3bf010c8ef5259835244da92bc83f0dc9495684b844ca4a71ffc3cd525189021392927c54120e949361908123230d492e08684a8a0eb16d483a47bb88361eec25a51a3898248cc83891a2a49311a43b5524782ae130c0ce8505106220cc3cc87ff026a0034213524588fa196a921c33d05ed4906242922d2196106a905d20b011d1e4e3c9882ca413122c904523f83a20a2410351898546462291ec1ab035a0c8291dc479094d48e60bf92378186053a91ac307036548ce0ce84c3026948c603280670641224e2328892a33b069c8ce50d5842a435442f522f804a0822914c483245148b62429228a45702fc06b52298232035a913c5b50bf21762912c703091a13f2911c5b7210148860ec853481f303e432d521f867a04b290ec26504d2086c1f182aca4370a540278098a4331e3c3cd51f38cf247ca90bc49d241948561a0824aa42707cc017521181de1a14078520f86760bd2906c4650ace1092905d107083948262dd85b90cb546b634f91aca40f17b422a86d5097613aa902c68305f5480e10182070aae0bda900c6fd0bd947fe14d85650c2547f63ff8826a3f7127421351f9a336196c2dd8454a3ef0a9c13551f5901220c28e6c465239947ce19f86b281f3031423e406180c20bda079c0f9003a03ca8f8c4cb099a45ea8f7c4d50cb547b642388370a8947ae2f491978e061bcc8cd91970cb547a6023907aa3bf115c8ef51e7890e035a8f2c4850835478e37e85e8a3c314fc20e51df890e106a8eec3e70d9a1cda87ec55121f9476e296857aa3b311cc25251d7808e02523cec79d08994756261881190221e7c09a51d3897a13928e8d1cf0835473629f91cca39f1fec3f751cd883a159c3f787fb0851472e2a985eaa3930f8c8bd51c78a0a471641a8800a38719f438751c1898e42423bac7fb0ee946d68da91bea25b010c89651bf817e058409a51bd8da20d9a8ddc3210217041c085802ea373117436d862b0bbd46de3408560a36b458c82c51b38caa15828d8c53d0b35018e031802ea35f207441351a390461392896c5d92172416288fc79310b91f5e3eb87e6a21f12f4408510b8902106a3edc7db113d42a60ba803b011d416e2ed844b09d141662438420914721a43004015a0e2130409a80150ed522862608139817e04e2449c567085122462148601111b21a4401488b898621ba43dc069015121e62e19135225a099a43bc0690145213e206884e90df00ec88544a189561282433c085221d217e347911e90771a1485447ed8d1e41622b6c68f0ad9106e206841a883f103420f4421881a108220cc40d08311076206841c86af0b441ab46a78d161a9a352c68b0d491aa634586a88e471a34391471f8d1a1c7a390c68d0e4110ae207842a86ab0b441aa4139810a04e209bc085026d109620784248853103c2144135810a04d216fc2cf05bd0b8e16782e2813f020c04f4427881e109a3f1c3cb20b5023e040808e8fb71fb43ed47b78fda1eda3f0c7e30fc11eb63f187ac8f3f1f8c3cf47938fc61e4a3c4c7e30f11202644688088f4f22343d344c590761312420c86f108120fe4498890906f224c41f47d791261f5a417c83711451f7e41b87de9043219c450481f90ce207a40ec87b10391ffe43d87fe88e3222c238476b91161daa409c88b10bd203e445882e8c7b21e431e480d90ee18f2262c821098911c64098470889b2034226480b90161132404c8090899201e407844c8ed7201c22640198ed6006288dc40d0a7600e488bc4592345444e3499112a2030f5c88b50f98d2e4402872c4792235434e34a90d2a1c70d2487c459f8b3e4392868c69721c5431634a90c4a1431a4c85050b38d2642ca855c6932155428e34b90a284a31a5c1284431882610c2035c41300d51cbe34a872e93bf0cc44ef47378d2a1cda398c6950e6111f620a847c8d6b1a4c35a46b18d261ac2357c6930d5d1cd634a873481930b6406442f785a60bda2bec6970af9419634b90648b031a5c2c045798d2e15e282fc66f20bd418e34b90628af71a5c2bd457f8d2e15fa29ac4170a69417634c905c89471a6425144a58d321292254c6990951219614490d08c07180c2838865106b219c41a510b8102057405f910b011d09660148259029d46b638d8b62a337132c8cd51ab809646a60e8802ea34f12742268427101222343fe4869906e21a28d2c71b0c050186028820680bf017c03083208b33159c2cc50d5a1aa08d28d1c41d234342e42ec4875808e)) (q (ReplayFast.packedGroup 6 0x3b949348feca7cb12048e953e381c200ba9f0c4f108a94f7e22a9153882a454a9eec0bb1f394f6e0c184cd0126025c00e8021029e096c22a523382aa48ca915c15524554f6633b86aea7af103c25e84630ed5185e309861707da170428a8732a7ab16f413251bd828e46f2946d28d08394f4e026809888e711cc2515249897a49229e8c5b50c3617629e7ce6101663e723edc3d30d7e0d443ed8720a79b4ecc0da9262a797030c0a451fb88c647ea9e4c60d08a94f1e35e86e6a78b199c35e85cd0dc945fe33782e09ad745fc6b553c38d0a03ac92147ed842e17e43f653c18cc216549dfc3350d494ef62f98720a7773aa40b28d52a55b0cb42cb86650e9a4ab29dcc65f0b2e1a929dbc21304694ed633582e0a767199416f53b186724ebe33f82f48ec71d8c1a2907ea75b04049d5c0e502514ea6072818ea673199499c53a78ce61aba9d2c5fb0e8a1afc96f473587d61cd29d1c6bb0e454e868f990b104114e7e8f9820aa73b1f9444b87209e67067c799539b8cf20cfc35a5399867e19e417a4f3182ae05c479853978dfe17b29cac19b033a3a029c9c7090bd94e46230808e90171fcc40553318826105499847558eaa41fa879c3450eba43ca8c1c34323054e3e11382aca71b42bc853807ea7170ebc202538980960b941218202a70f06349bc5385830602629c1c4cd25cd4e06383865aa6ff0c848c4835904c54ba60be92e8a6fb060404b5379809e4de29bdc04f052202529bcc29101310bce19e82f2a6ef015c4495375890612d29b9c451005d4dc629685788eeb1dd4039536f801a04d29b6c2eb04054dae14290cea6d305f48995367847e073c1015365852616f49a553638aae153c32d4603814602940cc829b0c054d8619582e2a6bf0d74133515989ae0d848ac535d8512220a9adc207040a074c176865aa6b30a5c04b535780aa12748e38426a6ab13040ad8134a6a705cc25e845d06054d46023934f851602529a6c45b007e106a9a5c1d106ba09a29a4c05508514d1e0e88262a68b106c41484e2a68711cc9a0c10d09494cfe2a985f0a67b031c23e533b904e1fcc20c533986561a9a519c2dd04de28ca99bc1d104154c8e8b08298964f08d495982e293b74c8c4ed80cf019a2c9a4edc9db13594cd608b933385ba26aa4edc9db01a6279a998c105094d4cbe18b830702594cb641b887ea2b345640a7522f803648ba995d0b5024d4ca60da82e2a64f00a41045325a45e01fa940c049250201fa7c3c4671f0d4c8e4d68a5901a229a271bc18b01e52bee27a867d0e150e2e28a83ed0e690e161c28e2f1c6e14ec71c4385870a14fc2a08e9c870b39b429e8e6a86f30e141c5837916452bd657a8af714660dac51b4af795ea0dbc1ba8af695eb28d457a838115f53d9e7b08da095fb3d9c6cb4af9a6462c0c57c836b15f94c8e9918afb06ee2bda991c37107062bd2990c0fd0941177e763815f1e1503fe08180ff005d175e2eb84430bbd4c7e2ac82890abd46ae22791aaa63b08bc16e81eea6370b747015319a20e023a98bd08b03dd4c563d58783011d32be117822d195d4c4e2a6919aa623116420e4109821200ba987c2d703b2466a979d2f31b254c36140827f1e893d867b08f9904f63d4a7b0c27504e23d82985c26f1b19362e6c585411be14c261f483e522694c1e02b8467013d35fe13c827304ee35fa931c66524c54c16440886aa607163c54653018faa223a97bc6970d2a1842979c27d1af94a5e02880ee9f0314ec29e8be49efb16848684f7380a203cc07882d3252d3d9e6ce849d1b313d463f891de9e0f015c2144ebd88a6051c135436386c60d943984cd782a603ba0d5d2f303563af497b8f7d1ea202ec0598cd71c6e44dc0cc8f731ece48b49348f0724b23e0297fd09709d94bde97b8f511ee606ac75e92f3017602cc66b8047012638dc89b818303323c1c9168f66a4eb203c3f7506f88c241bc04751bf893a3e1e02b84269f0b228406d837709d53d7e37184ea97e313048df4bef8b7a09a242ec48323a51f0641484ea83574bdc02681ab20f63e120d5c1ab1c6e02cc7a841aba5ee42d47be845d25fe335c93a8f81009a2fc45f7805d014a028c14d81ab1ea20254860826d030e3d7c37183f1054e46247c381230c3e16d48c385db045621743e082cc8fc31f844165275a4ea3dca97fc0bb1ea14bf63cf882ca4eb4bdc860817b1e0e42d47be92f31ece115c93a52fb88c6127492352f9883620a427252f3a5e64bde6c580b91ea14bce979815321814bce0a992f31b16024c0238f510176335a97ac28b012d4bce0b48ebca5e3048c977c2e701dd4bb602a8426a5d700e48f252e981864b9e1ae814ea5cb089c2bd50c58d82144486252e3805e44841108320a10f194c3248227210d1b0e36186c508a94b861a5812ca5bf0f5c39052dd8b0e1fb296dc6c10eae1c2a96cc6650d514b5e35f8352a5ab0f6c8bd52d380d20292968c6bb0e414b3e33f86c722f60c1c1f1886505e94b3632086450a22129418b8732a5970ee488a52c9827a0d9a963c5b70bd94b163608732a58712f427452c1898e115295fc5670b361db440152bd8d8e09a295dc3ed0e6d4ae60c18096a56f1dac42985daa56b16dc2f452b38f6a1f2292dd25b21914abe11a92af0a894ac622985eaa55f20dc3d852ad8d4a43c41fc52ab809a062404c52a9899a) (ReplayFast.packedGroup 6 0x1e142ee84df011d53ae8f78150a63300fc22d93dd02f24c6292fd1cf24bd53a62a085dca9cf1b6c274544985d65122622d431188952b6a5691faa9cb41ac8ad54e3897649422dfc45308fa16faa70c35d2471537e81c853f1ee942762da861b2139537622d803f0a7610727afc487097a3d7aa50c0c12941074e20b81d3005d2a162ca8a84a9b7089c2bf54d98b8e0992a6bc33906414a3629f928ca36b13048da54d589021f04986542b88d250aa8f2c04323c9035e08d816101ad534e062848ea9a3187c2da91df21724632a67d1230bad53368ef882929971304243816109c9532617480f2a98f3f2c7d885671f9d531613b86e30bad530e371816709d153063ac90d292db12744b654bf878e09541e054bd87ba1002a5dc459083a52e685c85dca96f01548fd52498b6a4922a5ac5b508ca1daaa59c5b508ca2022986c457261952c6242922aa95f130494552b7a3be432c8f347e184ee1b8c95b43938fc20e4aa56c053228552ae0c68096a9530a2c835547b893a51eaa53c04d030e0a2c04854a5a3be121c0b692ffa5fe1fd2a51c19d0986141aa50c0c30365527e0e985348bb716d42ed5127809e0a1c893505b84ee1b8c0b9905aa46f05ec91b51ed8a4e47b42b6549d83a20a14172820aa9371c4c3b446198d2a1a5c15385c30c31526684a882926a5520e2da861f2905213e232884ea92f12f47fb5495835221da8fac08523e94a5e0919296a3eb130c8fa8504a8f70464a3d48a3817e0554920484f8ace14ec30f85b508b210748d0884f0fee0abc4515493800a41c49aa54918fee216c2eb51d5810a4752a47c3df075e0ffaa46c6550ab1522e24e84810f7552267ff8fbca90f0e0c9e65485a1da1a92a41c0450a8209cc8d0548185a60b5c104547f85b20b4c07a8bcaa8fb22e40e48960836b06d49b0547b808612143dd54798092048406080f0a8ef0c540d9423f848608fc190547582fa053aa39c49d0a0951c600791faa8df0404190529785d24a5aa33c1d128cd51b6000946b8ff6224aa34c02f018246220a1c1070285519e142936ca8cb0a1489d50cf83a2433c10182070b8a4f3aa31c5b52341513e0258243289d51860148202a66f0a1499b545f85d638daa2ec72722e1479e0ad8039022e02fc8f3518d84ee46328b6c1a922d9515e2609456a56f16d430f92b6a8b71c5c8b85459809e49aaa2bc15b09c94a3e206928ea8ab208c9a9545183a25142a29c183099a13f2a28c35d050a098aa27c2e904051e5e08b923302aa02fc3cb544d90b61772282c19d098614123cec08509861e749195125a6a61b8c892537d85164df2a23c16d288d512e38d8b3ea893030c0be9296a88f121c8e95295897a4a52a15c085285550562699414a88b150413985d8a8870a9c969544187be0ffaa1fd3090365050e1f28143036548e62669238a87b01740259120a8770174034843a9d5b05a40ab81711d5950e628b8430a86f4194219857aa5070194941543589820594274543388a617b2a18c6970d3250be03484309893023c883841a97a7477c8b18bf097a32f4c243848117a12f4e5e98485189150b68ef9107215150ae261876aa853130c0ce8136a84f0b6416a814ea84b041c0809296a84706a4051542183a24722a0fc45b23c14c5622d803f04e24c5483c541d818605f402882eb01ed47be26b91eea39309a48e48264a66f01441759336a837114c2f754198d3e12e2a0bc021005a080aa0ac0c302a1504e34182f4a8231904327855ea81f0efc09e83c6a81b1bfc96252a78d2e4a9aa05c39b04d1469623491a496bf159c310871b16bd502633d855ea80f04848c35357820204a2946c04525194c76020931ca36b010c8da524180864902923c463248d44b622e912c802b021400a52ad858e4ab257bc46326ad0de61bc8af6a39b01148e651a382b6468a916c15524593fb622c8feca7cb115c9f253cd86564f329dcc747277146fe23391bea61b00e488552f184f24c32927c04925e1478602291e088e311649274411882211c282cc04320b13e761468f9c8fdb16143f653b386564eca9b3c04b26cd3c1e2338f06a6c319949b0534b850a4d2a93bc45924ed4b3e1d092cea5b30cac96c5405820a4b8296bc3d325ad42a622f90a891430584450485f8b12217a8d0c459234210729d8c3ad27614d762de935ca8071d8488952218b8a4882965c67f259544260829108a1cb1a6487250e38cea438aa00d16308394ffe2de85ee80c3018410253fd882611529fdc4cd27f3104c84853f7820206da9fac3dd05594fce19c8406a7e3187c30053ef8b7a17b29f6c4bd0a094fae1ae93caa7bb12049a653cf8d0615623e5c7cb0c21418e29685a320c54db6028936c80331e4400c471582fe1c52927c273249d4016266818509f93ffe0b692689f3b16f41ac82669b6b0a5c04a4cff99fe36d405c8f9c9fef127423185049fdb121493b4f278aa6081a772c34b0d6539862b3884e99ff3fb49ee8cff1fee21d40a98fff1dca40147308f269fff3fdc7f690b51ffe120422b90051e4e4fac411882720e21fcc20d8005279e4d52730ce6124594fae9ee8cff1fda3fdc43a8153200a3c9c85a8fff27d31304928c45724a14f3e8028f2727ba33fc730c199033644dc7305005a00a4f3a9f3c28f013140169ee8cff10ea4f7467f9259200a054c0c1817b1ffe))) (q (q (ReplayFast.packedGroup 6 0x3d725a6cb4d1ff23e5405c8daf1fe2120421c900110ea054c8eb826d08ae4be42259117051e400a89ac2950bd53c8613981ea9dbf18443e5918e9cb30fdc67f4b4fa286170c1538025004e115405391bd22692d365a790b516992d3e5a78cf901763e525a7cedf169e3c848ec8e59226e3fc47f3920f833248b28ecc0b31f292d3e9ed8b4d9b5e02e47ca4b35821a05420f9c1f3241d202628991d889bb14ec2da8459081a21543f8880909ba53da599cb4d16662cd43a58b4e96671cf43a28b32969b2d2c598873f1699220e1428882ab8b571480f90250c5a3ea2ae2d5c51f4e189c7d655c58c5618a481155c3a3e603baae0d377111b2234adfc61b0ace16d42328600ab7b431c3408655091d56ee7858fa5034638fa978d065044e195c1904f61a5e23d82adcc27104f23dfa883c541220d56deada8dbb0906355aadac48509023572a6fd4f529bd56ce5b28b6116cf2d945b34b4196822d845b295b296831d043a2873d16812d9e3a58b6696cb1d343a18b64ab671d0439d8b3c96cb1d245b255b19f423ef42438eca96031d043a28b00ab5f2bfc58d873f163954fe01f953e9b1756bc6c5553faa7e023aad7c53b0a7e3632a23c457288d4fb630582272ac549d624e93dd24ea4fb2a3ac4d728e947168fd91c51fed56b62de85c50ab556ae0d4916d04aa029a8c6c5b508ba187c8c655a9812a007c8e4527d899e13442298727258e17ac30886f924f9569e14b95a58dfe4b1aad1c0471b6950d622f9434a8d306049bc4533844614cc2be51c783a251a2235c46b093a471c7c3523b8b2e498a082c105085a04b491d857d00ee01e4111802eab430d1433a94878ece1aca94bc749290d46a616f92b304712bd619480d105c51936326827504e23d62326cf8d04f63d1a0e7c49101864a5c3268a5f215a012c02f8af501d60484190823f039e0824017868122a52bd624880c30c9a297c856921122a646a2326c63f0c99297e32c8647091d0de657a837914be295c1b68a5894bf0dfc1b98a5eab3f0144175820a8207040408180a2ab3b02941f480a2ab37566c6f081691df9566e0b681711ac1566635f8350ab2f143422a55958cee1acaac9c3e107b61b4aac8c2d526b9563e3fd8f06ab1b307c16b8bc0ab17003c83c5589846208bc5bc55878b6e4b02ac2c26d17dd0b5e16b82d523ed560e09f8194ab030a345f7c2d705aa2fbaabfc5e70ac14a760c0929caafb0c4418782d705aa098c13485c3055955ee2de82d705aa0a3c13441ed808207b2abcc04700c54a76187831305aa0b640a4929d284d018e16b82d90826018a8b6c4d322d943861b590e10fc529ce539837714bd55de0c2956ca8ff2f2c026947eaaeb0c14189812caae719ac9e355718cd61af43f487e50f8e1f541708353019604c40c8556f852e0262ab6c4cd284d55ae078833d01ed55a68de887aa3f315448fc55678d3e1d4aa3ac0c306c251d2aabc1732aad55968ec84fcaac714c42bd5561a5660b7aa35d505213a0004a358852a6271544989425184a24dc42b18206aa03540420d48218dba176c3a7882110b154fea9f877e8a0f067491984c30a0d45161ae914504c5557e40088350a05006605f8018a82b06a4a0a555d818651d2a81c45d2a0553e636d94f88eeb015411887751125556e19a8234aab305dcaabc6e309d9555633f82faaa2b00048fd529f807654522ecd29f0bb11416282923290a305d4854909910b920e6232871b093a14223d6c59b0f5a2142282c5050f3f1e7c41c5553802a208a215c00d0855554624e8ff7238a4832aa7c00f1125553648a81e312390356020816b05ba0352aa5c105095107b616e81ec89bb137420c5549893a067428284c302b254be41888330f321ffca97813490c7218443187f10ffe10740008892973314fc8224b9797322e5c19055478e362d52a04c41708a217b4a0485eaaa8b159c34f862116b9141e3cc88310a0d1e76234879c9cc314fc7305543893a4a52aa0c49d23e954fe3f98420a62f478429f9316aa4305c4a9053df8de61c0c2f293de902f191440b5407893a1092926d407249954f60b4817102de3b723cac795077d54ee08081b2a703144c25246f78dee4e02a9cc17102ae32faa9bc681091e19542af5535876a03d2a99c69f0fa129ee5118a7b0b1e29faa98c31b061204a2a97c00d23f554b697182250641084639f8a6883bb0774108552b8dfe1492a94d2bd2391549e9fe843aaa4b19cc38740f9a44a13f437980f88a53114c27e4211842214a4957552383aa09aaa90c1571e7d547e26992e8aa3b1c242f7464d8c9a123aa8dc71b15e554661a58128aa2f0f8430a551582d2023a24bc69f092d544e18f830d0251544616982d704054e0e0c29382aa1f05c40b48caaaa1b105c2988454aa1741fc359867709f9535e16994d68e47225c39155098ec247caa4dc63f0c921a54a4d550785aa0b5c13555058b6a14ec30d91a08bb71b742ed54bb8a8252ea7c4c5410a763e22883c45b2152441c82c55038db6176aa80c7f50f220372226c44d29ff425c27554fd8ca21c2a2b8c571244153ee25886a8a9f316d430e85d4a9ef16d430d85d4a9eb150429d81aaa9e70b9c19054f18052007c07b54918a82524484a45db8c3a176aa77c54128c71874a3154ed8c96156288dc5b50c36446a26fc0810fee1fbc3fc885b0ed6) (ReplayFast.packedGroup 6 0x1347fc55d18db64b0aae7c0ad1b2557360588cdeab9712f494581bb15ed571e7c68f91007202d49498fff1b26054c8608ec4ab3314745a680f919be3e44acc8f8f1f1a02d4ae38d92ab33337c7c6806f296e1ff43f8930d2b323e4aae4c4811f21571e9ed90b510ee3c247628199245a3e42accc0b51b2642d47628cdf1f22046c24295990a3a2d32accccdf295b1274a5b8801103e12d220ec45b08394f7e2de828926ba07442f585ed0aae153ca9486c722a6196c26a845497f313349fe40f9886a2d347c7843901f21ff49ef959881f32d347c78f911f1a20943f880f91b2621d40a993e51f26060ca5d8f0881f33e447c78b4d093a2fe45fb84391f2e3e3422d93dd269a53748f28f9308fe33ec76292471e121c540bf84cd2496457c07c53df969a2fe45fb84391f2e3e447c695c71b2600fc22d94ad0ffa1fc49ee841d29ba3e4c29b8cfb0b6e17ac2f484f127bd571e43a815329763c2493692731f263ffc76254ad9f2246fca568e3cab333e447c78f97242e3e6aab9c6af214219cc2f4554983f23e2210cc219005d54be33085910d4953fe364872ea5fb150497e54f7807e05e4905539584360ab292bc877014601942544f33a72a3ccc70e51f989f20ecc38841ef8cca498c92b887e83d316f4133400783de001c0f451c98da2472268ecd1d1e9a47e46694d1da9ee3f2c1168d1ca9ef08bc1188ce6a9ab150429e9016a99b46fc8e79094a997118caa454bb89860674231952f28e55156209843aa25344a480753d38a26492a99dc6550c9e1362982d4ff10b14c0622b8481267613b2978cd0b016239b295bc459212a49d43fa844b227d49d602294baa4d319043278560a2d31d9c29251478caa190c24750e1820214540d950578b1a16145674f418b1a2ba25abd169014929ae22e8a6a95d7067c0cd8f4095cb2b945ab8ae70b0e2baa5abc5950b1e2d5a7f1d0570d492b962cb858b0b222b927eed3050d493f5e7d68fd18be641927e3c3310cca43827ddc5fb1f5b1c843198f1b90da227276bc18727a5393e18a8307049133c6026907a8f2f115ca6a42a99f5a0aa47e887971dae393c7eb815302f63c6c7dd8cf11f8e3c948a391989f770aa47e887971dae393c7eb817b1e3613040a98fba9faf1e5c76b90c11c9d3eee9458fc69c9f393c7e882a9855249a2727cfbb1c9e36940b88fad05523f5c7e393dd0fea425c05a925119e2130492c8f1a9f7702b46d24c258c2a1844113857c85530aa427f852498474cbca9d42a985523eec21a8cf129ee1e5ca654a6b897a3f9ca2a42a9855236943cb8ed714d612f485a8fd094d71e5c76b82a91b4a29ac418846324e63c6ca398fc694d73eb441282a91b4a1e5c76b8a6b10ea42d40a98fc727ca3f42535cfad0fe233c47e380550f2e3b5c8e2930d033206747e887151e350aa6231842309fe1e5c76b8c23184a02d40568cf11c9e012489b914900ba3eb40cc83e9087252847e3924b1fba127493a92471fa23c6c0bf81a514d6493c15492e325e23f8c2b3898094d702d467880ad1c9e01743cb8ed70092309467f840502de29ac46a81c925c6048c4d847978f2e3eb27f0c9f51382165c4fb4f57817e010c0ae90cd26991e5eab98fe119e23d5c7e88fc7090a4f6c78d879724d314747eb4fe19eae3f44ab9926d1e363f1c916819903363f828a3c1991fc344dc7274f579eae49a47eb4f57aae6451c8ef87f5212e207cacc87fb02da121c22b91d7086a09b47dd84391f8e3f7492092510232004c0068447089612e4214858f0b0e162c946912d1eae0a547f0514799e24adc0588f1b1c9e451ca669300ab331fbc8ef5269aae649a40b081771e364df467f52fd84fe476209cc13925fa4162ab9cda52ae63694acc8fd708b63f1ca3d84351f7556666d28fc708b6228c78d80ad24b2393aab9c0b519e154fe08c922aa84316f4a1053d3852e4f4aa7cc28b032553de05a8da4a99b00e40a9818303023f4467f8457090e0b7408b9500a99742d476b5301a1763d5a154c2a9233921ae424886aa0af4c1431943538d7a1b9498083529f130cec9d746eba0ae3e2481146e98dd218dc37554b585a60cec19054938b42476a87dc38d06f62c8a878c66521f6498a5b2c3f921e2498a592c36d070e0dfc5924b6196822d845b28b3ea86f0c2418d812ca77333ec6bf8f611b254d6e14795a8a4b716f42f4520f845a47e611981aa9dbb05c40b48edc96831c5c5a051d988b654fa8dac3772ae5445e22e94f890a3117c428505988ae532a800c45729991e5e01a87969ffb089ca1b4ff588ae46d27f7c0c324b52bd63388af49fd70f4cacc4f99866a4ee2771c45720b1202608688088c0711a43014e5da9024d6a6d9c6c908a91cd61c58735014d33ee7f58f9919f602e46d94cfb9f323fd48008ffd222e33ec77180b31cb93c960cd91989dc721d40a98457226e066421a8fef23323c9492c9273169a51ec77151998902115c260925125f2524c411511781763e62800cf991fea46649369001216a3c9472e8ee3241e44da801c0c324b6073a800d0b524da3b8c7928775833648b201bc0370ee93fe6a1181929fe314845a64fe7881e52d27cac54d23f13d7620e882909d136be14785bd012a115400f91bd04d12d365a68fe699f311742da927920e92d367ca8b4d017633e25a6cf95017236bc5a680452176)) (q (ReplayFast.packedGroup 6 0x2ae4336873b0ba60d4a0ddc439154202cc0dd83851475017e19e812d00fa01dc02f45739bc609cc6c3409183aa4dcc134407581722eba02fc06d07520eac19e812901d2024407083fb072a1d7c2b9807515ca017c227845304ce075c971405f80da0eb41d4833d025215cc03a8ae5075603a404882ef01c2017c1ca82d32aba15dc50b81d727c5285e9b986d3005e454c95b8c4c80eb01b417780e101d20e541d682d30d2e535c111807526e61b4c8a98b5a8ae701b417780e101d20e541d682d30b624a9ca6b8573044601d49b9928126622d6a03ac44f005d017e19e8ffb00da0eac1d6805f0a3a417423b956480bf0cf403a805e83af306405c8bb280eb0c64291840680bf03ac03683ab075a017c1f0875f0a3a463c27e405f80da0cf402f82ef0251017e03683ad075603ac90f852907520e5419e82d3142e01d417c80e900be0f74133405f882e0b4ca6b805f03ae00ba03ac64f082e195402580751cb9285e8cd9280941f393c2034075809601d49094577a1ce15dc0b88d7681d70cf407581288b7f02b470a442f817210ba2bbc15b21cd10be0568e4886a704cc1a942f598da367c1188d7c843b01b41d483ad0be1068605c80b31a8501b619e806d062a0ffa0a6c37d278d01b60d0858327360684217806c820b235c017406da3c6053455393a90342289c2c195ab18520cf403682f50c8615ec2be857710f101b68f1814d154e4ea40d08a270b060cf403682f70c8615f421a812a80db01b40d08583029a3e5c84e83192b56499461493c3067a2d6417880e9067a0b4c10e81d3005a158c08285be80db0684036842f8b0601f4861406dab5642748f1814d154e4ea40d0833d275e43d451380e90b060f7c03681d1085d223e2fd82b91f5906861ab81a0885b0174050437b8bf64b7a1abc7650809068619e837b24e2053455393a923c642741ef83c92b56499461493c3080a1ce43b3888f0342291c5078a5514a2292c527866d1482287c9df887d112e4e8c96884ff0a0217dc5248a4d085a552a0d0c33d27860f24938888f06ae298c50b8a8b14f22a1c89581a1144a07e403e8e4e86af0cf49e183c924e2223c3338a2d1522299450c8a95034228fc51441a18d7a0b443458213066a4efc43e87d5112e1f349d181a106ad28b619e93c3079249c44478667067a28b454c8a41145e084c19a93bf056a22143da823b148b01bc0964a41867a49c451fc1f9146b496c14c4a2d8b9a17ec880889d10da0ae4318488f94ce2a6c5298a8115122a4c54b86bf0cda17ec390889b11024efc516807d02590dee0a68aa72752478cad592651852291429b888f06f628d420285f10e7228fc5208a930b9e3c6a51fca3f0ba63c6e9a38f66947f290c51e85fb2202173478d8630946b30a4ad591e3029a2a9c9d49265148a223c1bd82b1148a30a48f1814d154e4ea493295ab111e0dec15c8a3c911f46047a08a41148628d451f873b1b26223c9e28a3c9e8307a49a393b8948b053455393a923c656ac6148f41148946069a39398948b03e419e8a4514960ac451d4f41829a2a9c9d491e32b5630a419e8f41148b4d1ca094a318b524e6a1bdca4514a60dec518512b8cc619a454b4aa7a3025722179c597277d053684e83df18520cf4179845327560532179c33d27560bca550caa715420ae454f4aa785660b2455342f3ab5630a484e83df279644ac17951e3a13a0f7c614833d02a6478c9e58128ab93572484e51e3867a4f0c61495ab080a1d948f1909d02a6572643a932ea3c7054c6b5852923c6099c8958298a3c7478cae3d2710bd9087617880e101d20b4c10e81d3089e11449989280ab570cf4accc3dd07fd521e1ef81b29f2f0cf40708f96a7c70754a6b53039e461d1c39d8a94a56f234c99888d50956521c46e4c4da54e3132943c8490ad946560ad8e169ff703840944f3d9e7a465467d4f3d8dbe1b7480c4f2395262a5c3a08a9a8b7f16fc30a4a8f951e3c8c0ad8ffa951f05cc0ac8f3c8aef15dc2db92650c29289e5479287144e162c51452878b2e4c0a547ca2b15221634547528188fa1b4c32d52658d2a0f84a6b442f81c2074c10e84130af901b603b842f014e01b25acc07702592bb629b8b5915d9460607290669f2f0bdc32280c89e832a24531837b14752d6e1118f9696b316542c8890a95db24344ce8593131d2b965728aed16b63d045ac509d867a0ffa7cbc22904393e4e03380a49e1305cc13e86e3256d30a619e83db07fd2e8e6148baf02e62e8a614c17102de30a2762c53b1da138f63718177090e2a0210ec0e927c5086610e82189b271f547f54cdfa7ca47f48fd40d7806a120c06b47d1a1624f6494040f99f223e343e88e3d01f256647c947d18162337cae780f91f2649b485a8f090eea3b1207cc0f90a4242747c88f8d0902115c21c8f971b2638f467f869f0fa23b14ae7909d1f223e346c98e3d10ea49cc0a98f251e111f468f281190fa142766c995cd1c793e3e22e92649b27364c07ccb4d2b8e03e466f4f458bca1c42306c4530a3618341f585210e61364e7a28d931f1e3e447c68ff9807e3e6e0b8845f250d3e3e25d84c11e12508c0d4916d004e46040534f4589b642ec5a78f451f363e3422b80451ff209b4ad5828f1e1233ec04284c10a823e3cae484209f1f1fdc3f7885b1fce42747c784331f2d3fe604b80950036) (q (ReplayFast.packedGroup 6 0x229e47588f3095e229a54cc50d15314a4646388cd03c6235a87fd0ff02d205546b65281819a4ed2938c33907521002932c611044e18526aac16d02e63552912c5330afa105c017521f8202521a8bac48b091a45d2909d01929aa3d9231cc055023601ca2a5c6ed0bd1151e2a386390a95482605c91fd815a38fa8f1c4c102ce09f48e3d4cf09d146ee873908ea357086c5494ae395c614a28cdc0b9196d460626586c309f9223644692169cc308bc73051638b7a0a349c9512b851a16f484890e72a39441e06982e0a2030c1c185813d0365287e3848a1ea1eb54d407850e789923e5284ec6ff051a4b1a839c18726f13fee211856726e22d727d6c339068208227cbc451005a0f6c7c2c3dd04d53e0610583951105393e1488e4e9e830a3c7274f1b88a20a5c6b94e5d80424d3a727c0210129369619590f09ae730a42f64d4f8cfa123a37cc6ed0df2454a6a1c73d12c9313622885ec98531bd4382915289d71fd484b87f710b605dc37184eb0896175260fc18d25e9306e0ea82a327a930567279190981f02fc260848723be1fbc3fa90710f22425c7c24c09862a0c1c1274c0388ae17b42f586d50a6e3d7228bc51726812ffe1d193fe97ef16dcab94be3823212e25edc7392799035e05f80d6979716d43ce4bc184e603e25ced5290bd91d763ae873096f30d0410d8248914322848b18ee296b706149544b598b8e0d7c44140c5818a01440c582eb091603da5a2c05d23552c5626784549567154455985ec95df11dc9b14ae388a648949044ae1ab3a06ca56fd4b723fa474a55ec69f15dd2aee22c86e3261a120497f4ab98dc6524255bc00d00e52ad601f816509824be2559c6f50cb52abe55782c9058a29c2557ca2905962882553c051238d2a8616783cf20e62a2a54fc3e5020214548ee919f036d2a6e1a287672b292a661f0918e952f0fa48dd4a9387d251ba545c66b07060b7a030c33f0cf201849cc4a898cee3b92087c679067e0be2084c10f0211299642087c894c70e9c9484a53831a4d62528c05719bd293e27a848e9497162c7f14a49a39e46fa4eac7570bd1196625e91c482571c6c283406382562f8cac889d516f204ac5f18659173a02b45e0943d0c8e0c1421c86b50cae012c03183110afa305460d855914a2262c4c7858b13192756527865994a604ae095843513aa0c4432b858103b6191c1828a49182a092c32c4a49887204aa4eac9d50be656340568b9c93ab04ac0ed86570c8e0c4418295792af6158421c8c150496292232cc55f14c5156e5a095b3168904ae4ea8c1516f2191c182843317fe2fec601812b0d66148c2908c092b96303a095c3130cb2275460a8433094e300c5fd8bff16f20c440ed83050492156c32b8647061e0b4c5258a6515122f2c095811b090a22d44f789dd093a078c60789f10a4215842f385e30552101cacb8b3295132de41828313019604b405a947f173929963238659091e124c85a8a4f816a2e72525cc030ca60c3c52582a9149e303c399849d15be2b8c3a08ae0949f300c5fd8b790c8e0c1432c83130a3a3024247812d090204744e049d583b6195c32385830abe2752525cc0316f20c141898521025a303c08e849d138527564ea853f17f5292635a857d15c92756ac4831103b60c14124830f05aa0b4c5628abf13aa306c2de95810bd22fdc1b58acf0eca10024eac31103b60c14124958915ce275407c861b16f2156cac6828b149d27561698abf05aa2b14187830506d20dac1ff8ace8ab7076c32b864706220c144ea8c150496292c60d855b0a7a2994ac48ae70c36292460f4a6593aa195c1888a650c8e0c144ea81db0622092c32b8a4b0ab63054531c6b515c9292e0ed89d5182a195c323958514c62a2421a855f17f617ac29f85b714962c52544c6570622299621a857c94c756144ea8c152b120c140ed831113aa092c60a86570c8e157c5fd853f155d27565f789d5173a10e405a8b7893ab306c53181db0cae191c182831323ae2de404a856117f601342a08bcb180604b408d89d494c709fc13e8b9d01f24df404b94a717b606345fd8bcb2002302252ac03f2a09294e85d8be294a3305429d8bfa949f02ac5ce4a4da6a203e2525cc1f0ace2ffa524c2d72af92906a7a8f81187106ee309873081d303a40dd8d9a945b105c2288a2c947f10e42af4a2f8da6454a036c4d32ab9017e19e812900be1a0c03683a9075a0cf4175812d145e28ee21c8408945f17b421c95ac945b17b42b04a1f8a524e4a50cc3dd080d285e39e8a988edf0b24154463b87c2101a2a4c0b91ba512261f0875d080d0fee75683fb1ae605546ae442d9ada36ec0b08d5681d7369436d8da080bf03ac02f43fb82da056c6a7435382c235a2131c3df07ba10b210ec27f220d03a604381bb016a339a070c0ad01723912048c88510fe21043b785490c76122202fc06d07520e5419e805f0d2619e435983fb025203a4a6b80e1012106ee05d80b918ed04967a994f51e8d03a619e80e900f2049203bcd7d015a38aa02fc05f00ee01b41d48395067a04b45ac807d23ae10e421a840707ba5674131853315ca02862178d9e812302440ea822504c501de02f821d00da0ea41d58395075a0da419e8129025a101c175807d00ee0f241ef83e107ba02841a981ba8ae756e42b9435385620aec55e8ab5153e287c55d8ab71566) (ReplayFast.packedGroup 6 0x160c35895ad068a25942c68900ab67160c22895732b6556e62c28589121556ce47595ab8b0e16144ce48eb87de0eacad588eaab5b0d2435848eb8b0610544ce8d4d131e18b46b985e717f62ff447555ab87de160c1d584150d361d3434f87431a9a26344d085e70d2a1b04a048c2f26c5564e34a86c122a52a2e1928a8a9d6b034475a464d812a19346d38d9504de3602ac8c4131f56159c7cf558d8cea157aac4c99d132a56162c7890aaa9324cc49a8747126d1ac622890dd0d6219d42f4552988a2105c8cb86c1110d30b661d8c2d25ee310a616c413185a1a5c2b38621132952961d590e927321b046b9492788a210542f589270d8243f2a0bc451089e0d14ac984029a9b35344cf899d0e9225929f1c8df11b6493e3a388dc9cbb35cc4d087431339249e49389210e82248a6b9cd730e8a1d344d24def9bde1d143a589a69bdf268439f899e9ae725ac3a089669a9b35344b4874712cd35363a6874b134523aea0486c126c50eae47583ab0552337405d8c8091d70eac2098d2d055202e447583ab1bb92bde2288d7291d733744754a1986822862475c3ab1b8a23ac57b8d7b1cba35340cd851d1bde130c2354e5d875637144758af71af6104c8a4913707d206649168d650a3a4f4c6f781b3093a52ec09081c3116d23ae72e83ab11d6353402b84670756114420a84130a3a37bc251849d237e067c4008805106a1e244c28509013e1c5c2fd829b0c2a37e2475c2a9075623ac20a841324b237bc251849d12360b0c4c24e5d875654a46a692590a4923ae1d58e5d282e33744758ddd249e320457b93e3294a54d66a6952981660aa29f1c8eb0a492bde6f38d7b27c62bda927c413075633746e894171bba23ac6f38e5d004e02c4ae58d4d1bde028ca5281991af64f8c8cc4af7a3323c940cc91371a9923ae1d58cdd1bba0eac66e8e5d11d606146bd818b1aca505c013922d0332066c0518d4c91d7397420a83ab19ba104c6e89417089e00aca948397029e35ec6ee851d1bde128c0ce84c3093a48b457b88eb1aca32041ef924f080d54a61d58cdd082a104c6ee851d0946104c1d58dd10a3a37bc24e895f038e2352a52c1a9089e529228dc44f2662146aa0bc3ab236b33746e250f1a1fa17a2811c58b0b1a24327a0c5971211397672e82a9059602e420282a9075602ec64084392b0a37ca72ed5490551393e3f991e09a5b374466ec0b90551327610f858096af19fc10443ab9e8254d45ab83ab055254a472e8c9d19fe09dc1438916993b393c5ab43ab88a2113c0168021080a4de414883ab07320ecca0b820b0682101c18c830f07c23024369855522a5283e1a08a0e96af408ca9a8d2d0b060aa4a948e5d082e008404a8093271633742a089610ac219ec34186810cea25a449e895d12ce498c43f883f16ae0cac1b483a321e2253424391b496af0084049809527163974a9490232a6a0aa466e854112c2105c2b08683127a19ec4b48451089e33fc1bb894d04aa02cc05d8b57193954a6a9a95651a6139761548e5d07e233fa66ec0bb19b934b620482a9049a34b4ac49529120d5626119822f19b934b605d8d2caa6b54d49a88cfeaa5353d4a945535804241eca9a5585882e104caa482c9271a24044b390f90b16258aa9ad1d7050e54d2abec93d06ee2532a9ac87523ae4e2c154902307e210e4a9a40e789ee039c248553588122584a7a9534aaf326344838597131d408e15495790872408c8f495c52a91408eabc84392046404c8eb8875004236d40c68291294e409480d849114763db4776853d090625c2abccd0f2acb02ec154554b804202541d78092aa9333fc20283f112c9079e00981e6922b22ac46480cd122954d637595298a7e3e2aa7dc335278d1a8e33186a2a9ab16d48d0d4f52341303e0af84570086303a9c6c021004e4e32a69c67b0ab1533e25584b1116d1a9e468894d06fa25a208fc0fb066e12bc08f86a6a21b0c2c8864a7394e6299e1b5838314cd5296015814b07460542a37c0f329a603ba9ffc0b31b3d4d9e16c80c726c51b1618482f726cd142e9ff85e70bc22fbc28586ff00364ff436284310d2e4f7a9ffc553009610ea285d3ff0a161492881c16922063ba29a2c4572689357622b94a48a17012c010801b0aa617842f38bef28de115421d850b086135566aa816f02e605ac6ae5485a4ca4344308547f88ae1f04771546f8d2e00842f084550d86133c9b1541389a24d8a9b8c57d24ca4dc29ffc0210bc24f82055c0b701563912577c3150afa1f2a362c6990d8a2bba9f1cde702b635ea87ac0f521ea4e62852d39b214a03d2394c3150e5215ea054c2a7015122462328890a3570d1c8d5435382d20d4c6cd488f87ae223a9eac32b2a5d4f2e06892a8a713074414293889dbb354c0b68d9a9aab3b746aa8daca78f521411e53c58fbe0e429e1c39925914ee623a848ea76f0cd41958ac2a76b0f7c1ee80a68667198ca7d4239866608e49598af4a46319ac0ef82df256648c29d7c5cf19f54eae1a286b294cb0b7c5329060a7530f6c8a653a38e960b1c1fc5381821a4e0227dc4fb15994dce436863494c704f41f28a62a6830edcaa452f5a4c64ecc2c181db04950f361e683f8a56f0ce41d483fe836b047408b81b50d512f6e1a1914d080e0da45ed486b8bf21fb44358632a4630abc9db40a9a46202a2954c3292769))))) (q (q (q (ReplayFast.packedGroup 6 0xeac2288417005a008420985b1057a160494c83dd297a49c4182832306863eb48cb856d06c6264c4c68741131d0d8e20a81e30cde151c7b28843106e1dc443f82e301960d8c1f986a98cfa12522b6c945128e1d044a543f392f225dc3a0897c86c7034424186a9117d0af6180822b0bce4a9c05783b1047a114420b80210056104c1f086c10c1e49c42008363060a0d0c8cb91c301ea0fcc15a898d128a22f415e897687e7008401580f5125e24a4456892d057b078c75a40af815e0a3411e83f3057a0c022a1c02d00423c9a057c3f3060208f405782bd922e0af44b240af815e150c2b6939917f735341d5456d815e080422885e90a8702bc11e83f3060206ec2e483ab082e104c2f3896112ca0ad431285431256076c2a3883d108a217c4b1860f1f1902be147823d07e60c0411583ab089e00b4010893d0ada179c4b0820912ca078c15a86251b0224ac7b58255228202bc717456d88a217a41d584171a9a19d42d1931e8a870eac228841705a64e646a68d730bce529434a91ea85fb04cc78e423d88a2150c2b685e8846f08f417e82368adb150c5fe8bfb07e60c0411583ab08a2105c0168021232e30a42b6896112ca3bac7a3820921d21b047c6d1f32b9d3bae0ed81e3294a24f2358d54d03be07844a0456d97f62ff47f4454397fa2fec0dd8fa708a200b420a90fd0a86179c95e4543875606ec7d385a317f606ec7d38bfd082a43f42a883ab08a2113c20b802b0b5217b42a1899d133e1cec4d083e121b249c44aa894506ee3e3414b83af1b2a236c0a781571e15150e1d58451080a4e2c14b91591b2a3c2c0ab924f11bd0fce0dd83ab07de0fcc2a18fa70ada168e2d48d4c8adb0fcc22885e88a870b141804511876e0e8413443f386020fcc2889581185114461628bfc87e70c041f983f507550fce1628f8c86c700b4010855304110c0677583630ce61a4c1808451082e008420a802b20fe47cc8898305069222a4614919711fa168c24788ff120603d41b580d11db10d8e1808eeb06c60fcc0dd85c90756114420b8415082615b4358860f07d617ac2d892c504aa4d0427f854306621d34836851111e2261407e84a11cbb293c4bb4543882a263c4cb8957128e149c192836b0cde150c421877122fe032c72e8979216f19f427a84949cbb032c06888bf00fa049a358c3ab06021ac472e456d86021ac41d58e5d1dd6179c1f9855108a2105c016841521b209a2180ceeb0d620fcc1d58451082a240418090b72b9e1a5436085eb17de43f2180c6b112023bac1d58965060256ac6b943018d623bac4809341127a179c4b0866f06c606ec2e484170826183c1f5896321a64b1429385f30a8620f4422856d05fa0c0499095ab12cd4c8627f84150a22257c250895d149f19f45274f89934a1cfc4d14eeb9dd60fcc1d586b12b5a3532775c6b11dd60eaa1b1c6b106c624041d58451005a541c13595911f12168c485874d12193e261d5890f0e96242a2d1c69308a2105c36391972a490d8e1f98451082e00b4a83826b2b220d8c34985ab2b5a47ac363952486c75644228802d04d6219435883f303760eac20b84152b92259cae7906b21be43641b184ff0b463e2433e893d12ba0cac836851111ce4c844af55cf9ae62592ae4c3f30d620eacae48e5cab9b1d0c4d055c9ab221144016826b20d60d8c2d38612ab670fb486955ad88a216ac2f455ab869241faa94c92b059624ca7cbc3f507ee3e32358c451005a1ac41a095ab1f2e0a3462645a388a2184c2d185e89f2f1ac41a08451005a3e5c200839b87360ec413450b788a216ac2f546b1a16e244435883ab12161d043b1890ca16f42dc358869507c2100461483b117dd42de358830d060a3fa661484048d630eac4878451121617a43a395a112190fce1d586b107e63fa41f783450682408686e9529121d3fa61d58d4d2b5a3bae48589010e96243a1f9c6b1216e06ec7d38c3918760eac2288417004200ac8cb8c291fd20fcc86e86252042184436090e9238656cc480893d12ba0d1c77588b2ab6700840158341068623f448188a91dd703d477550dd92160d044b246b18d620eac0dd8fa7187230ec6148fe907e6105c228919721ba56cc4b289670c4a35cc81086c115de1ccc8e1851112ba403c255895eab67114401695aba97a55cc20046b187561ac46a68f97080d5646228802d051a0992ab9c3db04d542de20b841321f215f418490b7121e0eac48586b12a531d1c48650b78aca06ec7d38c3918760eac61490b71fd20fcc61650b7882e104c34b857d18523d0618490b6985b105c209896321f2240257bc4170826262c87c890691d7144425141bb8b061144ab983ab15ee18b45fd8583185a06ec20b84131e8235346b98c292a52561487c8aed11d62582ac2c9970b22262a7a0c58307562bdc31686211f562bbc0dd84170826101c18483410afa3d044cb4aef88a2105c2098aee95ef160c0dd84170826265487c857d06120c543588aed11d6101c4b241bbab665724ad583ab0b0630b4ad995c92046159422881bb0c5a162c5fd959112ce263c3e586130682100410d8af7281307ec12541bb8756160c61695b32b92408c2b2898d133a259434f8341037630bca0441bb875611442f6899f03f61ceca08824b13420c5410d81ba985b114461654098bce502461493dea047408cac2899cab93) (ReplayFast.packedGroup 6 0x24c6ab494f82a6113ca138bcd02aa2f7217ec3ab082a1d0c3a690b705fa07840a98021094e02bc38881e102a623a6227802b25cd233e0a98021094d0bf60f083ab16ae0bf41fa8ed885fb054c227802b119e41b40a5906b11d20bf449d80d3129d0bf61b782fc91d3239406988e896af113c0a98417082a00ac383864d119e1a5483690d90dee052c5ee88f102662552467c97d01a6252a326c417082a2f3c32642f983c2054c1b18417004210540158967119e13d44bc891d128e03dc1c080d3179e2f3417c491d87560d8c4b380af0e1a247217cc6f71db1057633f82d302a6105c20a833d24860be437b937917be2f3c0ae8ba48e1b19fc36383a10e19247648e8f96925b055c6d3491d88a200b431348cf882a353c0578711075607841b18153089e0084015899d1ae64b6c836867f029603dc29c81bb074a0262313c3b704d114e60a98021005603dc0a9844f004200ac0a784a7812606ea160c0d31dd1078616084a709f2364c48e82c1094e078429c93990316043a29cc2c1094e13e46c941e186c60eac0f08eb51a990f9e1f3826a83c33ad4467853912920784857890e83c3078419280af0756078c7b48627035616944cf8999058e187486a46278756189c4cf4539919e078416084a7015e0eac49686670e9637bc4a288eb059e0e0c0f184f7130a3da45f38f59151625dc23786d7031a1f0c3e487731b021ed429c83f7016a08da496c1e107561d2c5ab48cf83c20b042538363015e0eac27c8d4d15da26443a5898c83c30d8c05783ab082e233c0f0856115da19ec6a641e186c6258446782c1094e0d8c05783ab12ca13e44b48d4d0b9a3da4857890103c6078449e8c4d122d233e75a8363125a0eac6a68eeb23e6233a775c02d00424e8275ac2c109f2129a496c2c1094e13e41b180af0756105c6a686750b461562160c4a7058211441b1892d1d6a25a2496c363015e0eac793892d0812258490986db203e25942c28593185924b61d580af1e4e24b479e83631dd62bb44b085af1202078c0f08917076a24f2793c3ab0daa0d8c6a686d523e60d8c4b280af2b8a233e1d5802d0042168c2d782088583129c1d580af05823cf446783b51dd60a141d580af125a1d2c576898d128a078c5abd0af121524b67b486db1ec923ae20a841311d5233e1d5874b015e2d5c7758aed1242263449685d3119e25125abc3ab0daa0d8c7938d4d005a00845ab4f27875602bc79e8451005a008477590e3124e082a775c3ab0daa0d8c6a642c188a20b042538eb5815e1c441dd802d074e09a2160c2c11b270d8c5fd4be98d061582468c1010a2a06da160c4a711a20b0448e8be9189b0ed49cc4be9923a252419290af129202bc57689910cde0eac48781e31ed23d945f4834b151225ec35b8f6309060b8c2d287c3133e266461dc8450c3a217a5f4c41517d230a633b848e97d32304010802b12f643d475a4aed882e2bb248ec0af082e247433a85a90ab12476016802123e642bc10442c191a202bc492891d17d226444cf82c10b9e3ea25f4c02d0042438c5abd1f30405247625380af082e24b448e8aed8cea1582496c451005a4e64493c39f04d124764688991124a02bc4a481e51ed2173c4cf48d1894e02bc228802d0e2219cc38586c7077609a2467cf6903ca2482253c91d11ba129c8f988cc894f247446e84a706c623440578021082a00ac16d8325125a2294077892711be1c443398369092a1c2c96d88d30d8e23843389105119e364c3e1492786c6234449383aa925b247446e836311a20eaca0188df124f1d2c46d491d86c6234448e83aa894f0d8c46883ab094e237448ec74d11b5129e1b188d11086500c45284f511a600ac01080f1089e1054209950b23e60c2c46684a701a223542568ee690870eac2278021082a00ac46f84fd0e92237454491f30cee20de07784928ee326744d0873b133d19365e686f68c7700b4010867b16ad0e6e228802d07350eb61d6909a8adb11441ee95168a8f255c3a389588803173448e43b18042024a1b1c3ab089e0084015840506c64e2c1d483970762053c2a38407068a0d0c9f180ef0801151e228802d1f090d8e228802d06c6101c1ee826486c710141d5834506860ce42a3954b06c5151e228802d28150d8e228802d004200ac134839906ba0d8a2a1c92512461d1c490442d8a2a437a200d54b21fd0c064c685d3133d0bb65769578857b105c0168021081215641768202847b105c2098309068215f4ac441bba20610b2057c2bd047a06ec05780b31cd502be01380a5057a02bc11e8301045606ec01080270a8610049ae94bd241e0d0c03f8d088a8706ec15e8c39187602bc7f4825518991006228802d051a09a21f9c451005a0ea41ca8268857b02bc22882bd0bd215449d58451057a17a42a885ed015e10541f985470a8643f418c828d0801150e2a184048a8f02bc18784068a8711442f68397089e18ec36943f388a217b405783ab004200ac186830506860ce48a98405075e0a5c8ac836381de43fc9f142bd860208ac1d58021057a150c1f98363061a0c14614864d124d0d8e05793b1047a0c041648921128a0abc0ef893317ca2fa41b143f3857a0c041158543047a0b2405783450d264ec411e83011242251415781df12662f941b1cc2929790af60578763015e0ec47a083010456179c95381bb0b92)) (q (ReplayFast.packedGroup 6 0x19ac20984170c1e265c07d8341204208541a188bf20460c8c2028369133a46a40ef85432716237406692a90f921ed4164823a856b0b8c0b183ab01220bf41f084070672251c1a188bf01f60d048108323080a0da44ce82b5042648c411d85430f624e2c3e288dd019a4aa217ec9a50e8e268217cc39704d50b8e0b183450d26024420b841305c6505c201830f062a0f841ed856d22a647cc4a5895b0b02197433a8377215e0b1a171c163068a02441b481e1215e16942d491f30d66197424482c685a31ac448388fd03ca23e2163c9a11222266c4c9894b0b9a0c9c0f18a648583084c10a893082c72fec07d8163127a19ac1d5896503c242bc2d485830b4a24044b08963064e078c10a85cd0a4e4abc31291ec82c747cc5fd40ed882a03b427b8162847323fc03888b0837f136c24a40af875e09a2048c3ab0e2e0244057877083771144227831907b628ba08ac415107502be3a0873d134502461d5802d004202bc099811523e606ec4a48671012106ee1d58133022a19a4057802d0042024685995a10b0642bc2d28209012104564bd873d12ed024638b84510c2202441d581151322267c4a4890f13320c9c0f185f710be3ddc42384850f8a0b8a08ac71708a21844346873d0d7625144c6890b132a0b3c19381e30a4e085408a9331130a11bc3b987c3107a0b7c36e8544822b251419382cf08fe1a34010802b01ea22f40688af504723b0475b87c30e3a04543e640af81f602bc1d540fb837603ec2d481e081f703ec1d58991133e04cc4bd866d03c242bc2c185a5121e47cc4cc832d058e08544a4852703c608d49578c3b0f5d04ce010841500562a2433b959505820cfc41b40fb837e04cc0dd82f901f60eac3a58417082637bc4bb898d11d6183c3348985132a42bc348846f2b72149c48591f3128a0b3c0f18a8b0f861f243b988410dae151207dc3ab0e960fbc20b84150826438c33a859f1dca37bc4bb890b117a265447590d90cd20cb43478215130a255407d82d107960dc43e687c3220a25142d18872837f06ec1d581bf1bde0e2c0f085a50c2d0be620a86770582210c24741bf83760eac3a58def126623c447589850d2203f417c898d0cea3b940df88bc85f30eac3a590af121647cc1968213128a078c55042c1882a13dc614413387560fbc0998d4d02a6008401582c1151247cc07b42c182a6008401595c2838b0fb4870413387560fbc6a6813302a60eac3a5802d0042071424891f303c216a42d7898d041225dc4a2890b03c6138475c41e1a71a5152099c13323e606ee1d583ef1a99058e34284948267054c1d583ef026607146a6413387561d2c24880cf92ee034c4a24091875604cc0488def012204cc1b183ab12d602be6a18968812302bc0488673019e1a4c0f08153089e105c01084150056542c049830522a61bdc363814f02c605a46d3815f1ad9058e76c8eab02c6355a057c0910ce6033c0f08153015e114401087110e16456425340cf819e02440f08153004200ac0dd4133819e02440f08153004200ac09981bb81ee2a24077413386c606ec099893d12d202440f08153015e0eac20b8415038a3cf41e090d90cee257427082c0837702440f08153015e113c33986c12b261c2c182950a826707840a98021019e00ac0488133151203dc22784fd02ba233a099c13303c2054c04880cf004200ac07781bb038b113c20a84fd0cee124a0ddc3ab015e0fdc86b413383c2071446040cfa3e602461b183ab1a9a02440f080cf05fa255c1b781bb0056054c227814f05f241b4479813317ba564c1d2867f076d0bf604881bb1b260ec417e82d30cfe564a048c363075635341b18967037602440f083b1129e564c33d867f12c21aa42ca858718590ec60dd81e102a60eac010802b0c4e1aa407b869f0cfa30bcac941bb805607840a9844f019e053c1b183ab085a259c4b5873b12d20ec429c864d17ce06ea326c363085a14e449e8967075625ac39d896903c2054c010802b09ea03dc326453987560d8c21683b112ce25ac39d89690c4e24b21d8c3b103c110b61d583631ae657341d583631ae626721dbc4151a9e14e21d2c1e102a6105c01084150056247427a86f7128e03dc4bc80d3179d0be60f08153015e00840158711123a13d44a380f712f2034c76c40cf83c2054c1b180af0756008401582f91ae60e9406786c70e1a2bec07b82fd13390e961d583632b9e0be620a841721b21b340f08153015e0084015815d20d6364c1d08afb0e0e0e9407b8099037502461b183ab012235320aec44f0056053c216814a819f3e243a48743134d02462c181e102a602bc1d5844f00560be435482d30cfe1c340a795930c4e02443a183b10376057427a88c312fa12c40678ee68763054c1d840918cfe07840a98363015e0084496809926820edc480871105f6490c19a84db09ea076c10088b312ba258425883330cc60242496c02b03c2054c22780af0e1a053c87f4627815e1c340f0802b02a6113c0a78451005a189c0a990c1125a05bc0ac8d6c925b24b478e46a983c2054c010802b0d5203dc27a8be783c2054c010802b01ee2f7e33e8415091d1aa60f08363015e105417e893d06561994326871106d22f7c43f87c5220e1aa44ae4bdf86564b64248895d06662d5e25588b32662257a326c36303c2054c01084f512ba034c3268ed902de) (ReplayFast.packedGroup 6 0x148c228802706820f743af876707fe1844aa593f5014606641c58439023e092c136888326962d642f693c3072a06cca1283fb11b60f5e16185d11f523f0c7e684031e2d0e2e228802d0042104c21d8b790b5a0a147c0411f8682058c39c845100de10e403e824b050a220c5ac85ed1236248c45593c3072a2a2c48a811e853f087c4cf83d7059625a414f875f07150a7e10f8451053e086c200861087af114414f85f3133e087c10d84010c220f5c1c5899105f216b445888c08803105c2098be687af105c209860f133216141c587390eb61d7c4d1840112d10e2e50c80fa853f087c20b841320ca26644cf829f0bee269c1c5862505960eac3af89688717009c10f8417082641944cc899f053e17dc4d383eb272a028c34a8063235623041c582f98ebe07244b4429f843e105c20990651332267c14f83e71346162c2d5829f133e087c10d82c3059624944b481fb068216b4125429f933e087c10d84510042009c2f4829f05860b2c492896904aa0d049fa89590146523c46f809305f202444d387390fb60da41ba829903f2252217cc2f90c561d7c1d542f9817237d214fc21f082e104c8328999133e26442c284510bd23eac7ef8fdb0a823d541238cef217602d46d1421f88a2087c30a861301221ce414f83e705f2114414f83e70bd2087c30a861307be0adc1eb89a1133624e444a899287af087c22886150c260a7c1f383df056e17a404887390d761ac41eb8995131a085c2ff89790a4e3eac7ef889b0a764a1a1ebc451043e1854309829f07ce17a41ef82b70d621aec04887390bf63f7c2e683d7119e01f4a3e46b1926624c449785f70f790f7e3b38090853f087c04884510c2a184c3b4829f0bd20f7c35889a1133624e44c982b9112b17e43de46b18e72009c05286b1126624c449785f70b9a212675080b31fbd1ac635d86b1132a262c15c85fb0f7b17347ef46b1842e17fc4bc889b10921ac44ce92dd13191ac64bc889b10921fb44c7858b111d0f7e048873905f3267c49b899913220ae42c2886a853f114410f86150c260a7c4cf893713321ac44d1429f843e1ce422886150c26009c05282f9061e0c541e481bb07b60f7c3418895053e26844cd86b113490a7e309829f132a23bc15c85fb013a393214fc6bb068225e444c889b113a1f1444087bd053e26744aa894506ee4bd214fc2b9053d22564998939126a24c449485f725a2162c44a926285f30d0422886150c26009c052802d17f624cc49c89310bee0ffcaa58c2905860be44894bfb88a218543098027014a2fec4ca89a10bfe0d0401380a508a200b41ff954b18520ac417c8920985323447264bfb8682184c15c8c290bf22fea614c2b9133617ec5fdce4d07fe552c468c0ad1b451ac615c85f90b1616ae2d68fda87cf16ac358421f843e00b422883e68c27105c2098c9c843f23440b1852108a2105c016841304d64774309821f17cf169c2be42b7aa520adc15c896497bb52a413548d1804e02945ee8969038223d40e488d111812f763af8b678682101a58ac3831b492bee185831b049d2a86068811e95330cac99493389517105c32e865f0cce15644c74a898cd6197c4a34a678b0e4a5a528c3e326b928beaa5914c92f317fc96f494f8042024c46681f9053124b635e83cb06e20d4248ec99112c2263c94b894081f703ec0b189688123058c04889a6919f160ca2a48b180fa5152358c451082e1c3433a81fb0d61217e68580b51b81173e05a8dcf1bb2378cae58dea880319841988fe286030c04492840112410c0618085d10b9e2642423c4170cba199c32f8561131d1c8e0b187390c661c8c49c85f913351c8e0b187390d76223c2fb89308a03058c39c8985133a2684478865f277e1aec1ec85010e4621f2421c071117120f60e488be906f072445e47c9865a1f0c3f487af0f92255c11d90ed1f311ebe19687ae8f930cb417f821527460dc44a947c391021ecc7cc823b042a265a11cc071116622fc1968f9911121fac11c87af87960dc49d1477387960dc41fc477191fa0e0c480475d8826407c8178e9d208a40e4528904e8e9312f439dc19f08d51c3620b958c86c70d8c811859713291b5e46e859711b516962c18235042a16944cc43d787ae3eea358c5ed0ab1129e0bb84a683770f840dd46a98702299a2a5c5bb0a951a4620a8b148d1b0a8c7c9467788ba5742338c38721f519b63a28b668cd3118ca3942e382320b8a20ec03f08390cce19b83328c9b0f843ae462786864d5a30bc76523f1168e3af8a988a2f11dc28b459587c253020b1c6d502c515161bb957089bf117426f454388ba416a29cc0432a0113de022931689c3115c97c44a788ba3d7a24ac45d29a1122622e912488df1164947442d82b63c92201c15b23310ede0b6922887631174aab43a58d26526a19fc45d29cd0bf622c944485c7010ca5842b5881e52ca11ec26f2639058e171809107560bf447582b50e8e26141d5874702c6024417182fd07c203ec202840706d20c8c1a1833921ba22f44a284af047a43ac96c854310fe4e2c3e2928127c508f62c1823c856b058c1d5809105c60bf41f080fb067e5524203830906820d0c81088bf06c601c415a4363882e104c2c190230afa265a19fc2e302c60eac04882fd07c203ec20383410686408445f807105c6058c1d5809105fa0f842038339128e))) (q (q (ReplayFast.packedGroup 6 0x35a4a5d84630346141c3558a9911c91d768fe86e588b61a5601f920a857b11442f682bc8a8f0eac04893e302ba055c78a43df87be04b21bac37520d6151a1efc3df00c60494088867502261a5437286a71b3e3e9c22d803f0e1b3e9c2098fb50a42148c7e08fd329163f2a372c451082e008420a802b08261a5c2be857906360c2493286cd82521c9493780f68d2b03e4092811108a2105c20986950d4e15f42bc831b062a4994393919f229a06dc35586b10b2e267c4a2838312c91ac63b8890e8d57259c354c1c111e51a9e8118909132a165c4cb469587be3e9c6cf803f02a614842918fc11fa64a4c7e543df80420f7c83d84088ceb0444010802700fe51521efc11122790d8e1b19023121104b620280fa824b0444092812d0cea0084013807f0b522b2a096c1250b525152092c12506d20444228802d004217a410483df025a0a64337c30105a23d4a096c3df022200b4010820908a217a40928369004e04b403f82c70cce16947a98f47087253d22d2c3690222008422885e9004e01fc16386670bfe3ea429f84391fb104b6088802d0042082422885e9024a0da41ef85a506960b1c333866f0bfe33b409681030162392a2ffc5ff03c625142e689488cdf0d2c664812d020602c47154667932225041c189608b4b0f7c088802d0042082422885e90b4a3d4c66485ab0bfe01c446085cd117916961ef8125022216942e7854119c210042ffc90f0b9a242a2e7c111120e26444a088b90dc60b740388ce7216a328a2d2c11107be11442f48ced0b4a16ae42189068b4b11442f483df19da04440928401121e23f40b183830a42148c8b48900880301c40f188ae87bf044409283690b5e43cc1ef42c788a200b48a6829f2ae504960888451080217fc2f482c7121e267c4a489910b4a0b240f18124858f114420085ff0bd21a4c0888417082a104c0b1875b0ece16bc03180f90b9e199c32d865d0d565154037866b0af20b1c2d58907121256e42e68fd88b5719bc4b1893d20ae16aa337c6bb02c61ce419683d127461f943f38897107e4b4437285f70b9a262a335c4510042009c015841324ca4894308466788a2113c1af86d28bff16a438645cf82c61ce4485894513422594193866b0d760f441fc87e90fce1f1c41f82df0dca078c2e48aed131916be2d7890b058a25922d7c2c9059624022d5c5ab0cd60c9c0b1898b042a1d6c3b3823b058e25843d983d10fd24e8a2d5c1e30b9a3d4a2d2c111121e267c4a4899105920c9c33781e32ac21692200c111005a00841048675004e1004a2a8acb00fd1006088802d004216a4104438b84aa2552194d0f906510c8e490838d12890bc64a293cd13390a7e1ee8a2e849300b40108027005604142e688da843f105c5f441f999f63d849858f66823f1a4c34a876882230a7c0b1821f043611442278417005a008420a802b0826148c200811f022210ec2c185ad0b5e17a43b4869507d607e41a39575024e04b4124810307164e5485d93370e4a33ec32d82f10d0e082c0738255029e1a9c3548d6b129d07e608f85ab053e087c10d8401023e058c20981110876160c2d685af06460e2c0ed85230a42173c0fc85ff1239173e22885e9082610542518021012a217c31782cb0b9e33b2317c96712be22cc48b84af05863f0a2ffc66702c61ce42ff896312ce24f4830932d27a917fe33389df0bfe265c4a3838314c917fe33381630e721a9494b888512862104830438b83b60c040fc85ff0b9a2472191c11f0b56104c088843b0b5e047c3ae821f043604441248323053e058c209843b0b5e11442d685e9108e047c3b483eb0b06148c29087390d4a2214436838b215a1cdc2f98fe30c5e17341658960871721fc41f888510da087c10d811104920cec182829f02c6104c21d85af08a216b42f48847023e1da434a85830e72105c20a868721b2196c35c947d0b9a18d437282cb2af9044608f8413082a0a7c0b185210946087c10d84010a461ce4037843900fa0444125830706460d2419d876915120e2c51d94112a6e172439b85f30d621d743668fdd0c5d1d7641e89668d9b162c4c0894312e62a8445d46b1933a261445e8945154225da1c5c21f043610e4088824b069201f408f8401053e058c291852108a217a41c585278a4e0ca44ce438b8826105425181ab07161ac44c6896107ce0b2c7e046b18b9a16ae41b896487cf263c45c84af12fd0e2e20984150946407c8179045209e40e422b8045093a12043dd81c912bd0ca629389950b0e2632088c24300fa10e408f8413082a0a7c0b185210946087c10d84010a4611440168027005642ec1c583290ed21a541f583e704d20b54366917b047e044496481cf1ee6355445288c911aa236c46e88d3095e0b0cad843e782c61da434a821b0716076c2278021005609540fc81fb05120f9c0a8814f02a6065c07a8a5f233a16ac2ffc99512ca26744c68a67128916ae293891d0b9a1d72293d5850b0a162c4c743e7951235ac0ca88a511b2233446d88d714e6237419b85268653076c016802100560f9c9cd90ab214a082c32e8d55032e095445288d9119a236c46b8a730652149e2e68a648717104c20a84a3005a0084142838b0ed20f9c9cd820a87171144441835905aa4d2c142802700561a548ee8321227606c4088411f8826105414f81630a42128c10f821b0802) (ReplayFast.packedGroup 6 0x5740b18739020a02842c181250222044c485890d24c64dcc442411382c61ce40928a89020a033405085830226498c44287b510da556c10a85830b4218d44ca4113864e058c39c8583133a16844cb8215046a1ec43db87c510e20b7c318838d06ee17e4491895704aa24d2082c111024a0284066810502ba044c39c812c82bb160c47e89451292251c7cc88850b421ed44a182152ab504b60378583025a24344d18071064e2a2445f85a1132e049c10a80cb164d04b60378583279a498c332832b06d2221443f87b50f8a4d84065812d0d62460c0da88a8825b01bc2c180712ab6085409385a11175044e0508583024a04440b180fb0122243c4a489a307c201c45ed88c0820b17240668105022204940508583022604b40d1816301f200840a98093019a018c01682030aaa057421c85232a7231b20d1c90f1292268c9db82370cca55820aec451089e105c20a802b029e45641cb811f0cb5044e06685370142044c07c8439022200b40108cc919c2080c9bd845904da068a096c12d02ba2a241c788fd29f6251a0aec90f1292268c33294fa825b054c1b487390dba02440ae899f06ea2522089c369025a172406680630142160c09281110042009c39c81130aaa0b1c03f82f1046e1edc44483631292498c4d1436386d22a24a7d894706ee0e0c4ab93a912cd0bc61b486b103764532163c111005a0084101826d019a14dc6708459050e068e34a8c6c82270334082ca3b199103360508583024a04442288417005a008401384130bd208242d88565020a03340a9811301f204b4991873903463d4c17883df199201fc163836287bf044401680210412068c09280a10b0616c42b280cd02a6044c07c84510bd20414991812d0e723d4c1788f051e8e0f7c2918f4c87bf303c26086e31292268c3cb866515310bc62098f491e8e0444010926b24e63d3475986e323be243c4a489a3276e11143f78665278e1fec9a441a388a217a408881050042044c99180f9019a054c2d281a31f5233b4178926b24e63f34769845705ba121c08b853885e30444016802108a217a408281132646049409680a10b62105c20982f106c71da43078bdc85e3044c07c84510bd204440828021264616940d18ced019a105401582c70b56100448788fd06ee0b7447f8ed325aa062407a8641091d068e08980f908a217a4088810500424c8c2d285ff0b9e0b1c3334113819a04440828125014216c40168451082e104c1d783a301f6044c3b440cd8222041409280a10b6211442f485830042024c0669322820b00b4010820908a217a433740cd86d200b42288417082603344748105121e25244d181e3279a1ce46a68091072e044e307826a820b0da422885e902c61ce408285ff0b9a0bc2082c02d004208246d08f531e2e055c94840cd86d200b401080270056104c4c68991131e2504082874702c6369406580d3019a25c445c910912fe124428f816915f90286092811108a200b401080a10bd20bb410481ab02263f647d38541131a26444c789410e8e0d8c049929103460e3c0b48da486c70284088812505da044c7d3802d004208240d584510bd23f642a08907131e26444c68f9911121fac16883630cce258407c87af074625421b1c113024a044405082ed1f4e00b40108209035611442f48fd90a820b4413681530dca367c1d780f90b4a0b1c2e741138222028409282ed005a008410481ab05a211442f480270b5e515403f8113075e0b1c9914113822200840e281630b5e028409282ed005a08240d582d108a217a4227802b01264a449918397029e148c2bb40a1824a04442288417082602842d781c502c6044c353857d0af21d7c93241c58222243c164899e822702840928113022216bc010802728aa01fc1a18415038a0ffca2083dd07c2146c82e82bd121614044cf42bd85920ae447d41c5875e0af20a8c8c70592236a089c0210126044401380a128aa01fc2909331082602e46f48dcd1bae127448282c91309028609280210142024c0d181511f4e151c22d803f0cea044c38641518142018c092811108a2105c01084150056104c35381510d2e15f42bc8227233e49940e2899f02c60d8c392865b0d0203dc0678dfe838b0f7c22884170826044409286a70afa15e4932919f0d2e02840a88063004210540158597038a243c47e81630e4a196c34080f71206034c6ff43df88a2105c2098111024a1a9c2be857924ca0c2418d86970142008403184150056268c0b186cd0ce9068e0888451082e104c6cf86a70afa15e418d8315044e467c9328d3906c607144d18935013a058c0d188f286c71144932919f062a0c6c4cf8933013a058c0d188f0838b114420b841302221a9c2be857924ca467c11383150636165c48788fb013a058c47181a38e4e06da0a8c6d7118d028608883df057a018c29b8125082e104c0a983af01f6047c3b480a11e3605446cf86a70afa15e4394831b233e1c9c0db8d391b3a067c47188f10b2e23ca0a8c26d0222105c20986e51f4e1a9c2be8579233e1d72050c12507be044415e83af01f61da41d1815304da14dc2278417004e00ac20984090ab2076c9bd865d0c8219d405081510a2a4aec08083ed036e02948cf860f06c6367c3728fa68143049407d86750ed21c5c6a68111082e009c20981c50146028435385790e4e1d746cb8d9d1a72)) (q (ReplayFast.packedGroup 6 0x3662057c0910142017c07d85210a46104c20a84a3023e3f347d88fc9015e127419e895f039222da08fc0e50122028402f80fb0a42104c20a84a308a2047c34186850bd23edc7d48fd5090225b208fc05f01f6033c3b48413082a1484251852301420244088844f082e0084013802b21b2123c0a7911500fe041424094cf19c2047445f4105916a07244ae40e58826028402f80fb0a42148c07c80d3019e018420a84a30122114420b802701ca17a4057868304020c2c183833d091e28fc0d980a3020a3394089c0b11c85041601380a3114e56ec24081bd1169033e030805f01f6148c290811f01420244169811108a2113c20b84150cf228c43ad865b0da60e749cc9127019d03967db8fc31faa532c78b40d39f623c447e494cb1f79033e22885e906ca06546b580cd0492237a030c05f01f6148c290811f01420244169811108a2113c20b802d0042105404a85ed019e1da433c8a310cb6018418086d306c20332067c4510bda008404a805f01f6148c29080a1019e034c0728965038e236a072c0e50ba23ea46d08fc31faa3f3401f808b2525039646481c7122d034e067805f01f61d6c22885ed0042025420984150a42128c291873901420244088840b01da034c47c89231242246c48b8919065a197c2cb8afd09563f8c7e18fbd1f5e3e8423285b50b9a107401f84de81a7028402f80fb0eb6033c22885ed0826105429084a30a46024422780d301ca04140e48387117a03e41cf955d03820f5a082c9650ba218ba069c05f01f6114401080950a4602440168927032d033e02f80fb01220be44b488c1038e070419e88df275a23d2066cfa91b423f0c7ea8fcd007e5484949405f81220fcc048833905a6044420b841307fe0c5c18a81bb0ada017c34186790b0216c433a40af88a2571c2f440a1812204442d780a112160b0c15e88f907ba4ada050c091022216bc19c82bb05920acc490893307525662048c1110122071406680a106ee02bc16482b30646255412a8932815f044404881c5019a02841bb838d121623e447f8255057902860888091019a07140b187390142160c092810524c621fc41f87c5151216bc20b8da5279a032c0ed80af2a96033c16482bd053e22a49e5890301a633ec2ff91b7120d034e0b1873908a210542e485e90aa206fc37440cf822202442d780a10b0607140928a89020a02bcaa581630e7203349e681db24c621fc3e2841700421054013890b056608b40f18933131a0a7c03f88bd16fa2dfc9e589770d02158432d85c90d7207ba057c1630e7203349e681db015e033c48582bb0566248449982990b9209540f786bd12a9033e0b18739279a076c16182c9057a23e414c85c904aa07bc35e88fe819b23f41648944815f058c39c8da5279a076c057839707320b4451681510d02034c06782c3123102be228802d015e03340a84105921a0b244ce40cd8056113c0a781630e72498c6d2887f019620fc1fd84db0dce05343af86bb12b5024608281db019a02842c1812502220084048890f121623f44868a890e8e0cac352888510da044c0ae8369071e0e341bb88c711f223fc1ed914d1152068c0de88e3259241ec93441a38532172431a415d8222242c48787470b0636940b180f906561a9443f883f0ebe244435d86e703de05b42e888c7075e23e2089c0a10b0604440928091121a242c487874711fa0cac54486a511121fac0b18063023e1da4358890116ca0f343f183cf038e072447d88ff11c6231c4548a9f0a2a44045494091820a03340508583024a104c048899d1346251c0b181df0b42248c089876912ce23ac1c1898701f205740378071117e148409394a7016a2bf20aec7c9074604b60e388dc8227049404880a1019a16844cb89a302c61ce44a38327133a160c08884510042009c2098113134a184435d85f71f7204b43e18cef113601fc38f93311f8a12744c3412d80de01c445f90bf265e040c5178c288227049404889a30ebe058a048c0cd0142160c092833501220eac0898a89277e21f444288890faa1ed43f5812d00e208ec17f821503461d7c10a8105019a02842d082c11286266c0ef891f04aa254c1bb8fea825b02842c18125019a02440898a89277e22243f588850f6a0cd40ae823b05fe085409681a38b42258c4a1899507064e8a096c0a10b060cd409280cd0122044c54493bf110a1ed40ae823b025a0eac3af8439041e11442d090bf0c220b0408193f482bb04b40508583024a0334048811315124efc442886d07560cd408281db08a201bc0ae875f0b4242fc308933122ca50dc081850127ea1c8a0aeca890756160c3b483ab0a42049c99780cb02ba251458a896482bb18d47f185c90be649a439b412d8142160c09280cd0122044c54493bf11121fac442886d0f6a0eac19a8105022222bc45e81df0b4222ac45d8215047604b43af823911660e0c1e68255115904b645d88bd118617dc3194113824a02840668091066a04140ed8583133e252491d86650b4222144cc87b510da085411d806f00e223041d585210c6a3f8c99785c90be617dc9348737134d02462c187391a9a058c048894907c223ac33285a11312266410a9077118201c425790ee820b03340508583024a0444082890f1292268c2d08999042a556c3d887b70f8a22249d9926306d21ce42028d4c820b033405081250222) (q (ReplayFast.packedGroup 6 0x220497a82e126720d1c08c88bc819b0334096815100be058c0d1c955038e070446d8a6311e1058e057866502a20cc401687390bee292a096c15100be24ec0e381c1119a298c47240cd82a20f44057802d0aca017c3b087390d7e04b44a280cd037904b6198841706d61f8c5b287e90b06149c3e3867b0abe076c9d940cd8662226c44f88810fd61f8c1fc894506de07242c588cd115e1a9407381a2815f00b40a8805f0eae1d8439c899d134a0b2c2fb83d1015e251c06689570d7e4e743f140cd82a2017c3b080af0eae2694016899d0bee0b2c22885650c221ce420b841505aa1b1c0668255126a308432d867b0a4e21ac4c740cd8d8e0b544a3832507a21ce420b8415036a248c1fc87e90f8e417c4c7867b019902be02f87570ec22694016899d0bee054416584510aca184439c8417082a0b4c33f80af12ae1b1c066cc210cb502be1e886bf0e42227c3f581bf065e22fc965812c805b054402f87570ec21ce4016899d134a265c16580cd0b0602bc0b141bf87f20dbc0e488dd259622fa0b1c05f0ec200b44cb8697082e10540b1894705a619fc32d416380be1d8401689970d2e05444ce82cb0eae269439c8417082a0b6c0b1895705aa1bc437c865b0cf6263c0df8255036a4ebc49141bf805a017c3b0867b131e05444ce82cb132e1d5c4d284510c2a24d430985fb0c7624340f18f5482c70f4420b84130fc61afc3f28897274a1c847e88934805b054402f87570e72105c2098331005a26544d080cd07a2160c0b1894524c621f4442887f11121f5444b87b50f8a1fac0df81c505aa0c444aa85810d7e4ef20e2c05f128a1d5c06685830d2e26840a88451082e105432d867b131a417c49081c512aa06ec12a86150c26083a0dfc15100be1d5c4d083d10e72028435c86c70e4225542f987e30c2616ba0b1c05f0eae03342c1815113420f4434b83310e72028420b841508260b4c33f865b0d721b1c377895502c621f444488970fd61c8408a85f320ca0ada0b1c6a50cc642b44bb411587f20dbc0e488db259622f2016c15100be1d5c39c81df040207bc08a85a7005a252c47e83d10b4225049e0887d038e070444b88cd11ca06fc53186bf127500b62d0873924c621fc3e285a7022a058c0a8805f005a00841048215012a0b449e693611e8e35f41bf8381285a232427c8f4c842b058c0a8873924c622143da86650662105c209820f20ca17cc7f1420f805a008434b815100be1d5c2288417082a104c30a858100c6070410786f10df24c8c135809314c6238c47681e30469058e1658150823f16bc9a0815c822b017c3ab81510e72085443e88970d2e19fc20b841505a6196c36381630d72104c0e381c90382045496588c306f61c847e888ac822b1ae447088a5118a0dec19e8101210e232a076c0ed022a2292082c0a100be047c9658104842b017c34b867f082e1054169865b0dde054419887392a5e1a9433190ad0b4225c20f7c1df02a2017c3ab873903dd08060ef815100be1d5c39c80cd03df266c16583d103de250c0e381c911b24b2c45d41ef86622d941c0836b11b2254c53181c111dd077e0a8805f0eae105c2c185910b2e033457b89090cf615642af85e7059607f437f891f12860dfc07c415180be1d84050896512ce05442c1858b0b2e30b20a8c0a10e72017c4b2875712d6077c3b089670402105c20a82150cb61b1c4a681511136220437781ef0d460ccc5ab42158142017c3ab896b0ec2259c4b287390cfa19ec33f895d12c224f49ea887d110a211444b884102a2253410a89630fda24ac12a891703ca41a210ac7390142017c3b0896712ca19fc49e867b12c24f5443f87c50656164433e895d0cba08542d7890103c64f1c57a936100de22cc0658126842b017c3ab85a70199080616982d5127a2534195866502a2226c44082f30d4a160c2c58c2c82a31afc1e9841708260dec39081511255077e050805f0eae25ac4b284510d2e4bdc4b185f71886077c62e8c550142017c24081ef97be25720efc0a100be1d5c4b589650d2e258c2fb869912be114497b876112ce13d44ae84ab18a907161b58fea837f25144a581bd882e104c1bd8721125217cc2fb9065128506ee05082b705960e2a0dac94706fe248a0d1c663127d058e1e883cb12b5057615f82cb124105462f985f720ca258a050c0a106ae017a0a6c05f082a293a089c4151cb904464a281df124103ee0388af5256608da067c417082a1a9c1768697019a19ec86d40cd882e104c3358578815f105c20986b90d8e223c4ab893507a63f5a050c39b00bd02467d08fc30a823d2a030c53f0a823f6202fc05f01f602840488111082e105401384130a42148c2518061019e1da405785c9019a0bb40ae814d1f8210e42d88ce50c1e0294089414d829a05440b185cd131212ac4d14163933a12ac4c2415d882a1a14247415192f617344bb414d882a263c4bf83e7095620ec4b840cd8402087a057c06100be03ec291852101420244228844f082e008420a802b082602bc1da839d0126053c06685e905261a0c51f848f01ca047c0a684811f623c447e492fb1b3505366708125816a365208fc95d038e234a072cd99016a3392057c0910142017c07d85210a46033c3b4806104da11442278417082a03e407280af1f863ef47df8fa10bd23ffc22b85370d063b2ca7b90d9246e) (ReplayFast.packedGroup 6 0xcb61319190865309245a642f984520be20f6c01303d90c9e642937d19150c8e371913886074df4679430185ba120c08c80d885ff16f484142fd87e2396217cd2f721120852179c17307264b0a178c17323290bb60b9815b19710b861af82688043008489542df80424602168c02127c1042e010810a858f008454b42c3804254b2084c02102110866010821881ff008407f42c18042423a15ec0211b5d0ade010922285670084acb42a18042561a14fc021154d09ae0108f9484cf0084a1e426580424f2212cc02122a10926010929a84770084890423980421b0a11bc021258108d601092e28453008493d42238042481a10fc0212101085e010909083eb00840fa421580421152017c021005d084e1ac82a504cd083e28c811484130a4c99f4201804201740e8828910ca513c553414b804216dc847814b21ce190c2b7930f0a6907f68f0928d0fde1634ac741ef802e11242ec81ea83c7121c27241e1899e43f20d7c3e9035e0ab20efd1c904d1071611791b0837f00848eb84c7231645220dec0451cc106ee413878f01b106d61458b4e834716f45ce4163804247020aec3e10eb24b120a8c1790605052e01085b7237647aa099c1892556133409941498dc6478a099c021018601340a58fef036e096408540ddab6203747d184851d99037624084831d8d036606e800501b1047e0108223045200ba08ac021231e36cc3994113881e12f48d3406d80da044c670811505160a1417a828d19da1184664853d04da425434a87f90f0a4a7c0b8815719463474a708cb680db0454145828d050a09b421a806d1b42365c0998d39023e00846cb8da1026634e402b84671afa14f46ca845928d647846d187f70fde170c42d87fb1e0e109c2b2858d0bae052407591931b350526308872715f904ce8a482a71b2a51ac6d1411f80da0a2c6b4828d1b4204541428d7d086a365c136819b1b2a1164a3591e11b461fbc2e187870ff64c1c8ff8f0680db10d408a822b051a0a14136811f026601b40a88461015a4a7c6ff406d82660a14146822b022a10d408f828b04da058c1ae955d01864e0c0be814900da12ec0cc815d08c202b47158e451c8e00f40b8808f0ef6203c7fb8e4282c701dc01e85bf02ae11840a8808e82bb02b472041518efe1fcca6e91fc829b055c8884133886a0a34142822b022a047c0568e4a823f09b48a482a3054e04cc08f80610a7a3ea2099cf531e923d54096d46b1e8d047e08f87830efe216c3f9812d0266507c7d4413388c24f42096cfdf29ba3eaa08fd14905360174ace8063023e04b460e924d1f523b4c22d929e825b018c23093d1253e214c40995bf18024934764411f80c63f7c6108461249a4a7c76a4115822608ac675828b1b3e0a347ec846118320a140d5806304da10bc02e91492b3a0a8c7d3924d0a821a540b48ed082270a14145806f241e02d417a411184d60e7413240fb84fa2f02076c59729f5034672d81871c19033e5ca8fff1761033606690451f9a188c82540cd819a3f2c30d8fce819b187c3149046815f0c2c8b340a1822e3bda02fc6290c3e401a016cea901f2059c766402b830255ba013d27721720bf2010c0a101a2259402f80af019a03444ce80cf0b0600b41d580a10042009c01584130e862684ac983050622018c91285af02ba502429340cf8b06105c20986470cf60ca406740d1819a02bc2c1802d0756028402f8417082618b46b980632b26033c33d90f90a4d03360578583005a0782057c0af005a028402f80d101f624f44b080cd0266500c4ae88b3215e16bc0768900819b028405780fb127a0b3c066802d0756017c2288d7312ce1b04836868b06560534473895d11d6257c07e84a1095613fc96c88150e6621f41e483eb15de1f2c3e6892b0b4e084c48040fb81a20334057802d0756017c3a682cb00c603ec83695930ce61aa2082c2170bf20a8207dc2cb005a0eac3a280a100be35cc4c9894b0266500c4be88c3215e03b448840d1819a02bc01683ab0142017c2288021004e00ac209867b01f6018cac98d730266500c2cf90e301ea184403f81050e8a252c4be88c3122203440388ca2820b008401580f512d624f44ae88b312c6240406885f700e232ca07dc05f0cf6028420b85af05960b0c48b81fb2afd0336050896500be00b41d580cd133a1d0c4d0906d038223c2066c0af128a00b4050805f0266500c4bb88bd019a263485785af121603b60f180fa819b017ca0188bd005a04cc4bb86730d2602bc4a280a1082e105487185af1216018c07d865b03b604442f39268815f00b41d580a100be0b4c33f9593015e25944d087432a122672057c05f0cfe0b4cac9802d07560284a848d72805b017c3b0802d019a19fc0b1811f02a202bc1988739025a0f4408981c7039203b40828663022a17dc7f14115822a068a0b1c565082e160c811852703fa157a089c7e5112e1fa4440815107a202bc198802d00be1ce435286370cc61c842fb8112823f03340a8805f0142047a096c0cd02a2017c3ab81c70392238496588c2819b02bc016815100be1d5c39c80cd1342252c2c582cb24c622243f587e312b604b41e788f714c6071c470412da4c622243f587e312b60cc45b283810382238453188f6819b0544066815d03761afc05085af07a202bc198873905960adc4a2821b0cca0dac1a887d90f8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed476447cda8622e9a1cfc39f0736080a0afd0cb02bd1c5607c871505511f2613e848702ee1c9a3e3c04b03a20a8c9c482c68f8b36641eb8d9e83db04640f647c38906556225ac481096916be0be85ae8f831b6c6ae47bd9afe4bca17bd387008e0a1c9c282f68f6f38bc98d8e508727074414383928acb120c2b246d189060b7408c86d08f6b3b3ca658ea88f673c14a658f4e8f63567c831936c8d1b07443468285293a4dfa340c68124051ebe0228ca086a3055c8cd4021851a0d440108c1b23b51e7e9ae8865042e0f8c8f84795ab6a356c2438dd28b2f0a249ae8865247e165c60d83e329691e2608c89d08d4f1a9c660819b19291dc61768cf702b232fa197c189065e4aaa0f0c37505fe078410b476780a211423aecc1f169d1d6e20282fd13d51d6688f80d886670474199472f823652b218dc31b28ed1b3e8728b3509490d4e26d835327751a9e0cf86a68c0b027430241d98d9e0762050c11d01411cb697293ed08a90dbe36d836e8e53515c3c9922a8da305b40dd83b087d305b442e435ba696114c97441d98da208520e7c2eb052650740be85af039e451c8f7835b0e0a0f120ead581051a16f41d5835d04d200a40ea81d9055a4fd418c830707d253ac38287950bdd078e260815b03c516be17585ae865b115c2de828f05fe17b429b86d525fe1082131c05d065a098c03f47278dc61c9622b854124ee1c8c3fb844b28991c8e22b87c124ed1c8651e8aff0c2e2c6a36fc6df28691c7e05f91bf24a6219a11ec53d04791c5636e86df1f9909d613a827919f51c3e8bb8e568e1b13046ba4703a4224ee407846f9905e559a14ec29d2b811bbe85391f32162428499246e98a7a46e2373c49d2a8d1b5e38894750e151b4e4328a51271d1b36206848108991b2e29d86e48d8f159c24e8b508d8b473c9bb4505900a1e2498341b7893a14120bfc17f036d1b0e0c080f88d83528435fc253005d1af6919921905c51ae60008cde8d6312049a246ab823a339408b8eca8d5309cc13c8d808d4f067464240278b6a009a0dbd0c91fde51e40db46a5949247922d5c16d0b551a8e22b848123a246fa2bac5c3054e15d234cc15b29461e7ca14469583a2042a345c3232246531223cc47708f2053a341ccb10232345a2cfc2530b3d1a0618482ac8cf308bc29e8f208ceb492c92b4413a41e104a227c44f01ad19c612b821484c7098c8a6466f842a19b69f684308cd74afc90b466782d64cca275c48709d6477a331c0fb1571197612d82552ad208520f6c1ed01a918c633f86308c77458c1c04639a9fe1cbc36582148c6f20d42844635899a085a319cb190e862bfa318c6c707421c3a28dca910a3629c22e7c5bd051217b21cdca5127290aae155839a87af11741eb438385120e0a191c45d06450e4e124839282a311740a8420184ce080223dc2d508f5171e22d85ce87a711741e941df88a6077a054c2d701510b862e382e0879b153c1e6462f8a9a2aca30ac5f31ff5184e2969370829311740a444eb88ba13aa1c3c38722f502a630c80a880435604010460f806a18e22ffc45f156917ee34d93028bf353d4894431d8c86193c387424f861a0c7412743d187a21a1c0e9c1d3248911ee368847b0cb517de2fb8e6903363caa2fbc19f033a38622f2c4cf2825176600e9460815f02bc833437194e6295c52e837114b117461f681148b9f00fc624459783a20a2410544498892173c2cb8a848b9f2a442c98a868b7f26a450984b114350dce2d88af90ce22ca41b98b2a8ab72d042ad8b610cda1d1c5a145b187de2c9457c45af8186014480180f689cb14fc27245ab8a7e078a2d3c16d03c5169607c82dd1bfd167e085857795c2028a2b7c4c1251113962728ee283c7115c0f1456d809211422b2c119096915560cd8bd28057011c01541e39dc620a40f14547890e51fa0f4c29b069e07a229ac48700861382209c41318f5149e26084e08a3f14fc37242e1851a0b8210cc219049513de117826f05ba13da179c5e90daa0bca28dc7431529079e26682c081b7121c16e81e701b5140617d86850e0613f2272d08b0479137e14b939283470a3c9f3801f0345042608484a889470d740cb44a1803e4f9a247c463280d119ea08933b09b219142af4413882608bc6354455a6760852228c0c3005d113e90c8bf0889328a45128591145511161fb8ddc882f4cec2be4415ab6e374c6dc84871ab5104e90782f488170c14188824f2a21100618a90d10f950fce140827901f10f9e0b2919a87bf05a40b78ee087bb13249b143db852654721ebc4810a7610621e9c4c129850f4600e9326879f3d443fe43758b760dd21e6c5b9293d0cfe0ad84c1067d047e08f92248793120c5f143ab8b7a0a349af43a9899a09621ccc3991d4d057e05f815f01b50e8e72184811c890e76a72917085ef07441438047048e081c89e855505ee1b1418382ad29b245ec9a3439b8e5a18521cccec11d7e0adc75d4329a6fa0ca21cbc5c3046d068e2de939303450e4e12c85c303bd0e2e6da8192870f0e9c5ff438383a2068a1c0c28f0b7a41f45ce437ba9923dca1bac4d104290dbe3718cfe86cb170c9a5436389a20d862e0821486bf38440bd8e2686070c0c65d435986ba45b20a5c5b725ee052a1abcd690e2a354a1a8c5bd051a5472199c1171c0d0bf617e82a907ea03e2197c5e515c5) (ReplayFast.packedGroup 6 0x11741f18f0b030203e436882871e8d22560598758911f136c0034889800e339a442d37d196d0c5ea9882ad062e0c1c094439b81660e6a440d1e919c10e6e1cd8cf10eb10e6e3ac80b1073633847d1887f831221d21cdc759016211b46708fa910ea16d422e815302f6061c785839b01f121f605680568eb302b46ca40fb88ba03e407d86e302ee0b743ac85dc90e7148438845d988ba41d2172c2e50bb11b760b782810dba41ba438c4d509ae4d8c95846178c2e279a436c16d0232010c22b8481108a357429c87f50db61b8c40f93cd079121ae2a091168db33fc467f409fa0e24dbc04f44e78136015c24086d9035637c42739277097613043fa8d77212e0ec49748db08db3362c04d805708ae120421684190fde1fec9bb84351b9e360c27384bb1ade4ba436c44ed8136015c26d848108ae103423680830b6a13b4acd81ab1ac24a9408c8de903ca14846f944ed9b16102424884ec90cf53d437193008bab103c041819f2a850f8e0ad819b2aa6515a1cdc3d30336554a0f2c16d0b6a187436d8f8f1056209c42d878f2a0617540f280d8870701449ae886503a20f8c1cd82ad28ce089422883828d0316f4144935d10ca074490e83e30d01218e2a0927704fa52e242fc5bd26b5215624180d70f261102429c45d231a1b8c98242298b7a08a410f884687ab16d49f843d1a9020f42131c3af04c5036e0bb80da820b0f54082459d808a16720ead36503a91f9e01a92a089cf116427347c3808a53ba393c0450fcd0c060bb83008ddf11743e1468384fa1c9a050c0a10d051aae02586ee887f01bc3554139898204e20f7c43f03dd1a168538684908f0a24a10484588ae442a421c4531dbd1a3e26a933c83a708ec0e940db8086036a082c68f0209044e23181128fc311743f0462f8c5e17aa0dec62303791b167668fcb0d8a3ec2420cfb71fb21b14769483784721c2a273c40d08da020c2da84e69017134c10b4787a1fa17aa3b5cc81093a1894aa341ef801207ba30dd123222d13b630d8b4683d31274400881f26e9027e3c39071013e07a409b44e7901649da220c4ed0882139a3a8c4ef042d1a1643993d901e518ee140939085f7015c09987b7107104ce02b87b70c760bec28e813285f702c4093876b0166328c9be818305f6199c07c463b8f6e42d43b580b10166328c6708cb70ea218ec67642fb85f619fc34294528fb7047408c8ca08ccf046433347b78872001a3d9c7b31e911d467f690cb05c5001e85d8006825b11644514007825a001c42080070fb6001c12687510f6e188c11790b5024e272408e811919051ede3a88007049a322471f811d046214fc85a81271bfe27140f6840914a603e23a8c751000f011c00381ab1c9239aca41907b1d39001e023887523ae42d421a818d04da1edc7218e651c6639cc29f80068f6f210c41b87b71cc6381440a8e528f6f001c83d8384800f159c11786230b36213442587a70ff6001c449958b0f6d20de71f88371bfd210e7178e3128d641ec71c48419c9202ec64b47db9c8602ec6484751990e02ec715412d825a1f6c3a88839816602c467247518ea21dac05980b1216a294c6708ca3106f03e440ac53f03d91d46059876b0dc202c467686fd04da52ac07d46e181623382096c04720f604b20f6c045023205ac16e8485083e432c06c412d90ea475c9368435216a0634136812d0ea202cc7e18fa128d63eba096c12d035602cc7d38c1718263f647da86e101f104b6059812d01f207b43fe93771f6e1bf47cf41ed8f1a07b47d48f1705c63b4a0f6c7a70f1a1bf429e81ed1d8d04b60598f53025a3d223edc0b3016233aa3b5c0b1016633223a8c0b31f811bf630d804529a91b8622c84c48a0b14149bb405780ae19ae0d08d9a821302c463b405780ae042441c8109106d0a7631186e084a302c4636422b8ab60dcc67f41098872012c1158d39053a10d46a38d410c4617cc69f85670a3a351424e81d1051204241288b50853b10d46a485b51a72351c3118d411a7e14746a287db0ffa200c42a8869053a427cadf853b055e19aa115c80d086a08aa302c19f102908ae115851d0c0a1daa370c3f70d3e1c6c3a846058c0a1bf42e746058166367c6ce8605055108ae21a804b0a3a1dac11593ff0166186c6d0422ba7fe1b840598da11b3a570429d946b0cd60a6c136822b219d20fe0e8914f279e081a41ec45928f5015e02b883b906e20e669c80bb18c920de05880b318d920560cd8d7480af10e402b48138b7a085c98991ea80af015c69c8d37086a351c11786231a8234fc69e853f0cd614746a2405780ae20360598d9880af015c0598805886a365a3b5c0b31b2d015e37093ff00ae02cc6be851d239a3674220873a8dc302cc6ca417f899a05fa36ccdcd1b0636dc6e78da9008a09f4a8244c584fa15042da840d08da020c02b94cd212a49d43fb87ef0dc21b6442d87870ff61dac7c38f07093615a4913880d013e066c26241ed84fa07b22ccc6210b31009e30f80268fdb010c24280bf219a107a38fcfa11f4a3b1c78585df0e3e3e7a3f5c45925d51fa66cb8da124be46fa3f3c54104fa518a3f2c62123591676117853f0b3a44bc20f42b18fb251ac15895be8c0b015c4498801106a200c434856708da188438d860510710a766e0829d1a791f6e9bb92171a891f6629d845910c51b1636291e48f6b)) (q (ReplayFast.packedGroup 6 0xd562908404850f18a43168d3085071b8c0b984810e49094614381d122aa09640bd81de83fb0fcc13b8c6e826753c41344013800e004c0fe813306a60626003887524da062478c8ed50eea3eaa099c13304a21b82099c1fd002642d4128835502661dd414143558162328a128c013072e004c0fe8875031a03e40c4843524da1c7c00981fd10ea063407c8189086a49b43da87751e2e3c4c78684590d4907f60568251015a004c0fe8007072e368a0fec013015a001c6d18d9d033e0ea46b484c308d6201209bd53323c904ce1d4801281f7127409940c5818a1bda075c119023a319a009c0ad000e0d540098fdf1f9e368c0759273085a3c62075c007016233bc43a8ed5085a357478c86e30d85004e1aa80ad01d603ec7e684590162339c43a91d70872054c7e5853b06ca49cca538f11033642ec07c8fcd0a7609b422c8f4d212a09643f784bb20e204dc09a8013211a0ddca48843503fa3ec21b2c4391f9603747668435083204647d887f50d4a207c7e49419097d03ee056835501d603ec1b2839f10ea10b40bd8f16873f21d48eb843902a6061c07c828710cd0d9607d80ad06aa03ac21683651e2e3b4c43a8fff1aba06042738fd486cb21d421c815306ca4dec07c86e31aba3b14980436590ea054c4338a4c81f70d5405680eb01f602c42169273196d03ee056835501d60d540588ca302da12446768481085a3ffc29a84ed089603ea075cd9b1b42120421680eb1ad20eac3e287f5212e0ec407c83651b3610b46b480b118da12046be839f008a134c6ce84350fd10eae058843918d90e7e6d08d7d1e122252075cd531ffe35746ce852101d50e6e64f87c1198d0d561aa8fa2872702c46734355800e1d643708fab06aa3e943a4838b886a3e7a1aac4391f4e3ea48eb88750a420aa49c586db0716061c1aa871105fa3d1c204853d166d0e2e18b8ec686ab41cc1c94353816233ba18bc48302da046418b4109815a042218bd419235e3e3a17bc6e30db61b62141c0b1196d07560588cc0839f046421f8ca28267109c400881f096d01de9ae886503a20e7c3404007816601dc04d80ad00ae001c14785bd0162475c6738889239604ca0d7c15702d23aa203bc0b300ed027e023838b10e9027626d81711db901de03b8007073602c404e828f013e475c6518555196d027e003809d051e0e6c03b8481016217cc04d81d501f205cc8eb8ca300860cb204ec39b00ee136c2488481013e0d4c0c881af013a291a0d7c39b00ee136c24884810be6026c18b81af135e284c08c819b1d5102761cd8077013e02b404e8d5317a635a204fc007073601dc26d8491090217cc04d81d5032e355404f8a47062e26bc08c80ad1aa5027e26d8077000e026c2f981d51aaa0e6c2408197092216f410f8a7d08ae103423680830bea4a940568d9c80ef001c67880b300ed026622b840d24aa494203bc09b10fa220403180070736026c26d8457090202b45d082f7013e073c04c804500ed027e236809e81330bdc0568881000e030c0be8099050644c40cc84351b2e10e42828d9e85ef001c2f9809b070602b41cd82f7085a35a217bc0ad0736001c07c8173013601dc02292931016367204fcd6902b6066c260945710460a3404f428391020e6c6ce86a31009026614d83aa800f02cc1cd80b10506001c6768099216a49b476987751e2d02661cd8283000e02c467688751f9a115c2168f1702f610d421c8840800f0a0c04385f3013602641aa84db000e04cc17b828301320d5426d8087013604cc1cd80b1194651643ba8cb686ab02641cd845901620d54673843508721b121aac283013202c41aa815302da21d4651435588da16d41cd8459013203741f18283092210340588083254a0d5427691d704da0a4407c86e3098a357476744ed99d232dc0938ca328d2046407c86e30a421c444fc4355810611b41cd80dd081a11642da92a507c602c407d91d704da293422c8683098a3d3a07dc0dd092232dc0938ca3199204642a089af030203ea04cc283216a0a0c1cd8099090242ec0588ce723ae09b41cd8f4d08721bf47e5409985060d541cd84590132475c43a826d030e03e426284ed21763d32276c39b08b203e42da886309cf148438a44c5876220ac42d85db097f1484154409985060d54026839b08b216d4058846d19ce0f8c65b817b0186134c04c814f04b608521aac04d06aa054c0494355a4e642d4026839b08b216d420680b108da020c04a94a701f20d5421a84bf09023f2478895411f6112fe14384be86ab1034673848106a912fe1cd84590f661a0c6058c07098a3ec21aacce9254a339a141c09b0506136c43e428391020e6c236809b015a015c6d08457090216d42ea83e31b3a139c2488d531dba046443984ed03b60da46b48da10b6a026c02b848108ae11b42f9808328a20a141ae831713a2278c290828301d61ee436687d5097e0d52276c0ad09ce22046d0839b087213b2273c0ad08da026c02b839b08ae12046d085b507c635a444085d51b3a16bc21c84e68b5f134c2408da10b5e03e41d888270fe60f5c21c8d9e90e7065c07c88731c79225697480f88bab0e6c04d805708ae11b42ea8804910302c40568c6c873702cc1cd8895016222021cdc0b3112a02c404d8ce11f520e6c3dbc4db0f6d0e6e44a839b0162338443a91d70b6a3b1c2368fa301ba) (ReplayFast.packedGroup 6 0x3322262ccab02aa32fa23bc18110e9027e04f8413800e20e204fc435015a027c20b8007016620e40cdd1e91f8502c62e1957b051e4bdc93e80b0813f105c04f94a7082642d42e485210e2209241aa800701660bf4787871503362aa428782588827104c20b80b3013e49cc85a80071f8620e41b1c439217a0d8a209c007082e11dc04f90b5000e529c01580b31f7e3ef47c894991e9507e63de81f885eb104c17a4449881a115c88740b1a10a221c963409f898a02c4056809f0892001c65491e91ab5027e056844909ce0adc00384ed09e6027c6898555197913ce15b80071ba615546b844ed85421122273c44909ce001c05994891f7d139e05680071072001c0ea880c898f0fdc31589eb136628341d9875a88171164205841a889302c4224800701663392224c449098b001c23bc0b31f4111260568007089211dc2628ef70872131c0038ecb1dea18a485d93511d6e198c76d44c7800e3bca262c007098a02cc7e144c588ee11248eb826d10ea10e400384b70086054c7ff8d5d0a6a400417b844b03024dec8d08f0f0c523cd225bc00701663ef223bc0071ab611240038dd31bb21e540b691df1ffe1fd46ea90970a423e3c6ee44498892001c0598eca8893010c0038417087249b428e80b31e1e3efc7e092330f361fcc7e1853b26210e461f886e3072110b62a081e2843b32a4668821d1a25105e003880c881720a47c743e3a2ba004a1d5c67d27710e7e24085c6872716dc30887cb28190dde34f859c86cb1914a7e425184e61ba20a8d09902a1062632291b2805b12ec12c402ba0e60942009c4cd0429001e009802b031200b4003836501663eaa1b2c0b3000e3c642168fce805b42d40164189800e004c1b2410983120652009c013005a33c4084431d85a217a2084c3ab002616dc016802b02123b5c21c81d5042a42f421a83630a421434a428c25063a17a21b1c5b7042a4cec233852513aa30921a9c50d04b104260158109016602b46b48d9b085a365217fc5b7033f143c10a41898b6e42141dd85e88213004c2db84390a3a10d429184b7042900b6015802d0212001c0588cc51a1a1dd465941098212067c01580130312568c0c94189821200b40c4419f800e00b4084887506a504261c9802d802616dc084821525ee00ac0cf84c70d2200b40c9829705fe55ec31742ffa58e475c84285b7042a4bdc2868611039e013c20585e4805b004c2db8109042a067c2638491005600b429083770b6e1a441b18215098e0e7c17f43778a4221d4093921b0b6e1a441b1821525ee4b1c2f482970aa243f4902835505fa0c144ed86b317b214342ad402da43616dc10a84c709221484016850d0c220bfc0e7c67b0a5a157a016c8752436093409385b7042a131c96385e9052e48141aa82fd039e276c3b88a8f005a047411989be833f004c084802b033e0ddc1ccc5b709e608520cfc01307c6105c292809b002604241f18439024e105c248802b036216dc10a84bb2b4e11241cc854b09b211dc0cf89a9142a12b4509419f8056026c0cd819f0bee3cec757804325110e66009810907c610e409384172b4e11242db821509760e62224c3e3087200ac22444178b6e0854291884305a216dc2d085e887c7004c084802b07c6105c1bbc3770325105e1f18491013600ac0d880130b6e042410a921b10ea119c093824d210a17a414b823909b2205c20b844981621dc220bc761082d0f8e00985b7042a13cc00981090056068a0e7c24d024e26b451081190fb632bc0e741d58b6e085427988748213004c1f181d5087204221cfc5b725ee221cac090fc83ab075400983e30211075600983e303aa1484224839f002642142db8435051a0c741598c24873f004c0ea83e30b6e17a422481098b6e085425d839f021111262db8435056652120eac3e303aa149220bc5bf08922baa0eac09b005606c41f1849107f606440ea84c5024e1d842df819b033e181405c8f1283ab105c00985b70bd21314093809b005606c41f1849107f606442d481d50b7d0e660098553013600ac0d884910b92001c2d485bf0336067c2fb83991e75131621c841780560f8c24880130b6e131420b809b005606c41fd8191024e07543b085be83ab066c0cf81d4882f10d43ab92650c22105c10a44c5802616dc2f485cf00560f8c00985b708ce0852200d48508024b1225bc4cb0b6e11ac27885e888d752143998843062a43421f1c02b016602b428e86051aa636549168d688057001c01583e306a702cc1a943e3802647a41f14189816606221f1c02b0727001c1b2c0b311a100ae1b2802b002616dc10a84cd09760adc939839302e60f8c23580b11a0e14d4656446b82e602c42db8215097602cc85e8ce125123ffc3d743e3872605cc21a83e3016611aa1ccd2890a6a01141cc446b9f4a14d476743e38e7602cc7cf8fff1d910e4e1f180b307250f8e009843923ae10d414a83e3202a3bec82088151ef50f8e39d80b31f6100ae015927306cb0d941d5c0b311010d9605980130b6e085426684bb056e0d92015c0b3002600ac07c85b7042a133415b8377ab4e1492015c02b06ee004c2db821509760e7e05680b118ce31c40b6853486ef004c2db8215099a0dda015c0130b6e085426684bb056e0d9401580f886ef02b46cd4365815a10d41b28d9d0e92365a1b2cddf0e763722009c0b30025))) (q (q (ReplayFast.packedGroup 6 0x2f0a463c0071c2523160038e0e9187001c5de48c1800e382245fc0071c1522f60038dfa9177001c6ff48b9800e380245bc0071cf522d60038e5e9167001c70b48b1800e3862457c0071a6922b60038e269157001c70a48a9800e3212453c0071c3522960038bbe913f001c711489d800e388244dc0071c9122660038d3a912f001c72b4895800e34fa444c0071c09221e0038c8e9103001c739487d800e39d2439c0071c55218e0038c9290c3001c6454841800e38ba41cc0071c59205e0038c86902b001c719480d800e37f2405c0071a951ff60038d468fd3001c63247e1800e34e23efc0071a811f760038b928fab001c71247cb800e39fa3e4c0071d191f160038e928f83001c69e47b9800e380a3dac0071c191ece0038e108f5f001c7034793800e35223bac0071a891dce0038e988ee3001c726475b800e3a923acc0071d0d1d260038e908e77001c72a4725800e394a38fc0071cb51bf60038e508ddb001c73246e9800e39c2370c0071cdd1b660038c8c8d9b001c71f46c9800e3a02363c0071c8d1b160038e948d87001c64a46a5800e39a2351c0071d151a060038e968cfb001c74d4663800e390231dc0071ced186e0038e7c8c0b001c6414601800e3a0a2fbc0071d3d17d60038c968bb7001c73545d5800e34da2dfc0071c7515560038e388a93001c7184543800e38d2283c0071d0914060038ea2896f001c74e44b1800e3242256c0071ccd11b60038e8888cf001c5ba4417800e2f22209c00717890ef60038b8c8723001c5c74387800e2f1a17dc1db14661404aaa920528350b8617089d3162212c458342e185c227442578b0c85c312b425589d6857b0464020827d89061ca2131c27702e60e443ef87dd105621642a1423f8e3611a428340a98c320b5c8ce80a8840324b43eb8772839b008c00d80ee834318e45aa419f800e398a0cdc075019a001c7228c0d1f46066c7e684391f9647a46cd819f08b621843f891e1269a3d3410080dc833f001c21a8fb11f7a39140cd8fcd08723f2c89b8199033e14847e495510976085a0cfc007086a3ec42328e45087217cca63914929b63f2c7de829b226e0aa43108601034216cc0cf8fc88337001c7228fa322920a6c21c84351f9615547d8415f823227ba066c07519cd02b624e955f23f5026e034959d10ee4b4c2de828f042e41f415182bd04d2025c09f82e1070e476ca1c846680eb01d4074815f1a0901d60568075013610d4814409b80ea10d405c91e91b9101d60668075013647a41334075a3d201d204dc19b087217cc066823f23d2098c2b386232292108ca6d805d2b3a44dc0e6821b0b7a085404d824b242a0c2c0d9813f151a071c59c41cd8be6066c8a484390846536c066823f23d2098c0e68567230e09f40c883fb05f509f60cd85f3229210e421194db019a08fc8f48263039a461c02e807f003e44dc2b3827c85f7188c546427d8c4616f410a813f028e09a41468d55151907368f4805d2b3a452489b8103235606cc13e906702520cf42de8215027e05140a38b45039a01e401741cd839a094c1bc83bd1fca3d6c6d6953d262909f602e959d229215b4110924c847f033421c91e904c608fc2a4426781722eb2131c0b91bc108fe0cd80cd0be647a48a484390846536c3118567017214846f383f70d3e2ce48598b5c819b066c8a480ad087217cc21194db226e066406690450ace406405c8de3008e475c43a8263206a068482192591e7e48b477f94a719f60fc459c41a1884613fc24e924b16a1066e00380ad1d1e47a40d040ad8872001c11f80b904ce187c2e49137229202b40cd91d7086a4f4c13e85212092406ca35902a84fb17cca6d804700ba567417d86c104f90bee80b900d20121b1c80a427d84fa3bf4a358eee84fb1164021950520664104a3d9026833717240568435033508fe39c85250872001c05c823f04cf068474691d7086a09b473a946b1ccd08fe2e49137229202b42878435033619c48eb419b9b923784a358dba82bf001c64990bb19a6520c68f907b0b7a0a3c83e801b012e09a42f68a63014502b613691d70ae6099c8a491371bc62ebc13b87c71b59026e11f81071689020e16e804102be49da003c19b082e020c056809b000e42ec17d419b810612da059c61b1f1d027e2ea88748107020c003c0b3000e027c7e24083882e001c41c80b3033602cc00384170bb6529c7c885bf1e96104c260846d010611742da86e304fa3e822edc007082e20e443a84130262136c2ead3510325104e20b8007082647a441c44138166001c2ea8fc30b7e001c7a58417000e176c7c884770825176e20b800724e63b2c3e48fa08bab02cc0038f0e89a313443648214855b0ab444945bfa176105a2d7cc6b18e606f463d45a98c4a512a2cec5bd051a4e5a112c5bd10ca4d7414485cf14a217ac37f86ed22f6142c9b38224882f02b420b40f181e203cc06094f284fb103493c827c8aab1f64adf44dd8a823b8a13ec27d29d10ab626e87fc844b21940e88a51005e08941564553890e3b8c41484408aa318748d2454b8b7a0a248e543cf879e224a191d18d22460c8a06bd0cb01ad0ec61d89123231907a608d81e9296d05460a8863a8a6b05b4171879327d102be4d780af14d1128614781930942077a282c08509821f82279c155033a26a2276c27904fe3d2a273c27904fe) (ReplayFast.packedGroup 6 0x1a8c0d8819d153a30545524075912e09bc2a14037851e0e4414791d7074e21841cb8605008600dc0b5807700ea121c1964077851e17cc0c1804f00ee486a0c1c037051e475c1d388610c0a05ac40b82fb03060e021d3c28f23ae181401b83a722c601d21d3c369072e0a3c8eb83270a6a12c21cbc28f23ae078436c4391809a02520f0c0bb006f00dc85e8872806f0a3c8eb88cd1192018c36680370722198c4658397119e572c0f086c6872f16f42f691630de64ae4ad44391886600de366828f23ae233444d80370cc64fe425d88cb012a223c02688cf117605b49454037a3ae233401b8117012a013445d438388ae06f2112d4bb115507960fd887280b303e405d886080af08940ed805900ae23341c1811702f605b4112845d0d9a121c26e81e50fea0aa484b852111cd0e0e36688bb044a05eca5384db01f205cc1d18682855f10cc4444225855e015c11288cd02f61b34455815b09824a2c46542af80ae0894466817b055e51a436680f902e62aec46542af90e6089602b80bb2176205a06bc0d70fd505ee0bd8057044a0abc40b84b10db2116485a860522aa060c45188a8855f08940bd82af017621ca157c2af05c702ec46542af84a2116402780bb216a49ac45d88a3115505ee0bd805705231b64128c0bb0d9908960cd81878176233a0bdc17b2906233a0bdc05702f6520c466417b817605ec29182a882f71c9c60f80f8813302145354057a3ae09b403785b50f6e066c22e809900ae05ec0c382251dc644b43fb861f10b6177437180f8844b117445c87af0dc604bca5c8418830f475c136829108ee061c45d94831019061e2da8ee3225a1fd430f879111960b8c455417b88ba475c37687b902f61bf4148847710820af4458417b88ba475c13686e30bba216484b86ee80af026403787b7033610d42e48439070a4dec0bd819f0d9a015c2ed417b8a761ed444d84950e3d026603787b7033621d40a98435030e05ec1288099033e1bf445886cd081e089204cc5b509020abc9f480991056119442d8725231a198a157c8ab076222ca04cc08509820262128c6ed11021cec47088cb081a08962328504838b4d445a6405980b2015c0e28549086a07ee05d8816838b016402b9483033e10d402dc0bb0db1016605d8059102e520c36c40598872176ca4181aa80af42ec30f856700ae224c401876d038a16d444885830b920e14420859b055e51aa02bc5670c3e000442790bb10820004007822f0a7a1eb433c402d8f821f843ef83d9112a00b440581fb0f260e5c33583e50ffa0f5c427946d0fdd00b63e0802d0fbe14843ba83970cd6016444a805708661ff202bc3970cd600b43ef84810a421dd425e81fb0f26015c29d83d70b4e1fd447488e3212e22bc9f2815300b500b63e0953503f61e4c1cb80570fbe08948a3802d08721aac3fe90c7092d00b60fd83970f8219ac3ef84810f2654d436d87e9007200b49a24225872e19ac3e087df090207ec3c995350db635744718057044a2d2c1c187110cf650745a388af0a7613040ad87fd0f2e09421c1c837169508960fd87932a6a18ac3f041ff90520f5a0fdc2251016015c1c887dd03f60744144935d04b2173c8428871259e142c10141fb8f82089440583970cd6015c1c887dd03f60a249ae825927be08e48428871069e4b3c1d387050a6e07fc2a79363115e11ec23a88a101ee238a0fdc5b7258e07ec2f442258f8217cc02b87dd07060894a9a43838fbe0e5c33584b50fd24c343fa881f077a1ff424085f300ae506408d838311c512d61cb866b0fbe12041de87fd0fc2188c2f98057086a22542b386d3070612445a443bd8a96015a1cbc4db077a1f7c1ec8895072e1fa402a83e50ffa148c28e95350eea1a7c08e84b388c603ea254c64529190e5e3f083d9112a1f7c1cb8775093a0f943fe80570a4654d4355869f0c5a0fdc5a98b3b221a12a2212c4632a81015e02b87c0882342e4435405780ae1ff41f2c7e10176094621c87e880af1f84128866b0fbe015c40583e50b6e004c45784110a3a1dd2208c3d9112a532c8b1889887cb17541ec88950f261164139909524c21fbc2e1800f0ff608dc8fd877484a30f6444a85d508ae47843fb885b037a202c3ef805903721dd44578521056e1e4c128953487b310d441d43c182fa03ca1dec05710150cde25e85aa837313040ad80452511016e02d889900b2225425e8173251610d43f4405b80b2225425e84ff28920bac21a87e900721ac436a93eb22ca0f041f293f680b3120425e8457077a239424e86b90016106c00091fb238a20040dc881f0969002e24e8463090212f422b87ef0fea1fec407881f212e47ec21294970a0612cc25a84e30016003402c805b07b21aec32f833727ae10443e9852b0c791ae625e86b909c123a622b815b2346001427048e7a3a61b1a445c27907e622ec97488aa8f43118413c819d11150f8eab683e28e1f48cc0ce87a0891b11747f3448b891612348ae4007800e1c3a199c0070665169600385a48747001c1d14327800e0c9a1afc00706bd0bc600382f081a3001c0684385800e0e12097c007025d23960038b9091c7001c69948e1800e387246fc0071c5123760038c9891b7001c64d48d9800e3a3a46bc0071c3d23560038e7891a7001c73648d1800e392a467c0071c8923360038c889197001c72148c9800e)) (q (ReplayFast.packedGroup 6 0x31a2029ccb700a632fc65e80050902057c1768cb90d0609da0afc053197e32f4002937b294e32d464f839b0a42057a029ccb700a6147415e42dd836231a215ed0b5057a06c466142bd993e32dc65e800502be09de85d8cb482cf103c23192a482bf22a4242802705e23312089c11302be327c0b6816b197e307c65c415f8226056c0aa8159098a307c652411386a231a40aa8c6680b3005463c4053817231a2020c0b919c5005e14b82c0802b02e467440098e360be2002c0050012341c00a8cbb0722529c6538155002e148c6708d031a1e04641fb870e802f00141c894a7002a0af46824015872e00160028d0d169e1b62004c6d9001233cc28e83991a0900261b480051a1a1b6412c917109a614641ce40058db200141b4838718e2002417980151a160dd442f401586be066c00286d900120bcc65d81670982338422e86e3231a44fc42c4009800a0d7c0cd8ce11a0e002468585b50c3e09dc2444009870e31c400283690702001436c838718e242f46669273194e0b741b48ce10012342402c824d0c4608bc9da83ff06722b02004c38718e21b649398127194e341c1af819b0866340433a8d0309221274241815e800b00140d88390800b342c6798ce1074e341c0028303065d00161af819b08ba16d436c8085000a066443b80a31a02014c0898d02800b04c4042835f033612f4234845d0b6a338400b8c7104f20f9c00a877b272200140048810802f11a41af819b08ba16d4670937b294e3334653804102c2475400a8017081e1e946808679086634221d3c35f03361b641ccc359070e31c4a5382bc86bf0e64098835e87330e1c63893db1975016602c86d907320bcc1af43999a1e341c38d8ce11a12188c2f986d90e6a0fdc59f40598a461484683835f033612f467085f30db20e5c67983231a1602e4638805908750e5e67080b926fa31c21c9c9b90382279a1afc35f072331c41c3c0b919c10d8e21884330e590d7e65d835f0336130415e94a7009a33cc1b18ce0857b340c65d815b194e049c2488483023226bc0c9937b03623334685845d05790d8e191907b1a150d7e28e8523216a341c687823f194d0cbe05c8c70865b1a44878420989022dc45b6800b0d7221140b9804518de082463542fb817200dc3f442f988d212742b392171006200443488350a06142422581992546181a0d0c71b03410bce0d4916d043e098405342f184b20a5e1539143014e009403293091d7a06ca0d6c00b27b9026e39881ad01350a3e22f92c283f70fdc20385a883cb02e436341d5897a3f9a06dd1df0fee1fd43d5879101b5073e01b80570d0102b623180ac83770fac08a41b1836216ec0dd821509ae0e020ddc5bb0ca6194432482970dea17bc85e862f282106c603b8a5327b6217a0d1c5b70582467c42182d1034502c695d873701370fac05340778b7a01dc34880b10135068e7be85e881630a5ca9585ec80ef085403b809b842a0a3c83e826910be050404b4077806e4d646da81810036136428780a280eb066c690405b806e016685e809a806f01d401b85b700ee016410f801300b62d3444b8fff0df9016e03a816b006e16dc02c8013043e01dc8f480cb217a016c43988cd0b4a1b1c46786cd022e511c24381ba80b700dc2db8059002647a402d80bb10c5016e8f481fb23d2016c137807505ba0fc401b85b7042a016426a84d7043e4bdc8f4845709ca02ec2fa84670d8643f4179405980ee00dc2db821500ea032c02c82370941016603b91e900ea032c0d180b1243648140f281b1019601640b582dd1422049c99a86a68163068c0d88077006e16dc8f480750196421489a80b1024e07940e7886111662d3408b84f2839f06c40b582dd0cce3ccc50841a380ee00dc03a80cb0732064a03bc1cf006e0a5c8428537258e1c142db84df042a01d403b81a303aa0be4296850d0c21075645281e30825073e01b8297258e1c1484285b7042a4bdc10f929d23de14b41c94077806e16dc26f84ad006e01d40b68077052e4b1c36a88b110aa1bb20d1d0bd006e0a5c9639085072616840e74077806e0a5c8428537258e1b542db84df042a12ec8f4807510c605b42a386d8806f00dc3b891e900ed02c62db8297052a555490285e880eb47a405881a30b6e01d411b8187830e218a03ac0b100ea22fc85a86a28163068c03a80b1117e49cc36381d501761b0a0f0c8ab10e606e446540b183460dd426d85b7042a07843dc8ed7016107860d1837509b616dc10a84bb051e02c40f092c71dae00e436a86b10f5d07860d183750b6e08548f480b11dae18120d1c075006e105c3b987b3070e3b5c93988b5115a056437081a30e9213043ac8037251647a446d41a3865e08da03bc0bb11b501d601b80750dc201d403b86cd09fe49cc0ea805a80ef1ee403ac1e105e216dc03a88c10732004c0d1407589fe49cc03a807703ab075417d4077a16a218a03ac28f09fe49cc76b92c7255608e4467889707e2211c467806f0a8601d4116807685e300dc3a490b50f65078601b82f10f663b5c45a817303c2236c21a8875116e0d7ca65875885e313fc17881e119e2136c30284350f5e222409786b885f710d41b142f182e6056c17d82f124e622e217dc5b7042a4bdc14b8ed72b4e4b1c84288c3117a210c33d852d23dd078625e928b05c5060e05d8770806f078401b407791ae) (q (ReplayFast.packedGroup 6 0x17d40ef827b02de147c00241df810600b40acc00506d2076c0418045031a31ec29f81590042005c12682f504de31fc31181df18e60cac0f68ae71562178c2f3865d042a2bc456384bb06fa148c944807483db020c63f8c79190218e4a8d41df8c4614fc2b3859b109a212c3d387fb2a9e41e20acc18d010631b4041818d18f614fc195826b03da054c0ac81df18cd09ae00b818d04d6115c0b1807484d7020c63d832b002e31fc0ed85af23c21fd40b193f9212e538c03a420d841a005c08480210106147403a818d005a31d463d8c810c5a1a7c1fb820904721adc18482cf08750826041802d02da0824633423996764e2c548420d8472005c010808322e600841fb8017021218e405c8625010631d463d8c79041a1a7c38d90b316c508e6041818d190108360418c7f0b5231e20dac2392125005e01080b9002e020c016945d002e0adc0298083054231dc0ad810918f631d42db802117ee32041fb862d0d3e2cec548840507664e2c2f64017802e0282084c4330042020c050818d18ea31cc5b78109029614742918c7f0e6a19d43b58c788213020c5b78b7318ea00140108c77036a0dd42908109190231fc1fb8625041a1b542de832c841b1194240808316da2dc46ae8c67041211044158823104e20bc3fd87f30e9e1d4c422871d0e321a7435080010852109c2b4856b0936127c10642098106054c0ad81dfa26631a20dac08318ea31dc2408c790a4a082435c86ff02e631ba084c2c1233e16dc0418c7716de2dcc63a800506ea4a0c15b82ab05fe1a441968c690642028c87e83ab0a6a008c00d81092ad6319a0c6c0b90041028617d80218b7a08540318b7b010631b40508ce9000a33940c68ce70026132465b835125f6338c010826d0512332428f8ceb04d615c44094021919a020c63680a119d233942de818d19ce004c65b92fb19c6085426584c900c62dec3c38069052e028c2bb851700d600842b181de831b33940418c6d000a057e01f85bd042a12ec7cd40a18b7a085425d808318da058c10f8ce7029a3394670803f2511020e04180a1036233b2050c08301424f6c65b80050106028485a8ca308b2021c451832a814306340418cef0b6a001467380a11946529c02680f9012a1b8c136927521763322050c08319ce028400291df0fea425c0af80f9094e303c67482f3196d057e0508083000a4dec664854102be006c05181991fea22120c6c3ad0141057ea538083012606340c08ce71946078c65b40a1919a020e0d88083014206d4a53927300a60e6c260815f21763364665832319b5057e0da804d012a020c85d815e836b42ec05081b501fa020c40b8cd919a63284665848307622d3c66d41b58142020c9bd8cd119a632849be80050a6a014a0afc1b5102d03f66898d17073233d2050c0a12176020c3ae8816814342d404180870606001419590bb19b2336c65087db0c3e116402188a3196a4ae413694d5090a010c21988a30f76333c65a849d05e63352041c327010606c485a815f0a4634c41fb80051962076c68b81270142121428e8d23047a34a42198d110cea12744fe89e90592283c07e423d850e0dda041c32701060f54002909529061fdc3d583d9077a34ac60f823d074d0ef61de83d487b342d43ae8cb287ab020c2fa8005064e42d4302845909ee307c4304083864e42d404186050866001444384b10a3a1164a3d86c281070ef40028327183e42d4a4183a727b632cc68c8cc5090a020a1dec75d064f0c9c4318075075b0a9c8a185c3036a49fa1ced44308750c9e0d88327000a01140af808706560e7493982f319623ffc691439d80a613040ad9288864f0c9c22e8087000a42543fa909706561204a2b937d00a50c9e1938087073a00145a78cfd004e120419543a7a9062d3c67e439d800a09cc043839c864f09cc043832710c200141cec28306550c9e1b494a70c0a00142a081e3064d0e6e4318b4f00e90cae0028c7519ca0e6c1958d16873712c41cd90bb169e3344a418d1887370e6c60f8d12873712c41cc8cf526f6529c6688ca904e6150477184870fee009c42d8d192372096415385c31a36455c14b439986d212c41cc882b10b633948c68b4f1a310e660b984b10dc611741e984e9197a12f41798d14865706c463a830781723392107d171054e42741468f9d041e45e4012917c859f01a443b85130a1e10c4ab19526857300dc904802c856702e44654265807e22f43d784c102ca4a22019c03f006600120aecac915860dac56b4105858a0b2459840fd8e7227241cc89cf01fa27343a3874b139626fc8598a9b068a168c1f095a1087227043598215022a271432092cd0a3a14542e6864d0c1a16dc05392f111b2120428340fd93920e644e7873920da26dc18389cb0e9a26fc0ae8595218a168c1f082b3138609941d6860901fa26ec4de89c705720b3c1958104860f1d54339830721a64b1428e82b30b6e20da1ccc7410e7a1d144e689cb0ec626fa1cbc4ef101219ba1c8c53d0a7e40921c3c3dd07b50e0633e8381205a0e1c82995651a4e4524154829b0872407482882a720aa11942b387d907a90e1eab28d27055247a48c24381886a5594693435f806e0cbe05a802c8607057c02b88da85f3519463542ed98fe0b7605c8cee857b02e40164277817231f20afc03711b9014e0298cc323360b72029c0532336) (ReplayFast.packedGroup 6 0x84a02cc13919d233bc0ea8ce2808301040024053802e077a020c01500a6033409c80170106010463e8c7918da31bc2da81fd0c3e1222020c01500a603342f98081008200fc02c80a104264e42050c457081a04e43c1877b10b64924674918d1699016601f8041002a014c06684570272005c6918cfb02f2023c3c0909727ca03f2029c0170106068400280150106014c02c826d03da44ec3de40598106005c1538879069e005409c805918f231b463b8c6f0dc64d4c1f88173278a20aa02cc0150411014e09c808300ea349467e8c7f097a05e401981508083005c13a83f319d900560208015000a005c041852305fa014c02c8c7d18da31fc6408c6f08b207f430f871b10410166291803305ba005c05c8ced01f20aa42da861d0db9014e09c8017010631e46918ce9169a34941c080330b6a187c36e4041969e005609c82f1002a00140a08139010602c4802811300a602840208058814304e40508d248163020c17681390106016438384f9002a001404180b100a64e0c06383e316e650c45c08b771706031622d947a816304c408980408143005c0418d2f18fe33bc3d08cb28083103400b8083008231f463384591795010600b80410b6a077a020c45b08d2067420691d503f500560a0818b29c2001409c808300a60214050801516e631e463684c30082031427e85290162517c71b8c6b05de4c3c08882a718fe11a423740b180d204e405840c5810631b409c8c7916de2dcc278825922be31fc062846908de31aa058cc230145010609c808318f231cc231800508b2103463a849d0cd247d441885b50fe231fc84a82f8802b148ca708053031600541148041060d005609c801502820b7c05c8ce5055204e4a218433016233bc34287e519d508a609c801480834bec02041fb8172328a0d0c1df18f9050611e814082c715fca6d8f928283020c63a81410106058c63f81fb002e31f430f813918f208a46398473093a148c0d08c80845300140418141002e31f422c813918f2058c63f81fb08fe10cc63d853b08321fdc417829d0a4632020a0c00502c607ec041917302c601d400b8083028231f40b88139002e0504691816300ea12f40418c7d007e4a2468b4141892208a42da847f03f6009c0b180750272020c11e8c7918d612f44298c6f0272020c63c846908ae10340a08236847b02e40fd42298922058c03a81fb08fe009c041822918d605cc0ad8c6f046f0d6c634422982c6084e0b8807483f7058c23f8139002e020c6748c6d19da33bc0fd8075000a05c4106c4bd08d216d42308081081a00fc2249249089a1e143f7808f0ba610820fdc47f002e33b40b18cef0b6a04e46748005081a020c636846100c62dec9a687f70fde1fe4434942b0f0a014c00981fb0916328a0fdc01719da16d40418c6d08c2233409c8ce9253e09b41f98523228a0aa414d855082c7058c00281fb041302e40f68ce50256339a0fdc00502c607b423f84ef0b8e085405c806302d217045bd9175194507b600b826d03da2374676913b04e233620f6c26d04f209fc466913b1991077e05c8cec82c70014041802d02c631dc63a839d031b04e40418c79097a2db45b8802d0aea45c463987170016211400080ac82c7148c0418c75002e31b4016847f1902058c63d823d18d651945a74163810631d400b8c7d08b204e463c8b6f16e610cc639947b18ce13bc1b0917482b31194427800100060ab20a0c08509824954a2b41398142020c28e80e90272148464086db18da18ac1fb8c7504120504016800509021104415882f28b61d3a0a0c51d02820284041813918da31fc30f80e902c6020c09c802d1e3e0d640ac819682c7020c09c85211902028422e8c69010a0cfc26088231fce10cc6394159810604e4636802d01424da4a0a8c6f069e098a0a0c0a1010604e46368c7f18f6050463982b100090506041813918ea00b4a4a8877000a31a40cc84030a3a31da09cc005014204e413c8ce50282328c46683f308c20d6445180528283028409c8279119a0fcc9b4835100a6147467384c1011233949448004827302e40028ce502561474673412b82e20e7a050c01719da020c13b402180160f5a00bc1090142005c09580830b7a0a249ae821518362fbc0ec92b123b600842ce9201108e4f7c0a08693170e093c5d18a26804302840958865054a008400b81590272058c1868b8b171207ec5c2416382564d740ec828917de16f410a8017031a058c03a83870f3d058e09c808318f2320401083f7002e31fc38d846902564d741a785bd042a056434c8c6926ca0504637840502e629d20acc12b027247749ae412b8256077a09cc12b010605640418017031a2dcc5b785bd0452220c0b19365042a00141a7807500a6179410493370272319a0efc08302b30634635412b82120634095815901061674637412b825605640ed8083031a31bc63b81df0412093417a8083190200841fb820d18f6005c63f862114522b4c1d981ed0be1077e041818d190231e400b8c7f0e3618e463d862103b6093417a8af28257020c00b802122e6148c01080b902b2020c637828d01060564637802103be005c2de808319020fdc0ed82f5049a08dc00982150c7231e402984690e3604ac0ce8ad918ce2a8c10984ef080e487c19c8e3683db020c6408c7b21422af463a41df82b2458c430415982b2))))) (q (q (q (ReplayFast.packedGroup 6 0x120c4fa956500a605b44d7803708ba1b6c315872913f222ac0c0871081570634039c4390005003e0bd8167001e02ac03988bf0872000cae582ae80e702ac039802d02ce003c0bd804301ae4a4c0bb8161034e000c0f48433114e4df439240d7806e073c34087730872000c06b889d025e05dc194412f806e1a0406b889d039e1dcc55d83288157003c0bd801f02ce04bc055804302da05d40e28003261a046c3fa87f925261e443bc86c50fce08cc55b41c580e600b40bd8167001e00dc055804302da077c0ba92930d8a14ec31484eb0389077e949868082eb05ec0b3800f00e600b4055816d006e226c363805911a104b60f6889a815701cc0168037001e05ec0b388bf0f6a231402c815310ea04b2039c07302f6059c00788bf097a3fe2039c167001e115c0bd801f025e05d403980ab23ca50b43fa826d04f2425c34085bd044502ae0ba803f252501ce0ba803f25261b1a007c17b003e059c46086a3001e1f24039802d08b602ac001843728f621f2055c073005a007c0554073803e003c3e486a31182059c0bd80370872236400187eb0fde1feca5b843310f9003e0b3801f118205ec097807303fe003c001843503be21f2039c01f0a8601cc070802c80e705ec0b3801f025e2304021853f083e1fbc3fd87f70f56003c00186a3006e10d446c88cf10fa51c433c400f8086046c10485430a7e08c420f87f70fea1fe43d587910ef201cc007800d03d61f9c13681530116025c0164209816a07fe85d802c82cf007c0b384ac83db506415441a782a605d40d0c8750059059e0bd801f01fa1ee40d086e101061a9423484bd034e00b422f817510ba208c40781ed0a06209c3c787fb0076020421a819f02ce0edc2fe842a83db127421a819e834305ec35281ed08ba1ee400f80fd02da474c413881d0d9a02ec0018435034215920fec4770302049c4d741ed82f61a943dc801f092203f44698037005a117c0ba885110ba09b441392c70f1e07b4ad28765032e1bf4534811906fe03620f6c6a511a600dc016845f02ea07b42ed885d104e2074428826d258e42142db86e90802506421a811b000507b62198439033e2b7c001417b82f61b243d78fff0dd9075636d86e8834f00dc02b88d2830742ec2df417b8f96007e00f87af02f6060c016417b8a3a22fc096926d10ea10d445e815329762222096c18d0005007e26d81d5000604b400f80b5005a00dc0bd8052825b075400182e303aa000c0d3851d075202d40168037025a1af43ea845928f6229c21981fe83ab069c28e81d503fa121408c81ed006e16dc01680131eae02e445541ed83da00b4936843903ff148c09686bd0faa227c46f8459026d04b6340812d113907f636481fb0a0e07bc22c804324da10e44708601246614eca0041fb806e07be159802c83ab069c28e81d5006e00b41598037005a07b60ef843503cb02e433141d58a3a069c21c81d5005a10d4159816903be2354331863b04f21b2a0efc45b28f607920eac435111e22dc4248773107a1d6209bc485023204da0d3d209005a147435286ed052249b443a84351162054ca5d819e834312740cf418d817622ea0c1c0b9117505e60b98aba82a321d41d791d6828328042c58a04822b04542ad413982ae05bc45941138cc60894363411182ae22aa07fc6c50c764bec44f40fd825e12b424187b881d719543218492819b066c3a440b18a4211b2054c35f0005028600a802c8107000c1978037003e015c03ac00300a702ec46840418176000a00fc1830005005e85a802c802b02d4001c003119a020c15e4011ab3a08d40524005859627d2001c14101060054020801f16e62dbc63b801102a6014c633800300ea31ac0028c75010631b400b8c7d0902009c0c68c7e80eb0744142946705d60144122824101e603fc9bf40038106007c0298c67002e31f400a8c7708ba04e463c8b6d16e201040a08c7b000a103463a83d70fde002c639944318fe16d4001942b283a31a2029c0110106005400f816d18ed00460418017003e31f400a8c6d027231e40298c7f0b6a187c234801080b307fc9f240118272020c63c8c7718ea005c63e845d02820014206848112ea4a92001c083002e31f46368c6b04e604e463c84690c3e12f463d82f50a7a07bc2ec8cf910ae004400187a880a7007c0418c75054e005463b813918f201040a094430142029c639924b18ce03ac093849d090627ba00fc01500a6001402c84e70152334c2a086e5002a02a403a82a70b8601040a081532a72543c1ae801e815305c4029805909ce001401984610272023c3c09097015233549f28cd0815302c4029846100660164273808f0f06216c002801508e24bf40548481043902c6029846100660164273808f0efe1fcc3bd8005081a020409c8ce91992492426e8ca30153010409c80b9014233ba00fc0c323ee456ca91801f2ad6069c05440a1854e450c14b80a7004a0194974943e80b30104a3280a1002a01d4142800500a601640588481024e033410682dc819b050409c8ce9195a09e43c440b18272345468c8ca9090e083202cc041266e519c2d68041266e14dc02882eb050a0744a3287b102825074a3380a1002a01d400280530272005c57d80b126d614bc2ac8645094a50bc2308081083a1b943f7827900b102c66048afb028204e415190c301ea06cc8b540a1802a) (ReplayFast.packedGroup 6 0xaa201bc03b006e027c00d4075892202ec06e839280330064a9f401b800e00ec01b80750146006c04a94f9012501d6001811d00ea00dc01d8193024e000c2488515015202ec06e40a993f6148405581b126f627d405482a9141e0b2c4f340ab836227044fa82c9055202a639e87450c2e27e203ac007006e024c00d80a5012e015e2878670806f00dcadb800700ea1484941803b03220fec01b849100ae049c094906706960d1c89b8a6914fe288c28a82c51506020e3a182a880eb001c290803b03220fec01b811d000644dc28a8513092256dc53b84af14fe10e485790b3274e2abc59982a880af1244adb89ae80770bcc003403780ea015c22f8037010600ec08c827d01723c2a041c0b91d8d01d6043803480af02e47d18037800e021c24880b5000649647568191006e015c05c8ecc80af001c92c845b0172228c7884037800e44dc0cc928324b2120405c85210a2a0aa45418037023226bc83382111ab900de2018ea8806b001c8b684a31e3d00b6a11800680575254003401f9ec207e200bc51d05e2001a007c00705fe44da003c0070872007a003c01700ea001c01b802d0056003c00a806f019a4f743fa90970902116c0958171017209b44738057002e01d401a8007006e00b4015800f002a01bc06693dd0fde1fec3b8920d0fea425c40f84810a4202a4220812d05521b5425786210c2a17c2015c01700ea003c0038037005a00ac070405780ae001a007c0170a3a00d4211843b001e02c40bf80830156034428e80350846001c01b802d0172044a055c007001e062c50f40838a3a00d421180750876003c058817f000e00dc016826d0106062c38485290bd214dc37280b90221020e136851d006a108c03a843b001e02c40bf85230156001c01b802d007e116c04180d1011e1b943bd87fb002e03fc34f80d7113a22cc24783f50b0a08e206bc0d1006a108c0038037005a03fc34f92fb169a0fd411c862d022503460038037027200b2058c751000d02ae01a84230876148c054d39b001e429c3e84083806a11b433e88df299633fa03ac2b9000d015e01b812e806b007c21a8007006e0794016402b800e00dc0168481269a1fd484b81710256110413686d5258d007e0548006802f07ec003c007005607bc03a87ca800f003c01a8017003e001c00a84391135007e01a80b9003d014e60490c306f500d60158187000e00ac21c87c8800f00ac003803500a6015c01688cf11a2020c0988157016a044c050c4350005020e00780cb115613341d4888b14aa1dc202bc0070056015c0074075a16a003a02bd0b5119d014e015851d119d00d63668007857a00d431480bb000600ac007935110ea42d49398153112e235c21a83f110fa52ec351852106aa1c440038b3c806b003c05d80030056236443f82bc805700ac001825100ea014c0158003006a00b400781790176015a03ac0750057014c0078035005a49cc01588d30faa06e4050402b806a00b485d8035005a475c136887502a6003c93993510056160c029838501561b8c041862903c21b32041c5d70106215c26087f307ae22c2055c6fd107206e4459408388ba471a015c02b11a600ac01a802d0106028685d85548107014c240800f006a00b401588d1008a02ec00180a124e6149c3ea402b806a00b4029800f00561b3444d8439000605e402bd4a701f100ae0158053006a00b400780cb04e6020c2ed82830176034443a8002805700d4016805700a6003c05585f7005606aa055c439000602aca53800e8157015c0c180ab108205e441c40ab8056003a029c8cb00a61804041c4390081014e01a802d0a0e232c020800f119618a402b875926a21cec93988e1098200ac40a853d0d1500d6904817109b6003c01a80b911960e8c46892fd10e602d4001824728ce03e41f99318806b02e401f8171001e032c465889b11a24a2436584bb0982222a00fc017001f003c0298083003e00d446084ad015600b401b88d90f961164451824911ad02ae00a8053806a007c00788c10f9612b421c87c900a600b422d81370a421f12029c035003e12b43e584390f92003c460803711b2148422c81370f8900d60078521001e014c001801f01621ebc07e843511121ee42488161006a02ac4638037005a099415b821f02ce1eca058c053000610d4007801f092205840508035016203f4290817508ae14d409b92411aba237c30d800d01ae0adc1e7875a82eb0464374819f28320c5c40d881911a61df4412878d0ff600dc220802d0daa00ec85483b704da003496388930dc102c605086ed090e477c02187f5212e416447080b11102102c28382b7043e1d640b3c5b90c42159c2bc8b4882c300d43008053000600d40078167005a00dc25b852102c1059e01a842e80a700d402980bb1135014e05a80bb005a00dc46880bb016a00b40078521117605b4199806f024e00dc029831705510586055803502c21ba418b85da82c300d405580d7034e154c29d854110d904be217802c81af035c22b8535025e1b6c1b788df08ee3374016412f896e04dc28040d783aa234a055c0350f6a231446387b90a761b6c05093010f5d02860a98171034100d621c801f092200d2029c5210162141c36d8052806b003c0508037015600d405885070db635743764053898e232a01ac0ab0006003c09380a1022e148401b8035003e)) (q (ReplayFast.packedGroup 6 0xcc00194b71f3e01a4108815102ae02046ca80950d82003c3fd8fa10066000ca5b8f9f02a202046ca809502ae024c12a815304663ea422e8199023a136c76380dd0922049c42e844f13c6209c4168f0b0f1e1e8c0fe80d903960dac07c419d9f5212347d54081802a00ce007880f039e06647d094970715003e4118fa104c636540078fa5097a099405a817100060a3c0e78439086a1b540cc8fa71f3e52ecaa88f0b1f560674963400f84ca098c6ca845f01023e84425882309b600dc05a800303be003c0f08439086a148414d8fab1e163e9c7cf82a908ca18842b381bb098250d420786df100e14dc36a80f90b6600cc2f7426584c636544118fa904ca3e9405a800303c23c2c19f84be84cb3ea41318d9508be02047d088230ef602d40b88003051e073c21a81991f3e103c32c849d08c6000494a85cb2721098e7d0882303623ea422e82631f4a099407c94a707d23b1a132c26326a63e92131c4db006e00eca538f0b07a603e2119c0b5036236520cec26d033a3b1c4288fa0833b077c02e82530ad900ce0d88d951f46117c0b8826d05263d1c01e808f0ef6203c78584c1006614847d2819d1f4202d47fb838b000500ce7d1828d055209b45fe80631f52098c01e80331e8e073c11981de84c705c49c88781212e0cfc33b8f0b2a3e3e9212ccd9f1b42368c6ca911b28d62014001414d829a366c0ad8d6884a3114c989831c849f068488c42498a5e534a107c21b068a0ffa004c20f0581001e00480068137026c003424786b2001a122c619000d09061678006841f083c00341a38346001a11ec675000d08e63468006846f510c00342358f9a001a119c7c7000d08c62cb8006845315dc0034225a296001a111d179000d087e1d68006843b306c003421ba76a001a109cb4f000d040e0818006842356740034209853e001a0ffc2d7000d07ee941800683f348f400341ef988a001a0f6d431000d07ae8a1800683d3467400341e5a876001a0f1c87b000d078692c800683bf452400341d9a6fe001a0ead189000d073e89b800680cf019c00341cd8546001a0e2c2a5000d017602e80068147028c00340a5814a001a0d4c1a9000d01a6034800683833f347ea8fb703d23b4a056c4c3015906fe287813f267506ee34f85988373001c0e680ef2942028a09bc003024e10fc09b416382c6001a0d3c5731f623f2c7e48fcf1f9a22347de41a586962a4a008c011000d06860038067043602920cfcd9b02e603e20c6c309062a101a053c0070ba206ec05340b7816e2eea0a0c31f063206ca07ec0fd140e282c2c38a0281fb03f40a0418b95ca0b84020418787864fcc1e240ff83b2051ca86865a81cb42ec0724041800e03fc0c38dd727b6010489b914923ae001c023805d037e167a020c0411f8103fe07f8dd7030f02e47e040ffa06606c481c80ff007601d479a94a7030e3fca07fd037031649cc07f9032831706c481c90331e6a3f040ce80b91bae061c7f994a71dea2f4c8074187800e13047e08323075a40ea0bfc5fb1e46285c548406b800e01a443b92d30aee05fc086806a8307372c6b7819d02f505fea499563063a05da0bdcd6f1b8e37242018db680e301c44f089e506d627b20bcc51d00e905de7fe853108a905d67b78f791d8651ec7c14167861648d20b0c0070b6a01a438d861d0c05055e43b800682a34b4c003413985ce0f0209bc139026e271c2c98a008273281c4e48589140504de2c2858d138904be4d889af095626d2096c37107120e3c1be8b228257118ca5b849d0c6e2002089c055096503ee02a8463093a03ec4fe874113fd01960038065034a028a088c007002610ecab1942e819f2ebc0678ba481ff3bd481b8fff201d03f62c28591141102c690994f517323dfa054c6eb01520e447c540a9a9ea14f47b64075800e01d40418f1f22aa0fec01b8491016202a46e980b91f7902c66dc80b91f4102a68aa80b101fa121c05440fd800e02c489b819917a635c405c8f0e8163356c05c8eca8153000c0938117135d020e003803505e64dec0c94075800e00dc03a8f1f010602c40018875015202e46dc8dd91ab636146e9842d1ae101d6003803505e6064c041807502a2000c058c083017602a2041c083036200d2041c00701064ed429080371e3e03f41fd835506d20344203849100060d041a283392292003c21c84350162536c1468a2314fe28e452d8a7b21d503f69ac8404810706c40418035806a0642041c00701060dd429080371e3e0fec06884910006003c04d80b115062a04534873f01ae0aa2070c0f9017236aa041c1b1000e00dc248852101a2000c89b9259001e10e4ad983fb03224e9c0588a8314d229fc04180d781721112068c0bb013f02d46cc407580ea02a400386d5006e02e405d8003226e49640cc809f01a235c41fd84151b72374c6c284c10e45034643a91d70776064a04fcf3720223bdc5e9903480eb001c2488075015202e405d800324b2027c1fd8191082a29a2054c007006e3ef47658fa10122078c1798f0e80eb00dc05485371476000c0938074819b0b2c56e4075800e072405d80751f7a3b2c7d081a903c63c3a054c491006e07240e080b10152024405d80030872537c2fc90108163001c06e80b90176105400182f3013d02ae15380068153001c94189f1155604a41a583470a42145456d855b058a) (q (ReplayFast.packedGroup 6 0x2afc56780cb1f8d016e019800f02a210cc029806908624b948a3806f00320934113821102ae07b41f794d722ca0ff407980f901ba10fc0578fe102e63f2a019c053001e01a4108815102ae01bc28e852308660aa40198431044e4fb4972811105a2190c11486af221a0452019c10d0a2e439425281b327fa191413086af270600cc0a7402d80a6003c016806b0c6a016a016c43302a2055c03485130cda00b202dc00f0866014c04c8085016a016c6ce4099801e014c21980b500b6366a042c085001e014c0358019000e02647a583371d9649cc04f40998a4a003c029800700724a4c04c859d00550266219805a810b003c21980b50362367a02ac76900a9020e0038f4b0d623d32038d4f500c23d4a015c19f02de03e200cc019001e00ac28e805327f601ae2198157063601aa015c00f00e2020c015852481070064007815102ae01a49fc935d0a1e145c0a3836280e3006400781ed00c616749ef4019801e10cc00c8053846e003a015c02b005b055c28793fc805705440ab80690c16144c21840198032147400781ed02a207340ab8063003207e4034802d03f6074485d806f000e01d4028802b05d203e46b5819501ca0474029820322c209b429b86e504b1014e174911d0682014c4d590ad159a0d9c539402b803201d4028800f03f605440e68069042207b40378063266e519c88e95bd01e20a140ab81d100d2020c99b87b109524e042184019801e05440e68069042201bc00c802b099a2fe4ab1825704c210c4367847909520614019939b049e0812019c52309f20aa420281148057003c00c8151039a42ec034821102ae01bc01581b31846059c21f810d15f610c4a4993ed0af6190c07586b500660a144418205072a0e842918115055100ce07c818f01ca04bc0d7816b1aa500ae0a8815703da01a40318167041100660e8800f02a2073485d80192176003c034821102a2055c0f6806f00c606cc0b38afb0412008a00cc00f00d2001c01c806f0ece124421f812701ba008c12780e901a227dc22b80190f7612644fa84310b22524c4f8402380de001c248843f024e037407480d1261a1fd440f84b90d363f8400cc0b51b3d005e01180c10451003e00780170032529c07c9273005600cc29080d3097a13047894033802e0064a53804d012a003c019802b0976085412d80f900de10142928f4503f6013c02a91f325c242bc00d81b10e2901562ad82a8809f134404d402b8066005c00c804d012a09b48608153294e03e4939800f000e00e40d890bb0056148406992891f5e3efc7878fc501323f0a015c00705521c540279289012200aa027c0071f9e3f343e18f4c8067087c00b402b88ae3d7200dc07102b9005e00780b5000e365c6cd80171b3a572c6cc4017816a003c6cd8007007636640a694af1ad1003e00c80b5216a003c28e8d9c801f02d400c90b5002e368c6cc85230552365c02a800f0e3604ac056819906ad00660078ec91d960064766806f0a460aa428e843f024e3b3c053823d01f50066037800709b6572c00d8ece802b16f414685ea801f003c00a8019019601d47e44019802a006428e8fbe8033005400c80b50a3a3c4c9ed8d9c803300ac042811b000e121402a8039081a54fc0aa88a300321e2c3c8878d0fda10f422c87fb0eee206c9a4860f0b1212e419a866103b900ae00a800f1f6614747d84015800e00540078fb11f5e1af405a8f0d27b6365a00ac0070056027c003800f002a00ac291821f05523f1411f93db1e1d00ae242872e802b032c7de80dd0e5d003e0038487007205b4270844709b6032c03a800f002a05b40038457090e045c29c91df016a36747d98d5d0fea1e4440f87ef0ff601bc976849909223efc09381fd079203e434d82f706020e3417081c1052a3d3a00acfff000d003e00391df0fea425c3c89447000e479c7894007802a3e7c0078fa30a460aa400384390a3a000c7d08fa5047a029c08e80b501f64cac6ca40079f4e003c7d1852305523e8434f8007000604740154007844a001a015c00f1f463e8400a8f9f022600aa003c00f1f463eac28e80071f52003c7d18523055218747d080151f3e3e9411e80a70dcd001e7d081b11b2a003c7d18007005714747d24007802a3e7c0078fa3016a127400184390a463e9c1548007248e3eac0f38f0a802b003c7d1802b216a365421a8014805702840078fa300564f6c092402b9e163b1c05f803301f2177c0158fa50986055c0cc81350f361e3c7d0811901aa3d1c21a8003016a42ec6ca403380563e940078fa300661c0438482a91f52013c78584c302c208dc7d5404f9d8e003c7d18fa10232054400980330e121c0421a8433024e3e9c12493ed274e03f2019c069001e3e8c0ab8033200a10cc1cb81508067055c0158069001e3e8c108852302ce0aa487b84330d6e0452015c00f0a3a3e8a007c4db001e41c4019804f1f3e01a40ab8151005606647d08f0b006e4d5421a80bd000602d46ca804d033b1afc04a404f8066003c02781a91e160214260819d1f5612347d4850f042d067610f8d95016a02061128002809f073c0018033001e02d46ca803b1e16021426081b1043e0672019cfa5001e1fec26d80811b2a3e840198003023a52dc7cf8157046606647d481bb009a013c76380dd09223d1c227816d0da23c2c0fe80f88377003c3fd8fa51f42) (ReplayFast.packedGroup 6 0x16d481e4077a8f601da05bd00b20263bb47968463036d020e20680831e723be481f903d08b21e72041c077010611647a186bd1e01020e206947b084a3ac203bcf2f0d7a3bc2035c015004e0174024820900e6086400140638092000a007d1630a3a01dc29182fd080a003c0d880630d6e01ac0f280a52aca02840d194db010602dc0d085cf049502de1548ad515a62b4405c858b1be5020e154876f16762ce405c858f1be501de007830b03ca18d4114400f80c6496c00786930a9a009c409406b80fe156c1f683eb0c721cac0f185b7058211ac95a400f8a4610cc007806389e2085a007c0270296147431c840500a6003c2ad81b1042e02dc12840438436101a01dc21b16cd00e624080390086357c35c8d5880734a4c3869288805b00b4631403580721ac2013c0270ca6191c187830506260b54169851d0a461ccc359840701e6017401d823b0452012c266956d2aee085c27c82990105009e01380f701e603ea013c0f102a6195c3238313004e03cc02e823b014601240258035045201ac09f82170ac2028402e823b0062195c3238311060a01cc03d86b50afa2b940208c5f252630e2013c077020242ec0d8802680770174023823a804f03c40a9806303fe03fc01d810517da009c62d4105957601cc433403b83fe03fc078815318b22fcc022928925261304630803b17c1040603b8101036230f2080cc3306d2297c03186530c8e1724371871303fe2d2c30f8c4080ef297c031865300ee07fc85d8101187a31045f28c270c3e09cc1458b0a8203194c03b81ff217603fc07881530202316467d8bf3294e011403a929318c1040632b865300ee191c85d856103fe297c031810118562fd4145854104e62c22080c6570ca601dc32390bb0ac2297c031861f168e2904079807281ff018c6178c4f18a6520c5f540fb80ba012411d40f797a230cc6178483179903c652f86570c8e0c44182831305a60b64078807501e60174050823b045200c4023804b284e01ac25d807300f61ad42be855f15ca30e4020959b251103ce05d806281e303cc07b8a450091019e03381cd014903ae04d80e98132000a072c56f1e2d00b63448b6b035a00b206dc05d0136004206ac4c10806056c0cc928b00ba028a069c30b020e0404085800303e20862068c26d04f2025401140cdab5e2c0c39e8b0481970414066855c8193354c6cd8fff1b39030602e80a3002a3554060804b00e6458425480cb04a6095c01780c9028a0852065d14f0183124400f82991472287451b82c501b902fe02e80a31aaa065c0d4821100a602842488525047a02d41ff820f068245343b2875f042e114ca19925b0c2609b429b8a27008204bc05f81191ac102fe37280bd8172001a05ac05d014606a4050823d092235540cb80ad016a02e406e40b580ba028c5348a7d0596001c07c85c706da29848de8216815b124420a8a6914ee29f41658afc813f0d341708099003d020605d819a80670344011c0091bb202046e98db91b32005403980410156376c0ac80a11b8d005602e80a48013002400a809e801302b46c28d99016a08b40048ddb013e2ea45d5859d0b7a00cc1468ddd042a1894011862f0bda133ca068dd50e3616b457940239b7202b46c280091bb636642de8215013e0a3410e80811ba6115c02091db037a371c0ab8517004502d60568d850012376c6dc80811ba6115c6cc8053014201040de8dc6815b00245d580d100ba014c02580a10146058c1e680ad0aae07449ae85bd005e11ec10a40ad83a2042c11840098012027e6d580811ba636640b983f10426376c04f803b0a4206546ee84050c4a29c204fc0811ba636e404f8d85008a36ac0b985bd042a12ec60180ad002e0344057c05d00921afc05240ad9b56366404f8d8504de02046e98db91ab613940208053045a036a04fcba917564f7a040c09f010202ec6cc409f8a3a37542918ddd1bb618e40568d5b047e35c40098ddd1bb636641fb85a90176063405080732ac6027c6e340ad8a46377428e8dd51bb6366431c801700aa371c05d805d009200bc0398563013f2d7c020405581760282001c0550005027609080028137048c00140998486000a03ec07d000501ee03d800280f301e40014047808e000a024c0490005012e025800280bb01740014085a45e0f42041c3bf045501fe39c8114802f030c00b404f809e18e2037c693034901b605d801880d7099c03140698d52001a02fc05f01f101862f0824880b70fcc3de405580ba01fa029c439021100ce0e28f9c805b07b4623402380d210c200dcedd013a05a47664019801e01bc0298019086605440e68240803300cc01680530032003c034821102a2055c037801b021a06cc219810d094a062432a86510c8a4d0c24c8199049a4b94011813715ca4e6ca0286b5068a45bc09c80f301f21c4c9648a3506e5008e003840d1fb23f6c0208fd31f961164a7a85b5090211a44b792948037003c0a8843300a601a421892e50c8619540378019049a4fb4113803302ae07b4031817727fa149407f81bf00464e6c8b48761034a52fc07c812d0035008e0038053001e10cc016815100d210c49f6856325ca1954031864303da055c019817701fe09a4292873927fa06fc25d822703d2019432792bb00de006412690a30072016c02a86d50e26020c145851100da01840118ac515d2)))) (q (q (ReplayFast.packedGroup 6 0x28c1088015009e009c1f781db00e6012c24881c70392029403480a1047a01d4081953b010604a4037807d067a024c0cb813f027a04ec045802f0c821bec04281f7077d024e00c81c714fe288c52d82c50cca03b453e408b801e05e4025805d0146028411e8491032e04fc09d8b5903a501d6007804b00ba028c01380e9000626bc0d081e9032101a600780a509221a5c31f864b0d26075ca89855913ee27cc2c389f0809f003c17e804f009a01b401d807500c3003c00c8de71aca3ffc1c0404f80320aa417e80b700da00ea026c01919b9010e36585c70902010201dc047269d00d6024805d01d60822012c00f008e024c0c9802380ba028c00a8047012a024c12b813f0429007e0e8828503b10066026826d006a01840628069009a09b4012804f0032054c036801f01ba008c01d84ed1f8500ee01f848108160392011c0dd009e008c6be8da31b4212042a080b2803f003c026804f0ae602e401180d501c10066066800f013e0134027801f018a019c13680190e7207ec04b80c700da022c108803b078e0534173857302b62e5a01dc04300760d0c03140e19af209cc6b34097818e027c026804f003e09b401280190e7208440c3925d00da025c0bf40df818e028a062c04d009e018400f8739048e0206007852480c30064030804c80d3013c02680690032018613693ee809f01840628081009a09b400c873903a2013c103803b0ab50316040804d04da1ce403081d1273d0206030804d04da03148a780810e72013c8f980190ab503160408739009e0064871855a81031ce4030803b0e720134136914f0672010a030c06d00950066007801903a2013413680270e72031c03680a300e6012c035802f00c218c40a18a630416080c03a867b00fa51ba030c00f03a24d741348711018a018411c405580ba028c0258027000601dc0d08c0503d23c3a00cc04d04da006401ac09500da011a00cc00f009a09b401286d500aa006401980351b4635f46cd8045090202046d0841124ed020610b84bb0d6100d6007801900660154026826d004a1b5406f8217097600d402286b10102379201ac00f1b0e363c1fb8457090200d431284e300a620ac37c81aa81bf003c00c803300aa013413680250daa1ce400f8365018a15cc527848101be36346c780e1088202cc4138d8b0fe64c3403940e1801e054c0b6815b1aa2359c36b92e906ba19fc229813281bf00cc033804d004e011405d827300ba028c06f815302da056c6b18d790092030cab581e881bf120422b92850881006602680df00fe0134136802500aa038436a80b9003203742408441104e1fcc9a640e18116013206fc055007e013413680250daa085c25d80e101be003c0b88fbd04e23dc2070c45b0daa038405c800f00323d2c7de805309d20104727882681c300fc36a80df8172006435880dd801e066c7e74055809a001c03480b9009a09b401280070e7203749d380df00aa36da06fc0331b7e370c21181632a89037605d8052814f003c61b8c35174a2f3c4288c30809b0134053806d01b9025e0248073012d037602e80a30a1e19c400a40c5801e18fc324870a814f027c00b806d015d029600780dd0172105204fc00f0e72027a026c00f0e7201b4026804300760d0c0018049013f01d4292404d818e028c02685150199025e35b834b0692000a026c0c5160a01340e38a42809b003c0628b05009a031c05180cd00ea07ec2898b13012e2c843a58b1c812f01b40638211014a025c0e489d8812f012401394030136039c06f8b1f05862c3c255809e809b003c06380a3018a1ce404a8097008e013400c8075014e0384202910d0302521a070cb0505962c72062c00f018a1ce4021803b068601b40668003009201d2066c00f0e721492063c06d00b9031639c80c5018e033433980e115622bfc162801900e61aba070c00f018a033433980c70e721d1455682c9106e1abc00c8052819b1c5cad7873d0e8a2c0a063c0c50e7242ba062cb010c65013e0538353009d0096111802503d501a600380691b8209c47b4400f80da003a04fc03301723012041c22108a254c2038c071000d01ae02586948027017420481f50096000a007c05d0a3a005405180130452041c00780470339003e291851d00ba004c114910d0146059c108953b0142003c035407f89da01ee05c8fc2801f01740518107063e147411e821103d6148c00a8027001e01cc0b186b700fe0b4427884f500c2171412b825f08fa042c37b804b00f6007c0c5401380d6148c02e81eb009e005400784cd0026095c13092b9010600740258b5b029e007c20282fd09f20332041c05d03d601ac00a801304ae098403992392572019c05084cd22be160412f80650a3a08f410880a30a46013c013800f005e031c09d8083000642bc01d807f29a613d404f81d503ae03f40e181c90a3629bc2c28a6c813f003c186833b0dee0de404f80e08107003c9ab951920ce0d1ca89833d00fe20fc0da86f706f21b54572801f1b620bf41ef8cfb00be1c82035c523002a1474007806b0026095c13092b92472028404191b4816f02e46e2408387020aa40418d2d016e02e401940b788b20aa4a3d80b91ac9020e81e90311e0203146fb4077809603a2035c38100ba084405181eb045254ec0b3831f020e028403580b70106110c07880771e0216d478140f1a07e) (ReplayFast.packedGroup 6 0x5401980f70142002c11e807301b2033c00180f32a62189c03780c901962bf2001c06d000200240028003003a00c402580132512362c56d80fb05922d1a002c0df00da00040d080e300ee0d042048d8b0009002e00480ed00710026063806d00110006063806d036200ac000800981f207ac05940018032040c06f806d00a614840d8802b001202840058ba51b7a36fc6db84bd292e1964aa88831000200346e1878d0f320edc16093551aae00a46b6400b803201b429081b10056002406a8045176235d40058d89009600ea005c01900da0054029802b0a4206c40228de90142372c22b800b037a02ac6f6403b803201b403281b10076167405f403b803201b401380150a4200ea022c103003201b40d8802b0012120422b80a1008a4a4c20d81730fde203ca4b859d1b51011600c810300da009c00a8fff0a4206c401580090142000401880450cb208d407f8d831ab2019401dc0eb002e03ba005c01900da040c29081b10056002405080071b2e2e7c5cd8d9d08ae120400586590002106a015c0b9000e00ec0af801900da00ec05c80070a42014c7df8fff1d961674015403b8032037c03680b9000e116c0508521016e02ec06e8085016a51ec97d82c1014a0234014c049002e04fc02f80f48033013400c801500da013c024805100d200a401a4019802a01b4050804f007602ac02b845702f2018485d801880af01b407c80a2809f01b4027804700a1013e00a806d00e60284055803b01ce0134056804f00f20e0c02d4051802a037c04a8057010100ee0368097009a014401d80d300e642ec02e81b10046031405495c50292022a081c19901bd030614d8014804f031c108401580da005200fc027003d003e00780c0817f003c05f40cf801e033a080c00f034d03fe007818281fb003c0bd406f804e01ba01bc00f006d03ee0078edc803300640ba40f9801e066a07bc00f0f2903d600787028037003c00d40f3804e46aa058c00f016103c60138a9281df009c16140ed801e0fea073c019055102a600c80a881cb003c0f740e3804e07a2070c00f1e61036e01381d481b3003c24840d7801e0642069c01919fd03360078c4a800b001459740c9800a2cb2062c019204902ee0078fc8816f003c7de40b5801e3032059c00f1bc902be0078fce815b003c00c8de6814b003c76640a38032003c826409f801e317204ec00f18ad026e0078bd4812f003c00c901a8127003c806408d801e3c42045c0191e59022600282cc810b003c7d8407980323742034c0191b21017600c8f6c80b700646fc405180323712027c0191be500a600c8bba800b0014027806d00ba01240518073005249cc04a80d300f100a6002804f00a201b4039805b07e200ac024805d00d200a40178521002d01a60078007181a30746028ba105024c62014c029000a01b4024805100be018c042806901dd0216007800500da00a402f8063002a0884027805100e6016c1f8802b00ba028c1088049004e065409e806503d252d407480f5053242b427d85b080eb00a40dc8069a42207ca02fc049013a036a015c00f00ba028c0248015004e148405080170362047c017802b0442085cac18703013a036c03e806f144e306202dc00f00da017405180050092014402783ef01f2016c0d88521002e085cac18703013a036c03e8ba3155d016e002806d0092013c02d8521012a005c057405b80da0054055800f00a20fbc02783a519f601b4039805f00d20a6402d406980da001400a8035804e00d202dccfb01f2102402d8b1701721f3a028c06d00e60174051800500920054028804f004e0fbc2ce8067081201a431f86fb05de52fc042802901c60b1c3568074810b012402e802f015e09741df4069801e013c02e8005009201a4185809b05ce51bc0be80798a4208a2034c051009e167420480150156019c02e80a3000a0124a53802704961ad4050800329b62a4c57281d680a3013c002802700a2167499b806d00ba005403980eb041218fca76404f8032001415482fd294e035c0078019000a0bf4a538069055201346e28bb9176e379c6c88457090202ec02280a1009e106c6e8951f00160e02034c00505fa0d6c00282fd294e0134027c00f003237146f3803301aa35ea012c06d01410016036800500760092002c0a5001e05e4050823d07de01a400281c7015900160078005009e16740cb406982f201e405c800f000e006c2e3806880f3003c0bc80a1057e001c034808d00f23f247d88fbd28f63b3203cc00f000a029415f800702f201a49a687f5212e1e4400d8089039209b402e80a307de17fc93384411e263b3c36a80b501b20b6ca074069801e03240034005800a544c03c4005801e006405284910392071c034805d0146013c4d78197032204f409889e3000a0ee41da810f13f227444fb82bf06620802002c00f003207244f183cb06d2071c4d789dd064a02144fc8545000a0fe2042c01906d207240e389af07761d5c4e889fb057e4b5c3eb87e280f3003c0528491038e05e402e80a30422005401383ef020654eca98812900de46ac19e807914fe288c0608a5b06d20d7453083cb255a29f203cc00f020604a419e805d014605e4108953b092201a402783ef032e04ec03c805d01460054013802f014201cc299823d08121a3c129940f24421bc203ac6fb0d0d01a6007817900ba)) (q (ReplayFast.packedGroup 4 0x400180910dc9004e0328008801704c4004c06d00e6002400580068013037c013806d002a0304002800100261024004801702ce0c6ca9d824b00c6028406c80ed01ae00640558101090229e451182bb00e1006600180010dca171c24080b08027037c0098141002f148400c40138012005403680df00d600d406d803702cd002e05c8002801300040018041001601ec00180df018e01b4025800904da0fcc068806703a201ac602801f005e026417240098006004c29d8008802700540368003020611840498c311e52130443780351dcd002e06080030082003400984610bf2002c00380931ec63ca4314803d045e059404487bf011d004e000800d1eea404429f800a801b000c000807e8017000c004c0e10dc900160438003803214840028003018e00240f58dec801300040368005000637ac6de8d9d001202840398dcb02b237a2002c01500da037c0638047012a094c011810b0451000e0008103002a00240018dc108ba001c25e8033004a08f46db849d292e20c40558dc3056a187c4c14003818e005403681030002009c00480030092005c019802f04420284039800500be018c00580fd1b9a373c0328059296a335a005c103292e20c441987f10ffe54544224005800200243448bb5046a2da40108bb28007002425e806d01be) (q (ReplayFast.packedGroup 3 0x544c01f801d04f201549498c10803b000c0008017005a314200dc06d000a005c0018001002201cc053801902e250b40218bd68023031c004800d03a21d9a006c003001a05c400681530022000c00280b900350066001801708b60334072809d28f6026a008c06d01f20044122809e8023002400980c700da009c00b804908a2030c02f801100c64bbc03a400d800602f400180b9000600540368017000200fc00c800d01560374240801d25263f5200ec01500da005c00180ab01ba09fc7a7820d1ea9006603680c7003203e40f580ae8033000c000801708b600fc0478781212e006424093e523b23d3c2a08fd48033) (ReplayFast.packedGroup 2 0x1b4006804b0006001400080e8800b005400980da80030054063800901be00040368013000a000c006804b010603c419e80110c4e01f40e8914f005e0a1409d800e8007004400d800300160062001c0010006001c13c8c3e8017000c005806d002e00440b8801b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32834 : (runProg 6 (evenMask 217) (s32834,get4 s32834 0) p32834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h88 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s32834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7723,(R u1 Z3 1)⟩,⟨Z927,Z5042,Z927,Z927⟩,⟨(R Z1654 u88 88),(R Z6460 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2829,Z7042,Z2829,Z2829⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3860,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,Z5163,Z1115,Z1115⟩,⟨Z2128,Z6730,Z2128,Z2128⟩,⟨(R u121 Z2980 121),(R Z7153 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4272,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1374 27),Z5461,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2401,(R Z6839 u98 98),Z2401,Z2401⟩,⟨Z3200,Z7291,Z3200,Z3200⟩⟩,⟨⟨Z705,Z4632,Z705,Z705⟩,⟨Z1512,Z5996,Z1512,Z1512⟩,⟨Z2646,(R Z6949 u98 98),Z2646,Z2646⟩,⟨Z3376,Z7557,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7764 u98 98),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z5077,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1737,(R Z6488 u88 88),Z1737,Z1737⟩,⟨Z2864,Z7063,Z2864,Z2864⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3890,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1173,(R Z5204 u120 120),Z1173,Z1173⟩,⟨Z2193,Z6750,Z2193,Z2193⟩,⟨Z3071,Z7170,Z3071,Z3071⟩⟩,⟨⟨Z593,(R Z4356 u120 120),Z593,Z593⟩,⟨(R u91 Z1393 91),Z5508,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z6872,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3233,Z7348,Z3233,Z3233⟩⟩,⟨⟨Z737,(R Z4720 u120 120),Z737,Z737⟩,⟨Z1533,(R Z6056 u88 88),Z1533,Z1533⟩,⟨(R u100 Z2676 100),(R Z6979 u88 88),(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3469,(R (R (R Z7645 u88 88) u98 98) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7833,(R u1 Z43 1)⟩,⟨Z1019,Z5100,Z1019,Z1019⟩,⟨(R u37 Z1875 37),(R Z6562 u98 98),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2931 121),(R Z7109 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1216,(R Z5348 u120 120),Z1216,Z1216⟩,⟨(R u37 Z2285 37),Z6774,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z7213,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z654,Z4448,Z654,Z654⟩,⟨(R u91 Z1425 91),Z5750,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2560,(R Z6894 u108 108),Z2560,Z2560⟩,⟨Z3269,Z7388,Z3269,Z3269⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4943,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1549,(R Z6122 u88 88),Z1549,Z1549⟩,⟨(R u101 Z2740 101),(R Z6998 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3551,(R (R Z7669 u88 88) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1083 85),Z5129,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1915 37),Z6678,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z2948 57),Z7127,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z488,Z4188,Z488,Z488⟩,⟨Z1330,Z5394,Z1330,Z1330⟩,⟨Z2348,(R (R Z6819 u88 88) u98 98),Z2348,Z2348⟩,⟨Z3176,Z7244,Z3176,Z3176⟩⟩,⟨⟨Z678,Z4532,Z678,Z678⟩,⟨Z1483,(R Z5869 u120 120),Z1483,Z1483⟩,⟨(R Z2592 u98 98),Z6913,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R u112 Z3302 112),Z7519,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z896,Z4989,Z896,Z896⟩,⟨(R u91 Z1586 91),Z6282,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2784,Z7023,Z2784,Z2784⟩,⟨Z3604,(R Z7686 u88 88),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z7735 u98 98),(R u1 Z7 1)⟩,⟨Z933,Z5048,Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6470 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2843,Z7047,Z2843,Z2843⟩⟩,⟨⟨(R u8 Z259 8),Z3864,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u85 Z1128 85),Z5181,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2138,(R Z6736 u88 88),Z2138,Z2138⟩,⟨Z2999,(R Z7157 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z5475,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2407 u48 48),(R Z6844 u98 98),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3204,(R Z7332 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z715,Z4644,Z715,Z715⟩,⟨Z1516,Z6024,Z1516,Z1516⟩,⟨Z2651,Z6954,Z2651,Z2651⟩,⟨Z3390,Z7563,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,Z7784,(R u65 Z31 65)⟩,⟨(R u91 Z982 91),(R Z5084 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1788 u36 36),Z6512,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2872,Z7067,Z2872,Z2872⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4060,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1193,Z5266,Z1193,Z1193⟩,⟨(R Z2221 u108 108),(R Z6757 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3076,(R Z7176 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4372,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1397 27),Z5606,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u57 Z2497 57),Z6878,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3246,(R (R Z7355 u98 98) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z765,Z4904,Z765,Z765⟩,⟨Z1537,(R Z6074 u108 108),Z1537,Z1537⟩,⟨(R u100 Z2687 100),Z6983,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,(R (R Z7649 u88 88) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7839,(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z5107,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1883 37),(R Z6630 u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2935 121),(R Z7114 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨(R u8 Z1220 8),Z5361,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z2307 101),(R Z6794 u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),(R Z7229 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4464,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),(R Z5807 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2565,Z6898,Z2565,Z2565⟩,⟨Z3277,(R Z7503 u88 88),Z3277,Z3277⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4948 u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1553,Z6164,Z1553,Z1553⟩,⟨Z2753,Z7003,Z2753,Z2753⟩,⟨Z3568,(R Z7673 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5139,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z6715,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2952 57),(R Z7132 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z499,Z4220,Z499,Z499⟩,⟨Z1347,Z5405,Z1347,Z1347⟩,⟨(R Z2353 u48 48),(R Z6824 u88 88),(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨Z3182,(R Z7251 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z682 16),Z4548,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z5878,Z1500,Z1500⟩,⟨Z2606,(R Z6920 u88 88),Z2606,Z2606⟩,⟨(R Z3312 u120 120),(R Z7528 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z905,Z5004,Z905,Z905⟩,⟨(R u91 Z1596 91),(R Z6364 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7027,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3616,(R Z7693 u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R (R Z7751 u98 98) u108 108),(R u1 Z13 1)⟩,⟨(R u27 Z938 27),Z5060,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6476 u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7051,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3874,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1138,(R Z5187 u120 120),Z1138,Z1138⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6741 u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7161,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨(R u91 Z1384 91),Z5485,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2414 112),Z6853,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3208,(R Z7337 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z719 u80 80),Z4688,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1524,Z6031,Z1524,Z1524⟩,⟨Z2658,Z6958,Z2658,Z2658⟩,⟨Z3417,(R (R Z7636 u88 88) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3752,Z7795,Z35⟩,⟨Z1005,Z5088,Z1005,Z1005⟩,⟨(R Z1817 u103 103),(R (R Z6544 u98 98) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2881,Z7086,Z2881,Z2881⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4076,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1204 8),(R Z5323 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2239,Z6761,Z2239,Z2239⟩,⟨Z3100,Z7187,Z3100,Z3100⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨(R u27 Z1401 27),(R Z5721 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2525 121),Z6882,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3259,(R Z7377 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R Z772 u80 80),Z4913,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1541,Z6084,Z1541,Z1541⟩,⟨(R Z2695 u120 120),Z6988,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3509,(R Z7654 u88 88),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,Z7845,(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),Z5112,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1899 101),(R Z6644 u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2940 121),(R Z7118 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z475,Z4148,Z475,Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5368,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R Z6799 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),(R Z7234 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4492,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1469 u21 21),(R Z5828 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2578,Z6903,Z2578,Z2578⟩,⟨(R Z3289 u48 48),(R Z7508 u88 88),(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4957,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1560 27),(R Z6206 u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2768,Z7008,Z2768,Z2768⟩,⟨Z3575,(R Z7677 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3832,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1107,(R Z5144 u120 120),Z1107,Z1107⟩,⟨Z2086,(R Z6721 u98 98),Z2086,Z2086⟩,⟨(R u57 Z2956 57),(R Z7136 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z507,(R Z4240 u120 120),Z507,Z507⟩,⟨Z1353,(R Z5413 u120 120),Z1353,Z1353⟩,⟨(R u112 Z2358 112),(R Z6828 u88 88),(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3188,Z7264,Z3188,Z3188⟩⟩,⟨⟨(R u16 Z686 16),Z4600,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1504,Z5955,Z1504,Z1504⟩,⟨Z2623,(R Z6925 u108 108),Z2623,Z2623⟩,⟨Z3339,(R Z7546 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z910,Z5023,Z910,Z910⟩,⟨(R u16 Z1620 16),Z6388,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7031,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3633,(R Z7713 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R Z7756 u98 98),(R u1 Z18 1)⟩,⟨(R u91 Z964 91),(R Z5069 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1733 u36 36),(R Z6480 u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2858 u103 103),(R Z7058 u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3882,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1147 u88 88),Z5191,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z6745,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7165,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z578 16),Z4336,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u91 Z1389 91),(R Z5503 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,(R Z6867 u108 108),Z2424,Z2424⟩,⟨Z3213,(R Z7341 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨Z1529,Z6040,Z1529,Z1529⟩,⟨(R Z2668 u36 36),(R (R Z6975 u88 88) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3443,(R Z7640 u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R Z7827 u108 108),(R u1 Z39 1)⟩,⟨Z1013,Z5093,Z1013,Z1013⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6554 u98 98),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u57 Z2916 57),Z7092,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4100,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1211 8),Z5337,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2249 u36 36) u48 48),Z6768,(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨Z3105,Z7209,Z3105,Z3105⟩⟩,⟨⟨Z643,Z4420,Z643,Z643⟩,⟨(R u91 Z1421 91),(R Z5743 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2542,(R Z6889 u88 88),Z2542,Z2542⟩,⟨Z3264,(R Z7382 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z778 16),Z4928,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1545,Z6099,Z1545,Z1545⟩,⟨(R u101 Z2732 101),(R (R Z6994 u98 98) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3527,(R Z7658 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1073 85),Z5116,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1911 37),Z6662,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u121 Z2944 121),Z7123,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z482,Z4172,Z482,Z482⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5372,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2325,Z6803,Z2325,Z2325⟩,⟨Z3167,(R Z7238 u98 98),Z3167,Z3167⟩⟩,⟨⟨(R u16 Z674 16),Z4508,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u85 Z1475 85),Z5854,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2588 u98 98),Z6908,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3294,(R Z7512 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4965,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1572 27),Z6230,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2776,(R Z7019 u108 108),Z2776,Z2776⟩,⟨Z3593,(R Z7682 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3841,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1111,Z5159,Z1111,Z1111⟩,⟨(R u121 Z2106 121),Z6726,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),Z7142,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z511,Z4256,Z511,Z511⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨(R u112 Z2371 112),Z6834,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3195,(R Z7277 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z691,Z4612,Z691,Z691⟩,⟨Z1508,(R Z5982 u88 88),Z1508,Z1508⟩,⟨Z2641,Z6929,Z2641,Z2641⟩,⟨Z3359,(R Z7551 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z920,Z5027,Z920,Z920⟩,⟨Z1628,(R Z6452 u88 88),Z1628,Z1628⟩,⟨Z2813,Z7036,Z2813,Z2813⟩,⟨Z3641,Z7718,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7724,(R u1 Z4 1)⟩,⟨Z930,(R Z5043 u120 120),Z930,Z930⟩,⟨(R Z1655 u80 80),(R (R Z6466 u88 88) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2830,(R Z7043 u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3861,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1116 u21 21),Z5164,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2130,Z6731,Z2130,Z2130⟩,⟨(R u121 Z2981 121),(R Z7154 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4280,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z5462,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2403 u48 48),(R (R Z6841 u98 98) u108 108),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3201,Z7292,Z3201,Z3201⟩⟩,⟨⟨Z706,(R Z4633 u120 120),Z706,Z706⟩,⟨Z1513,(R Z6004 u108 108),Z1513,Z1513⟩,⟨Z2647,Z6950,Z2647,Z2647⟩,⟨Z3378,Z7560,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3742,(R Z7765 u98 98),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z5079,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,(R Z6490 u88 88),Z1765,Z1765⟩,⟨Z2866,Z7064,Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3891,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1186 85),Z5207,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2217 u108 108),(R Z6752 u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3073,Z7171,Z3073,Z3073⟩⟩,⟨⟨Z605,Z4360,Z605,Z605⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨(R u112 (R u104 Z2475 104) 112),Z6875,(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3234,Z7349,Z3234,Z3234⟩⟩,⟨⟨Z739,Z4724,Z739,Z739⟩,⟨Z1534,Z6060,Z1534,Z1534⟩,⟨Z2677,(R Z6980 u88 88),Z2677,Z2677⟩,⟨Z3475,(R (R Z7646 u88 88) u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7834,(R u1 Z44 1)⟩,⟨Z1029,Z5101,Z1029,Z1029⟩,⟨(R u37 Z1876 37),(R Z6564 u98 98),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2932 121),(R (R Z7111 u88 88) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1217 8),Z5350,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z2291 37),Z6776,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7214,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z656,Z4452,Z656,Z656⟩,⟨(R u91 Z1426 91),Z5751,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2562,Z6895,Z2562,Z2562⟩,⟨Z3271,Z7396,Z3271,Z3271⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4944,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1550,(R Z6124 u88 88),Z1550,Z1550⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6999 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3563,(R (R Z7670 u88 88) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5132,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z6680,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2949 57),(R Z7128 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z492,Z4192,Z492,Z492⟩,⟨Z1331,Z5396,Z1331,Z1331⟩,⟨(R Z2350 u48 48),(R Z6820 u88 88),(R Z2350 u48 48),(R Z2350 u48 48)⟩,⟨Z3178,Z7245,Z3178,Z3178⟩⟩,⟨⟨Z679,Z4536,Z679,Z679⟩,⟨(R u85 Z1487 85),(R Z5870 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2593 u98 98),Z6914,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3303,(R (R Z7524 u98 98) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z898,Z4993,Z898,Z898⟩,⟨(R u91 Z1590 91),(R Z6354 u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2786,Z7024,Z2786,Z2786⟩,⟨Z3613,(R Z7687 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R Z7740 u98 98),(R u1 Z8 1)⟩,⟨Z934,(R Z5051 u120 120),Z934,Z934⟩,⟨Z1659,(R Z6471 u88 88),Z1659,Z1659⟩,⟨Z2845,Z7048,Z2845,Z2845⟩⟩,⟨⟨(R u8 Z261 8),Z3866,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1129 85),Z5182,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2150,Z6737,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7158,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4300 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z5477 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2409 112),(R Z6845 u98 98),(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3205,(R (R Z7333 u88 88) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨Z1517,Z6028,Z1517,Z1517⟩,⟨Z2652,Z6955,Z2652,Z2652⟩,⟨Z3412,Z7565,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,Z7786,(R u65 Z32 65)⟩,⟨Z989,Z5085,Z989,Z989⟩,⟨Z1791,Z6526,Z1791,Z1791⟩,⟨Z2874,(R Z7083 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z354 8),Z4064,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1194,Z5279,Z1194,Z1194⟩,⟨Z2226,Z6758,Z2226,Z2226⟩,⟨Z3089,(R Z7178 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R Z615 u108 108),Z4380,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1398 27),Z5661,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2499 57),Z6879,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3252,(R Z7357 u98 98),Z3252,Z3252⟩⟩,⟨⟨Z768,Z4908,Z768,Z768⟩,⟨Z1538,(R Z6076 u108 108),Z1538,Z1538⟩,⟨Z2688,(R Z6985 u108 108),Z2688,Z2688⟩,⟨Z3495,(R (R Z7650 u88 88) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,Z7840,(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z5109,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1885 37),(R Z6632 u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2936 121),(R Z7115 u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,⟨(R u8 Z1221 8),Z5364,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z2310 101),Z6795,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),(R (R Z7231 u88 88) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4468,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),(R Z5812 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2567,Z6899,Z2567,Z2567⟩,⟨Z3279,(R (R Z7505 u88 88) u108 108),Z3279,Z3279⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z4949,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R u27 Z1554 27),(R Z6186 u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2762,Z7004,Z2762,Z2762⟩,⟨Z3570,(R Z7674 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5140,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6717,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2953 57),(R Z7133 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z501,Z4224,Z501,Z501⟩,⟨Z1350,(R Z5408 u120 120),Z1350,Z1350⟩,⟨Z2354,(R Z6825 u88 88),Z2354,Z2354⟩,⟨Z3184,(R Z7253 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z683 16),Z4552,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1501,Z5942,Z1501,Z1501⟩,⟨Z2613,Z6921,Z2613,Z2613⟩,⟨Z3323,(R Z7529 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z906,(R Z5008 u120 120),Z906,Z906⟩,⟨(R u91 Z1597 91),(R Z6374 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7028,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3619,(R Z7694 u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R (R Z7753 u98 98) u108 108),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z5064,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6477 u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7052,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3875,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1139,(R Z5188 u120 120),Z1139,Z1139⟩,⟨(R (R Z2167 u98 98) u108 108),Z6742,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7162,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z565,Z4316,Z565,Z565⟩,⟨(R u91 Z1385 91),Z5487,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 Z2415 112),(R Z6863 u108 108),(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3209,(R Z7338 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z720 u80 80),Z4692,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1526,Z6032,Z1526,Z1526⟩,⟨Z2660,(R Z6971 u88 88),Z2660,Z2660⟩,⟨Z3420,(R Z7637 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R Z7819 u108 108),(R u1 Z36 1)⟩,⟨Z1008,Z5089,Z1008,Z1008⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6546 u98 98),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2884 u40 40),(R Z7088 u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4080,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1207 8),Z5328,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2244 u36 36) u48 48),Z6762,(R (R Z2244 u36 36) u48 48),(R (R Z2244 u36 36) u48 48)⟩,⟨(R Z3101 u108 108),(R Z7203 u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z621,(R Z4408 u120 120),Z621,Z621⟩,⟨(R u27 Z1402 27),Z5723,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2529 121),Z6884,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3260,(R Z7378 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R Z773 u80 80),(R Z4917 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1542,Z6088,Z1542,Z1542⟩,⟨Z2700,Z6989,Z2700,Z2700⟩,⟨Z3510,(R Z7655 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z7847,Z88⟩,⟨(R u85 Z1069 85),Z5113,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1901 101),(R Z6646 u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2941 121),Z7119,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5369 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),Z6800,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,(R Z7235 u88 88),Z3155,Z3155⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨Z1470,(R Z5832 u120 120),Z1470,Z1470⟩,⟨Z2580,(R Z6905 u88 88),Z2580,Z2580⟩,⟨(R Z3290 u48 48),(R Z7509 u88 88),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨(R u65 Z866 65),Z4958,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z6210,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2771,(R Z7016 u108 108),Z2771,Z2771⟩,⟨Z3579,(R Z7678 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3833,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1108,Z5146,Z1108,Z1108⟩,⟨(R u121 Z2093 121),Z6722,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),(R Z7138 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z508,Z4244,Z508,Z508⟩,⟨Z1354,(R Z5414 u120 120),Z1354,Z1354⟩,⟨(R u112 Z2359 112),(R Z6829 u98 98),(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3192,(R Z7272 u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z687 16),Z4604,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1505,Z5956,Z1505,Z1505⟩,⟨Z2624,Z6926,Z2624,Z2624⟩,⟨Z3341,(R Z7548 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z911,Z5024,Z911,Z911⟩,⟨Z1621,Z6390,Z1621,Z1621⟩,⟨Z2806,Z7033,Z2806,Z2806⟩,⟨Z3635,(R Z7714 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R Z7758 u98 98),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z5070,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u36 36),(R Z6482 u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2860,Z7059,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨Z1148,Z5192,Z1148,Z1148⟩,⟨Z2172,Z6746,Z2172,Z2172⟩,⟨Z3052,Z7166,Z3052,Z3052⟩⟩,⟨⟨Z580,Z4340,Z580,Z580⟩,⟨(R u91 Z1390 91),(R Z5504 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2434 u103 103),(R Z6868 u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3219,(R Z7342 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z726 16),Z4708,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1530,(R Z6053 u88 88),Z1530,Z1530⟩,⟨(R Z2670 u36 36),(R Z6976 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3445,(R Z7641 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7828 u108 108),(R u1 Z40 1)⟩,⟨Z1014,Z5096,Z1014,Z1014⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6556 u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u57 Z2926 57),Z7093,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4104,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1213 8),Z5338,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2276,(R Z6769 u98 98),Z2276,Z2276⟩,⟨(R u57 Z3106 57),Z7210,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z645,Z4424,Z645,Z645⟩,⟨(R u91 Z1422 91),(R Z5747 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2553,Z6890,Z2553,Z2553⟩,⟨Z3265,Z7383,Z3265,Z3265⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4938,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1546,Z6100,Z1546,Z1546⟩,⟨(R u101 Z2734 101),(R Z6995 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3539,(R Z7659 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1077 85),Z5118,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1912 37),Z6666,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u121 Z2945 121),Z7124,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z484,(R Z4176 u120 120),Z484,Z484⟩,⟨Z1307,Z5384,Z1307,Z1307⟩,⟨Z2329,Z6804,Z2329,Z2329⟩,⟨Z3172,(R Z7241 u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z675 16),Z4512,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1476,(R Z5857 u120 120),Z1476,Z1476⟩,⟨Z2589,(R Z6910 u108 108),Z2589,Z2589⟩,⟨(R u112 Z3296 112),Z7516,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z883,Z4980,Z883,Z883⟩,⟨(R u91 Z1580 91),(R Z6246 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2777,(R Z7020 u108 108),Z2777,Z2777⟩,⟨Z3596,(R Z7683 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3854,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1112,Z5160,Z1112,Z1112⟩,⟨(R u121 Z2109 121),Z6727,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),Z7143,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4260,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨Z2374,Z6836,Z2374,Z2374⟩,⟨Z3197,Z7278,Z3197,Z3197⟩⟩,⟨⟨Z702,Z4616,Z702,Z702⟩,⟨Z1509,(R Z5984 u88 88),Z1509,Z1509⟩,⟨Z2642,Z6931,Z2642,Z2642⟩,⟨Z3372,Z7552,Z3372,Z3372⟩⟩,⟨⟨Z922,Z5028,Z922,Z922⟩,⟨Z1636,(R (R Z6454 u88 88) u98 98),Z1636,Z1636⟩,⟨Z2815,Z7037,Z2815,Z2815⟩,⟨Z3642,Z7719,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7726,(R u1 Z5 1)⟩,⟨Z931,Z5044,Z931,Z931⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6468 u88 88) u108 108),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2831,Z7044,Z2831,Z2831⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3862,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1126 85),(R Z5179 u120 120),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2132,Z6732,Z2132,Z2132⟩,⟨(R u121 Z2982 121),(R Z7155 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4284,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z5463,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2404 u48 48),(R Z6842 u98 98),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3202,(R Z7308 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z707,(R Z4636 u120 120),Z707,Z707⟩,⟨Z1514,Z6012,Z1514,Z1514⟩,⟨Z2648,(R Z6952 u108 108),Z2648,Z2648⟩,⟨Z3380,Z7561,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3743,(R Z7767 u98 98),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z5082,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1786 u36 36),(R Z6492 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2868,Z7065,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4052,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1188 85),Z5211,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2219 u108 108),Z6753,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3074,Z7172,Z3074,Z3074⟩⟩,⟨⟨(R Z612 u80 80),Z4364,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1395 27),Z5596,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u112 (R (R Z2484 u80 80) u108 108) 112),Z6876,(R u112 (R (R Z2484 u80 80) u108 108) 112),(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩,⟨Z3239,Z7350,Z3239,Z3239⟩⟩,⟨⟨Z761,Z4728,Z761,Z761⟩,⟨Z1535,(R Z6064 u98 98),Z1535,Z1535⟩,⟨(R u100 Z2681 100),(R Z6981 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3488,(R (R Z7647 u88 88) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7837,(R u1 Z45 1)⟩,⟨Z1030,Z5103,Z1030,Z1030⟩,⟨(R u37 Z1878 37),Z6580,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2933 121),(R Z7112 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1218 8),Z5357,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2299,Z6777,Z2299,Z2299⟩,⟨(R u121 Z3137 121),(R Z7227 u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z657,(R Z4456 u120 120),Z657,Z657⟩,⟨(R u91 Z1427 91),Z5752,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2563,Z6896,Z2563,Z2563⟩,⟨Z3273,(R Z7501 u88 88),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z789 16),Z4946,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1551,Z6146,Z1551,Z1551⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7000 u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3564,(R (R Z7671 u88 88) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3822,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5134 u120 120),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z6713,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2950 57),(R (R Z7130 u98 98) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z497,Z4204,Z497,Z497⟩,⟨Z1344,Z5403,Z1344,Z1344⟩,⟨(R Z2351 u48 48),(R (R Z6822 u88 88) u108 108),(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨Z3180,Z7247,Z3180,Z3180⟩⟩,⟨⟨Z680,(R Z4540 u120 120),Z680,Z680⟩,⟨(R u85 Z1493 85),(R Z5871 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2594,Z6916,Z2594,Z2594⟩,⟨(R u112 Z3306 112),(R Z7525 u98 98),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z901,Z5000,Z901,Z901⟩,⟨(R u91 Z1591 91),(R Z6362 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2788,Z7025,Z2788,Z2788⟩,⟨Z3614,(R Z7691 u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R (R Z7748 u98 98) u108 108),(R u1 Z9 1)⟩,⟨Z935,(R Z5052 u120 120),Z935,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6472 u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2847,Z7049,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z263 8),Z3868,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u85 Z1130 85),(R Z5183 u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2162,(R Z6738 u98 98),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7159,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z5478,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u112 Z2411 112),(R Z6846 u98 98),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3206,(R Z7334 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z717,(R Z4680 u120 120),Z717,Z717⟩,⟨Z1518,Z6029,Z1518,Z1518⟩,⟨Z2654,Z6956,Z2654,Z2654⟩,⟨Z3413,(R (R Z7633 u88 88) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3749,Z7790,(R u65 Z33 65)⟩,⟨Z1001,Z5086,Z1001,Z1001⟩,⟨(R u100 Z1799 100),(R Z6536 u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2877,Z7084,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4068,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1199 u88 88),Z5316,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2227,Z6759,Z2227,Z2227⟩,⟨Z3091,Z7182,Z3091,Z3091⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4388,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1399 27),Z5717,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2516 121),Z6880,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,(R Z7361 u98 98),Z3257,Z3257⟩⟩,⟨⟨Z770,Z4910,Z770,Z770⟩,⟨Z1539,Z6078,Z1539,Z1539⟩,⟨(R u100 Z2689 100),Z6986,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3496,(R (R Z7651 u88 88) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,Z7842,(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z5110,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1888 37),(R Z6640 u108 108),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u121 Z2937 121),(R Z7116 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z471,Z4140,Z471,Z471⟩,⟨Z1223,Z5365,Z1223,Z1223⟩,⟨(R u101 Z2311 101),(R Z6796 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),(R Z7232 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4472,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1446,(R Z5813 u120 120),Z1446,Z1446⟩,⟨Z2568,Z6900,Z2568,Z2568⟩,⟨Z3282,(R Z7506 u88 88),Z3282,Z3282⟩⟩,⟨⟨Z830,Z4950,Z830,Z830⟩,⟨(R u27 Z1558 27),(R Z6194 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2764,Z7005,Z2764,Z2764⟩,⟨Z3572,(R Z7675 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z1095,Z5142,Z1095,Z1095⟩,⟨(R u37 Z1974 37),(R Z6719 u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2954 57),(R Z7134 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z504,Z4232,Z504,Z504⟩,⟨Z1351,Z5409,Z1351,Z1351⟩,⟨(R Z2355 u48 48),(R Z6826 u88 88),(R Z2355 u48 48),(R Z2355 u48 48)⟩,⟨Z3186,(R Z7256 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z684 16),Z4592,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1502,Z5953,Z1502,Z1502⟩,⟨Z2616,(R Z6922 u98 98),Z2616,Z2616⟩,⟨Z3326,(R Z7530 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z908,Z5010,Z908,Z908⟩,⟨(R u91 Z1598 91),Z6378,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7029,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3620,(R Z7696 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7754 u98 98),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z5065,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6478 u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7056 u88 88),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3880,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1140,(R Z5189 u120 120),Z1140,Z1140⟩,⟨(R Z2168 u98 98),Z6743,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7163,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z574,Z4320,Z574,Z574⟩,⟨(R u91 Z1387 91),Z5494,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2418 112),(R Z6864 u108 108),(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3210,(R Z7339 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z721 u80 80),(R Z4696 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1527,Z6036,Z1527,Z1527⟩,⟨Z2662,(R (R Z6972 u88 88) u98 98),Z2662,Z2662⟩,⟨Z3437,(R Z7638 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R Z7820 u108 108),(R u1 Z37 1)⟩,⟨Z1011,Z5090,Z1011,Z1011⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6548 u98 98),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2885 u40 40),Z7089,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4088,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1208,Z5331,Z1208,Z1208⟩,⟨(R (R Z2245 u36 36) u48 48),Z6765,(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨(R Z3102 u108 108),(R Z7205 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z640,Z4412,Z640,Z640⟩,⟨(R u27 Z1403 27),Z5724,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2537,Z6885,Z2537,Z2537⟩,⟨Z3262,(R Z7379 u108 108),Z3262,Z3262⟩⟩,⟨⟨(R Z774 u80 80),Z4918,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1543,Z6092,Z1543,Z1543⟩,⟨(R u37 Z2703 37),Z6991,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3512,(R Z7656 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,Z7848,(R u1 Z92 1)⟩,⟨(R u85 Z1070 85),Z5114,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6648 u108 108),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2942 121),(R Z7121 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z480,Z4160,Z480,Z480⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5370,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),Z6801,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z7236 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z672 16),(R Z4500 u120 120),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1472 u21 21),(R Z5834 u120 120),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2582,Z6906,Z2582,Z2582⟩,⟨Z3291,(R Z7510 u88 88),Z3291,Z3291⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4960,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1570 27),Z6212,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2774,(R Z7017 u108 108),Z2774,Z2774⟩,⟨Z3589,(R Z7679 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨Z1109,Z5147,Z1109,Z1109⟩,⟨(R u121 Z2096 121),(R Z6724 u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2974 121),Z7139,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z509,Z4248,Z509,Z509⟩,⟨Z1355,Z5431,Z1355,Z1355⟩,⟨(R u112 Z2367 112),(R Z6832 u108 108),(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3193,(R Z7274 u108 108),Z3193,Z3193⟩⟩,⟨⟨Z689,(R Z4605 u120 120),Z689,Z689⟩,⟨Z1506,Z5958,Z1506,Z1506⟩,⟨Z2626,Z6927,Z2626,Z2626⟩,⟨Z3351,(R Z7549 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z913,(R Z5025 u120 120),Z913,Z913⟩,⟨(R u16 Z1622 16),Z6394,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2810,Z7034,Z2810,Z2810⟩,⟨Z3637,(R Z7715 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R Z7762 u98 98),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z5073,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1735 u36 36),(R Z6484 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2861,(R Z7061 u108 108),Z2861,Z2861⟩⟩,⟨⟨(R u8 Z308 8),Z3884,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1158,Z5193,Z1158,Z1158⟩,⟨Z2175,Z6747,Z2175,Z2175⟩,⟨Z3064,Z7167,Z3064,Z3064⟩⟩,⟨⟨(R u16 Z583 16),Z4348,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u91 Z1391 91),(R Z5505 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u104 Z2463 104) 112),Z6870,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3220,(R Z7343 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z728 16),(R Z4712 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1531,(R Z6054 u88 88),Z1531,Z1531⟩,⟨(R Z2673 u36 36),(R Z6977 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3446,(R Z7642 u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R Z7831 u108 108),(R u1 Z41 1)⟩,⟨Z1015,(R Z5098 u120 120),Z1015,Z1015⟩,⟨(R u37 Z1873 37),(R Z6558 u98 98),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u57 Z2929 57),(R Z7107 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,(R Z4108 u120 120),Z406,Z406⟩,⟨Z1214,Z5339,Z1214,Z1214⟩,⟨(R u37 Z2278 37),(R Z6772 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),Z7211,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z647,Z4428,Z647,Z647⟩,⟨(R u91 Z1423 91),(R Z5748 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2554,(R Z6891 u98 98),Z2554,Z2554⟩,⟨Z3266,Z7384,Z3266,Z3266⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4939,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1547,Z6102,Z1547,Z1547⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6996 u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3540,(R (R Z7667 u88 88) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1079 85),Z5125,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1913 37),Z6668,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2946,Z7125,Z2946,Z2946⟩⟩,⟨⟨Z485,Z4180,Z485,Z485⟩,⟨Z1324,(R Z5386 u120 120),Z1324,Z1324⟩,⟨Z2335,Z6805,Z2335,Z2335⟩,⟨Z3173,Z7242,Z3173,Z3173⟩⟩,⟨⟨Z676,Z4520,Z676,Z676⟩,⟨(R u85 Z1481 85),(R Z5863 u120 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2590 u98 98),Z6911,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3297,Z7517,Z3297,Z3297⟩⟩,⟨⟨Z887,Z4982,Z887,Z887⟩,⟨(R u91 Z1584 91),(R Z6254 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2778,(R Z7021 u108 108),Z2778,Z2778⟩,⟨Z3602,(R Z7684 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3858,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1113,(R Z5161 u120 120),Z1113,Z1113⟩,⟨Z2112,Z6728,Z2112,Z2112⟩,⟨(R u121 Z2978 121),Z7144,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1364 27),Z5452,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2380 u102 102),Z6837,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3198,Z7279,Z3198,Z3198⟩⟩,⟨⟨Z703,Z4620,Z703,Z703⟩,⟨Z1510,Z5986,Z1510,Z1510⟩,⟨Z2644,(R Z6947 u88 88),Z2644,Z2644⟩,⟨Z3373,Z7553,Z3373,Z3373⟩⟩,⟨⟨Z924,(R Z5032 u120 120),Z924,Z924⟩,⟨Z1645,(R (R Z6456 u88 88) u98 98),Z1645,Z1645⟩,⟨Z2817,Z7039,Z2817,Z2817⟩,⟨Z3644,Z7720,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7728,(R u1 Z6 1)⟩,⟨Z932,(R Z5047 u120 120),Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6469 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2832,(R Z7046 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u85 Z1127 85),Z5180,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2135,Z6734,Z2135,Z2135⟩,⟨Z2998,(R Z7156 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z5473,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2406 u48 48),(R Z6843 u98 98),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3203,Z7316,Z3203,Z3203⟩⟩,⟨⟨Z714,Z4640,Z714,Z714⟩,⟨Z1515,Z6016,Z1515,Z1515⟩,⟨Z2649,Z6953,Z2649,Z2649⟩,⟨Z3382,Z7562,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3745,Z7783,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z5083,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1787 u36 36),(R Z6494 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2870,Z7066,Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4056,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1190 85),(R Z5231 u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2220 u108 108),(R Z6754 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3075,Z7174,Z3075,Z3075⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4368,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1396 27),Z5599,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u57 Z2490 57),Z6877,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3245,Z7352,Z3245,Z3245⟩⟩,⟨⟨Z764,Z4732,Z764,Z764⟩,⟨Z1536,Z6068,Z1536,Z1536⟩,⟨(R u100 Z2683 100),(R Z6982 u98 98),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3489,(R (R Z7648 u88 88) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,Z7838,(R u65 Z62 65)⟩,⟨Z1031,Z5106,Z1031,Z1031⟩,⟨(R u37 Z1879 37),Z6592,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2934 121),(R Z7113 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1219,(R Z5359 u120 120),Z1219,Z1219⟩,⟨(R u101 Z2304 101),Z6778,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),(R (R Z7228 u88 88) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z660,Z4460,Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z5803 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2564,Z6897,Z2564,Z2564⟩,⟨Z3275,(R (R Z7502 u88 88) u98 98),Z3275,Z3275⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4947,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1552,Z6162,Z1552,Z1552⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7002 u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3566,(R (R Z7672 u88 88) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5136,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1971 37),Z6714,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2951 57),(R Z7131 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z498,Z4212,Z498,Z498⟩,⟨Z1345,(R Z5404 u120 120),Z1345,Z1345⟩,⟨(R Z2352 u48 48),(R Z6823 u88 88),(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨Z3181,(R (R Z7250 u98 98) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z681,Z4544,Z681,Z681⟩,⟨Z1496,Z5872,Z1496,Z1496⟩,⟨Z2600,Z6918,Z2600,Z2600⟩,⟨(R u112 Z3309 112),(R Z7527 u98 98),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨Z904,Z5003,Z904,Z904⟩,⟨(R u91 Z1592 91),(R Z6363 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2797,Z7026,Z2797,Z2797⟩,⟨Z3615,(R Z7692 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R (R Z7750 u98 98) u108 108),(R u1 Z10 1)⟩,⟨Z936,Z5059,Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6474 u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2850,Z7050,Z2850,Z2850⟩⟩,⟨⟨Z272,Z3873,Z272,Z272⟩,⟨(R u85 Z1131 85),Z5184,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6739,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7160,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z5480,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u112 Z2412 112),(R Z6847 u98 98),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3207,(R (R Z7336 u88 88) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R Z718 u80 80),Z4684,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1519,Z6030,Z1519,Z1519⟩,⟨Z2656,Z6957,Z2656,Z2656⟩,⟨Z3415,(R Z7634 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3750,Z7791,(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,Z5087,Z1002,Z1002⟩,⟨(R u100 Z1801 100),(R (R Z6542 u98 98) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2880 u40 40),(R Z7085 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u8 Z356 8),Z4072,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1202,Z5321,Z1202,Z1202⟩,⟨Z2233,Z6760,Z2233,Z2233⟩,⟨(R Z3099 u108 108),Z7183,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4400,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1400 27),Z5719,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2519 121),Z6881,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,Z7369,Z3258,Z3258⟩⟩,⟨⟨(R Z771 u80 80),Z4912,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1540,Z6080,Z1540,Z1540⟩,⟨(R u100 Z2693 100),Z6987,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3508,(R (R Z7653 u88 88) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,Z7843,(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),(R Z5111 u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1898 101),(R Z6642 u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2939 121),(R Z7117 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5367,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),Z6797,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),(R Z7233 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4480,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,Z5816,Z1447,Z1447⟩,⟨Z2574,Z6901,Z2574,Z2574⟩,⟨(R Z3288 u48 48),(R Z7507 u88 88),(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R u65 Z859 65),Z4951,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),(R Z6196 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2766,Z7006,Z2766,Z2766⟩,⟨Z3574,(R Z7676 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1106,Z5143,Z1106,Z1106⟩,⟨(R u57 Z2067 57),Z6720,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R Z7135 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z506,Z4236,Z506,Z506⟩,⟨Z1352,(R Z5412 u120 120),Z1352,Z1352⟩,⟨(R u112 Z2356 112),(R Z6827 u88 88),(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3187,Z7259,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z685 16),Z4597,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1503,Z5954,Z1503,Z1503⟩,⟨Z2621,Z6923,Z2621,Z2621⟩,⟨Z3337,Z7538,Z3337,Z3337⟩⟩,⟨⟨Z909,Z5021,Z909,Z909⟩,⟨Z1606,Z6386,Z1606,Z1606⟩,⟨(R Z2804 u102 102),Z7030,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3632,Z7702,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R Z7755 u98 98),(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z5067,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6479 u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7057,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3881,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1141,Z5190,Z1141,Z1141⟩,⟨(R (R Z2169 u98 98) u108 108),Z6744,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7164,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4328,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1388 91),(R Z5495 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R Z6866 u108 108),Z2421,Z2421⟩,⟨Z3211,(R Z7340 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u80 80),Z4700,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1528,Z6038,Z1528,Z1528⟩,⟨Z2665,(R Z6973 u88 88),Z2665,Z2665⟩,⟨Z3441,(R Z7639 u88 88),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7823 u108 108),(R u1 Z38 1)⟩,⟨Z1012,Z5091,Z1012,Z1012⟩,⟨(R u100 Z1854 100),(R Z6552 u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2915 57),Z7091,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z365 8),Z4092,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1209 8),Z5334,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2248 u36 36) u48 48),(R Z6767 u88 88),(R (R Z2248 u36 36) u48 48),(R (R Z2248 u36 36) u48 48)⟩,⟨(R Z3103 u108 108),(R Z7208 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z642,Z4416,Z642,Z642⟩,⟨(R u27 Z1404 27),Z5741,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2541,Z6887,Z2541,Z2541⟩,⟨Z3263,(R Z7380 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z775 u80 80),Z4921,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1544,Z6097,Z1544,Z1544⟩,⟨(R u101 Z2729 101),(R Z6992 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3515,(R Z7657 u88 88),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,Z7850,(R u1 Z101 1)⟩,⟨(R u85 Z1072 85),Z5115,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1910 37),Z6656,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u121 Z2943 121),Z7122,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z481,Z4168,Z481,Z481⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5371,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),Z6802,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3160,(R Z7237 u88 88),Z3160,Z3160⟩⟩,⟨⟨(R u16 Z673 16),Z4504,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1473 u21 21),(R Z5853 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2585,(R Z6907 u98 98),Z2585,Z2585⟩,⟨(R u112 Z3293 112),(R Z7511 u88 88),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z872 65),Z4963,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z6224,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2775,(R Z7018 u108 108),Z2775,Z2775⟩,⟨Z3591,(R Z7681 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3840,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1110,Z5157,Z1110,Z1110⟩,⟨(R u121 Z2102 121),Z6725,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),Z7141,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z510,Z4252,Z510,Z510⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨(R u112 Z2368 112),Z6833,(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3194,(R Z7275 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z690,(R Z4608 u120 120),Z690,Z690⟩,⟨Z1507,Z5964,Z1507,Z1507⟩,⟨Z2639,Z6928,Z2639,Z2639⟩,⟨Z3355,(R Z7550 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z916,Z5026,Z916,Z916⟩,⟨(R u16 Z1626 16),(R Z6450 u88 88),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2811,Z7035,Z2811,Z2811⟩,⟨Z3639,(R Z7717 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7763 u98 98),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z5074,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1736 u36 36),(R Z6486 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2863,Z7062,Z2863,Z2863⟩⟩,⟨⟨Z326,Z3886,Z326,Z326⟩,⟨(R Z1170 u21 21),Z5194,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2179,Z6748,Z2179,Z2179⟩,⟨Z3069,Z7168,Z3069,Z3069⟩⟩,⟨⟨Z589,Z4352,Z589,Z589⟩,⟨(R u91 Z1392 91),Z5507,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2464 112),Z6871,(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3232,Z7347,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z733 16),(R Z4716 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1532,(R Z6055 u88 88),Z1532,Z1532⟩,⟨Z2675,(R Z6978 u88 88),Z2675,Z2675⟩,⟨Z3449,(R (R Z7643 u88 88) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R Z7832 u108 108),(R u1 Z42 1)⟩,⟨Z1018,Z5099,Z1018,Z1018⟩,⟨(R u37 Z1874 37),(R Z6560 u98 98),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u121 Z2930 121),(R (R Z7108 u88 88) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4112,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1215 8),Z5346,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2284 37),Z6773,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3118 57),Z7212,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z648,Z4436,Z648,Z648⟩,⟨(R u91 Z1424 91),(R Z5749 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2557,Z6892,Z2557,Z2557⟩,⟨Z3268,Z7385,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z783 16),Z4941,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1548,Z6106,Z1548,Z1548⟩,⟨(R u101 Z2738 101),(R Z6997 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3546,(R (R Z7668 u88 88) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1081 85),Z5127,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1914 37),Z6674,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u57 Z2947 57),Z7126,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,Z4184,Z486,Z486⟩,⟨Z1329,(R Z5393 u120 120),Z1329,Z1329⟩,⟨Z2339,(R Z6818 u88 88),Z2339,Z2339⟩,⟨Z3174,Z7243,Z3174,Z3174⟩⟩,⟨⟨Z677,Z4524,Z677,Z677⟩,⟨(R u85 Z1482 85),(R Z5865 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2591 u98 98),Z6912,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u112 Z3300 112),Z7518,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨Z894,Z4988,Z894,Z894⟩,⟨(R u91 Z1585 91),(R Z6256 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2779,Z7022,Z2779,Z2779⟩,⟨Z3603,(R Z7685 u88 88),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3859,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1114,Z5162,Z1114,Z1114⟩,⟨Z2117,Z6729,Z2117,Z2117⟩,⟨(R u121 Z2979 121),(R Z7152 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4268,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),(R Z5460 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2382,Z6838,Z2382,Z2382⟩,⟨Z3199,Z7280,Z3199,Z3199⟩⟩,⟨⟨Z704,Z4628,Z704,Z704⟩,⟨Z1511,Z5988,Z1511,Z1511⟩,⟨Z2645,Z6948,Z2645,Z2645⟩,⟨Z3375,Z7554,Z3375,Z3375⟩⟩,⟨⟨Z925,Z5035,Z925,Z925⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6458 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2824,(R Z7041 u88 88),Z2824,Z2824⟩,⟨Z3645,Z7722,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32834 ok32834)
