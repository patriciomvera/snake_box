import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s40463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549861) (lf 6936714440123032567822) (lf 57349)) (node (lf 122606218076311) (lf 3375481) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543157) (lf 7822203199355556839452) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 1044909888327450632) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 11342651529) (lf 9445872513900345131228) (lf 87971265249306) (lf 11342651529)) (node (lf 88255274414894044227608580) (lf 1116999921246863400) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557138605) (lf 864777997390446622) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321697) (lf 14765416540) (lf 6510321697) (lf 6510321697))) (node (node (lf 86321931657363) (lf 3178761) (lf 120957285662756) (lf 86321931657363)) (node (lf 15772016813) (lf 1117015865977405536) (lf 15772016813) (lf 15772016813)) (node (lf 9445602263833815416992) (lf 7084387488397454164012) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129454243881) (lf 6936696422425988169736) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 981886983818403986) (lf 3391803) (lf 8781713150650979549278) (lf 981886983818403986)) (node (lf 62125695688745) (lf 864774698855563288) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 963875880890449984) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 8117288045344570212364) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1204359) (lf 8658034793) (lf 8707754993589701623822) (lf 1204359)) (node (lf 35736342749209) (lf 3441023) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622825) (lf 8412553052910864777244) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 999897533097164814) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 9961593097067773902854) (lf 9445881521099734106334) (lf 130852219371546) (lf 9961593097067773902854)) (node (lf 1368103) (lf 1026927929101942830) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 6862963506918730334248) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 17181335680) (lf 15772459235) (lf 15772459235))) (node (node (lf 7822230220957683957892) (lf 3178773) (lf 130853695766576) (lf 7822230220957683957892)) (node (lf 59926672416781) (lf 1135043458626453624) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489704943750) (lf 9371900847131911159852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 103363220307976) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 33537319477261) (lf 3195211) (lf 33537319477261) (lf 33537319477261)) (node (lf 106114751766697) (lf 9371954879332323426328) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 9150593983432754987092) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144045712428351662) (lf 7305757406889440149516) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 11074084997) (lf 16980598971) (lf 8117288049742616723476) (lf 11074084997)) (node (lf 12953329823) (lf 878294296783290396) (lf 12953329823) (lf 12953329823)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451359) (lf 846775146571595802) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11879424137) (lf 70926889590897) (lf 8117306070738196004896) (lf 11879424137)) (node (lf 26940786663433) (lf 1035935129162006586) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819226783) (lf 9371810772940340330536) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132901) (lf 1112519965682810988) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 18143619768329) (lf 3277089) (lf 8560280145480326545468) (lf 18143619768329)) (node (lf 103915728511141) (lf 9371648634557661675544) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 7822284274044454305838) (lf 1925339) (lf 1925339)) (node (lf 1941739) (lf 9445723832432693313544) (lf 1941739) (lf 1941739))) (node (node (lf 121506572230797) (lf 3514795) (lf 121506572230797) (lf 121506572230797)) (node (lf 93091568025198314593337364) (lf 8412426952121298173980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120885273) (lf 1026943867859796064) (lf 8120885273) (lf 8120885273)) (node (lf 958563) (lf 8191345237617185357836) (lf 958563) (lf 958563)))) (node (node (node (lf 10134610055) (lf 141304224768237) (lf 122055723565076) (lf 10134610055)) (node (lf 11208532131) (lf 878300893987373086) (lf 11208532131) (lf 11208532131)) (node (lf 33538661785629) (lf 9298275991627431346204) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612319) (lf 1112510065246175268) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10134659219) (lf 141304358969537) (lf 140748226822176) (lf 10134659219)) (node (lf 101716705222821) (lf 1026937276360065108) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744829) (lf 1026913081534218280) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407277777095) (lf 81372987424776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 828746454143238280) (lf 3244337) (lf 130856782774366) (lf 828746454143238280)) (node (lf 11142328850567662002214) (lf 6641602569237720039448) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040845519) (lf 9298023803242437673012) (lf 16040845519) (lf 16040845519)) (node (lf 13429788193594314358828) (lf 8781316788803793485836) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 18144022454287) (lf 3211631) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515699) (lf 9371702679952213475356) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 1144052852273938544) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 81373390077966) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 155655) (lf 16443547829) (lf 96766553096206) (lf 155655)) (node (lf 122606218043535) (lf 3473785) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543145) (lf 8486285986010308657180) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 1044933529236733964) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 221195) (lf 9335178535360133824700) (lf 90170288537626) (lf 221195)) (node (lf 99517413531813) (lf 878300894926897196) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 9150539910550412492830) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490653) (lf 14899634270) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 117110136283283) (lf 3195149) (lf 130852890460196) (lf 117110136283283)) (node (lf 15772115119) (lf 1035953271707844708) (lf 15772115119) (lf 15772115119)) (node (lf 1630403) (lf 9297996777246626889772) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 6493992579054663139336) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 18143888236557) (lf 3522875) (lf 18143888236557) (lf 18143888236557)) (node (lf 62126769446957) (lf 7896161310237346398232) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820693) (lf 9371954901322555981888) (lf 6241820693) (lf 6241820693)) (node (lf 110620845065368920025317422) (lf 9445453618654073847820) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1597587) (lf 141303956185273) (lf 9445795893325266255886) (lf 1597587)) (node (lf 53328528777241) (lf 3309953) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665754) (lf 7822284264148849655836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 1112477078823108628) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 11745222791) (lf 9408965512754617893054) (lf 8560280126788628873242) (lf 11745222791)) (node (lf 11342766243) (lf 878304193998700596) (lf 11342766243) (lf 11342766243)) (node (lf 4228341807) (lf 9297933724652820332584) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 1044943977214443590) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10268893331) (lf 3326229) (lf 8781641067768174051376) (lf 10268893331)) (node (lf 59927477723149) (lf 6198808653873847435288) (lf 59927477723149) (lf 59927477723149)) (node (lf 860169) (lf 1008900882047959084) (lf 860169) (lf 860169)) (node (lf 128108541542568) (lf 120955406614536) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 51129237020685) (lf 3227993) (lf 51129237020685) (lf 51129237020685)) (node (lf 864788446912544936) (lf 1143997876692451352) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108003719927611542) (lf 9298194957620464107604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856946225) (lf 8781496932788888633356) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 738671712145571973) (lf 16846119099) (lf 90169885884436) (lf 738671712145571973)) (node (lf 123705863938201) (lf 878307490923020316) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504365) (lf 8486511165991677591580) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186910) (lf 16577151002) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 11879587977) (lf 70926889525313) (lf 8707655924293503942688) (lf 11879587977)) (node (lf 57727112224777) (lf 1144021520219095098) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 954855487496159272) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 8559919828922833928200) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1677893641) (lf 3522851) (lf 122059079008326) (lf 1677893641)) (node (lf 130304812916909) (lf 7822131139562495524888) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731143) (lf 8265105211006091182126) (lf 7449731143) (lf 7449731143)) (node (lf 1925347) (lf 9445777875628221857800) (lf 1925347) (lf 1925347))) (node (node (lf 121508719763613) (lf 3539301) (lf 121508719763613) (lf 121508719763613)) (node (lf 101716973625493) (lf 9371657643955939688476) (lf 101716973625493) (lf 101716973625493)) (node (lf 991317) (lf 1144037459111051360) (lf 991317) (lf 991317)) (node (lf 2007267) (lf 9445723834631716569100) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13356032135) (lf 139105067180221) (lf 140747421515796) (lf 13356032135)) (node (lf 15235080355) (lf 1116999920575774750) (lf 15235080355) (lf 15235080355)) (node (lf 95509714816837451367415836) (lf 6420223629252828135454) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194654) (lf 16577331248) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 14161207443) (lf 141304224555201) (lf 8707854082677108604960) (lf 14161207443)) (node (lf 128105521160357) (lf 1135023667417153620) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171361) (lf 9298194933431208296488) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 8707529810309797806088) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 32437673631771) (lf 3375413) (lf 140753058660456) (lf 32437673631771)) (node (lf 131404458762415) (lf 774702706307989528) (lf 131404458762415) (lf 131404458762415)) (node (lf 1835214) (lf 1116991671688364084) (lf 1835214) (lf 1835214)) (node (lf 138554371817700) (lf 6936669403027247153164) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 34636831121423) (lf 3342703) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023609) (lf 7084324429206577840156) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 738665109102297096) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 6493947546356924235790) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 286739) (lf 1040503) (lf 108861181181966) (lf 286739)) (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526453) (lf 9371729701549977747484) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 720654013691068430) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 1206988891270258698) (lf 115457138711704186634747966) (lf 8117414153830718210074) (lf 1206988891270258698)) (node (lf 125906229502117) (lf 107213927350316) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 1008893185466564638) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821469) (lf 15570722920) (lf 17248821469) (lf 17248821469))) (node (node (lf 117108257235077) (lf 3326221) (lf 8781713118765142343716) (lf 117108257235077)) (node (lf 128655344107682) (lf 1144039662764933220) (lf 128655344107682) (lf 128655344107682)) (node (lf 6912925767) (lf 9150449846254446313516) (lf 6912925767) (lf 6912925767)) (node (lf 66527500738601) (lf 8191093033839028895752) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 33537051025429) (lf 3350935) (lf 33537051025429) (lf 33537051025429)) (node (lf 11216124835161333678124) (lf 9298113859841822457880) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 120960574963860) (lf 1144019866925006912) (lf 120960574963860) (lf 120960574963860)) (node (lf 131407411994799) (lf 8117306059743079727116) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 872488965) (lf 1121531563521933496) (lf 84672327663636) (lf 872488965)) (node (lf 10625756950164884652056) (lf 878300893584719896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 138001528627387) (lf 9150449837458353291292) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826911) (lf 12013699092) (lf 1826911) (lf 1826911))) (node (node (lf 9597722761) (lf 70927023841377) (lf 8560289133987883630618) (lf 9597722761)) (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 8523341855) (lf 7822257249148155150376) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280612) (lf 1044956071842349148) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10671546515) (lf 3277083) (lf 120958896275516) (lf 10671546515)) (node (lf 12685025453) (lf 7084252369413516525592) (lf 12685025453) (lf 12685025453)) (node (lf 745539) (lf 9150611975841031946284) (lf 745539) (lf 745539)) (node (lf 1925227) (lf 130851011411976) (lf 1925227) (lf 1925227))) (node (node (lf 85837127663781805736280076) (lf 3277149) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 417811) (lf 6346391615862070296604) (lf 417811) (lf 417811)) (node (lf 712789) (lf 9298276022413756923988) (lf 712789) (lf 712789)) (node (lf 70926084186217) (lf 127552744914956) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 2617319431) (lf 70926889492573) (lf 8117360107336654782484) (lf 2617319431)) (node (lf 12953329817) (lf 1026927927893983260) (lf 12953329817) (lf 12953329817)) (node (lf 68723570860077) (lf 9371954881531346681884) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862875) (lf 12013797408) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 792721504878035080) (lf 70926620958785) (lf 8707709967489032486944) (lf 792721504878035080)) (node (lf 89464347790445215167578120) (lf 1026927930309902400) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 70922862567473) (lf 8265105207707556298792) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008067021611172) (lf 6051171642093026263048) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 88520954929289) (lf 3309861) (lf 140750776959046) (lf 88520954929289)) (node (lf 130304812884109) (lf 9150296712871999160344) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 1135002771931398190) (lf 7449731087) (lf 7449731087)) (node (lf 68727060930661) (lf 8707502790911056789516) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121508719730829) (lf 3457383) (lf 121508719730829) (lf 121508719730829)) (node (lf 134702859460757) (lf 7084306414808068325404) (lf 134702859460757) (lf 134702859460757)) (node (lf 794649) (lf 1035953266137808996) (lf 794649) (lf 794649)) (node (lf 2023651) (lf 8707908114877520871436) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2751668233) (lf 141304224719037) (lf 8707854076080038838292) (lf 2751668233)) (node (lf 24741763391493) (lf 878304193193394216) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115557187741) (lf 7822194193255813709854) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 12617441340) (lf 1843297) (lf 1843297))) (node (node (lf 29139004497941) (lf 1157564759124213952) (lf 96768029491236) (lf 29139004497941)) (node (lf 128105521160329) (lf 1035945575126450262) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197728417) (lf 9298275998224501112872) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870067985174806694) (lf 6936669400828223897608) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 85232590957988797898440714) (lf 3506485) (lf 8781641079862801956934) (lf 85232590957988797898440714)) (node (lf 16040583343) (lf 9150368770466037219352) (lf 16040583343) (lf 16040583343)) (node (lf 102157552558725185994768402) (lf 954865383100809274) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554371768492) (lf 8191048000041778364428) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 52228882915343) (lf 3457393) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564839) (lf 8412490002516081475612) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 9127780360) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 6051252710184853962766) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1106053) (lf 2089207) (lf 129751902421006) (lf 1106053)) (node (lf 1318945) (lf 3539325) (lf 1318945) (lf 1318945)) (node (lf 12953526441) (lf 9297969746852769595420) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 16577052686) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 11611119757) (lf 141304358887647) (lf 120956614574106) (lf 11611119757)) (node (lf 8412490009117514285188) (lf 878300895061114926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 1116979577060458526) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564941984) (lf 16577822828) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 6641530511650192507012) (lf 3260687) (lf 120958090969136) (lf 6641530511650192507012)) (node (lf 26941055082509) (lf 136352529055856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865442498) (lf 8265096202707324796972) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 96766150443016) (lf 7584161833) (lf 7584161833))) (node (node (lf 51131384569883) (lf 3522881) (lf 51131384569883) (lf 51131384569883)) (node (lf 11879702701) (lf 9150548914451132366872) (lf 11879702701) (lf 11879702701)) (node (lf 134155184283796) (lf 8265105231896812109908) (lf 134155184283796) (lf 134155184283796)) (node (lf 1144045712696983758) (lf 7305703363693911605260) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 2483134469) (lf 8523833403) (lf 6051252713483388846100) (lf 2483134469)) (node (lf 10625756967207516209176) (lf 963877532842246168) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325083) (lf 8412670146501176623132) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 1112519959777230868) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11879440521) (lf 70927023808577) (lf 9445804907121590779930) (lf 11879440521)) (node (lf 15503515783) (lf 1144021519816441908) (lf 15503515783) (lf 15503515783)) (node (lf 17114341567) (lf 8412580081105698816040) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 1112519964609069148) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14429642887) (lf 3440927) (lf 130854501072956) (lf 14429642887)) (node (lf 15906218149) (lf 8412417942723020161048) (lf 15906218149) (lf 15906218149)) (node (lf 1794255) (lf 1144008871808729132) (lf 1794255) (lf 1794255)) (node (lf 8255299691) (lf 8560181037701221892104) (lf 8255299691) (lf 8255299691))) (node (node (lf 86322065875085) (lf 3211615) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466515) (lf 7084261378811794538524) (lf 1466515) (lf 1466515)) (node (lf 8120967255) (lf 9150593984532266614870) (lf 8120967255) (lf 8120967255)) (node (lf 13577380161132323242088) (lf 8191246158425383026700) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 9597689991) (lf 68726792364093) (lf 8560136008302017871892) (lf 9597689991)) (node (lf 8265006124671624773784) (lf 1116978477548462108) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723839311925) (lf 9150620974244193681436) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862863) (lf 11006271524) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 5570207763) (lf 141304359002361) (lf 122056528871456) (lf 5570207763)) (node (lf 92919941079177) (lf 1135014321366990912) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241712) (lf 9150593959243499175976) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108203214782563847118798886) (lf 5682263782215928414216) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 101715631349897) (lf 3457325) (lf 130856648556636) (lf 101715631349897)) (node (lf 61027123601455) (lf 8264898033328603856920) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695887) (lf 9297996781644673400884) (lf 1695887) (lf 1695887)) (node (lf 13429788193594314408036) (lf 6936642381429482881036) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 8117414157133615939724) (lf 3260781) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9002857885867424759956) (lf 8486258964412544385052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 1135033558256975974) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 9445804899425009385484) (lf 2056371) (lf 2056371)))) (node (node (node (lf 92919001325703) (lf 139104664527069) (lf 8781713109969049321492) (lf 92919001325703)) (node (lf 88253503491431971867082756) (lf 1008913530189774888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021045) (lf 783713204097630238) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838175) (lf 13289021510) (lf 8657838175) (lf 8657838175))) (node (node (lf 83417800140907063963435012) (lf 3227907) (lf 8117414159328276348964) (lf 83417800140907063963435012)) (node (lf 8560118009301034123400) (lf 1144031966183538774) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595545776) (lf 6862999537914772619308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274597) (lf 8707556831907562078216) (lf 7047274597) (lf 7047274597))) (node (node (lf 120409073901723) (lf 3424567) (lf 8560289170271767347292) (lf 120409073901723)) (node (lf 1450033) (lf 810731503327019032) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1008908578629353530) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574823) (lf 9445426597056309575692) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88521357615247) (lf 3391859) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023591) (lf 9297933718055750565916) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 999873890375589896) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 8191075022739054264334) (lf 16980582645) (lf 16980582645)))))) (node (node (node (node (node (lf 155653) (lf 16980549845) (lf 90169483231246) (lf 155653)) (node (lf 105014032031887) (lf 3408249) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825639465) (lf 7895990175650529263644) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 846775145632071692) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 756688309476966532) (lf 9445872513900345131196) (lf 8117288053041151606810) (lf 756688309476966532)) (node (lf 99517145063587) (lf 1135014319756378152) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138589) (lf 9298023791147809767454) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313249) (lf 14764925020) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 99516071190675) (lf 3227913) (lf 122056797306916) (lf 99516071190675)) (node (lf 12550774947) (lf 1135030264486920288) (lf 12550774947) (lf 12550774947)) (node (lf 581699) (lf 7822257251347178405932) (lf 581699) (lf 581699)) (node (lf 8121032807) (lf 87970057289736) (lf 8121032807) (lf 8121032807))) (node (node (lf 981886983952621714) (lf 3440955) (lf 9445804944504986124382) (lf 981886983952621714)) (node (lf 62126769446959) (lf 9150449835259330035736) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820755) (lf 1008911877164236864) (lf 6241820755) (lf 6241820755)) (node (lf 69826438291503) (lf 8560009903114404757516) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1335431) (lf 113643749955258445950943288) (lf 8191345238716696985614) (lf 1335431)) (node (lf 53328528793625) (lf 3473791) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622809) (lf 837755300114546716) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 999877190588547086) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9961593105863866925062) (lf 9445881521099734106302) (lf 140747824168986) (lf 9961593105863866925062)) (node (lf 3154452519) (lf 107214061568046) (lf 3154452519) (lf 3154452519)) (node (lf 4362592315) (lf 7822194198753371848744) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 17180917879) (lf 15369789603) (lf 15369789603))) (node (node (lf 7822230220957885309060) (lf 3195157) (lf 140749300564016) (lf 7822230220957885309060)) (node (lf 33538124849165) (lf 1144050657881211000) (lf 33538124849165) (lf 33538124849165)) (node (lf 860231) (lf 9150548925446248644652) (lf 860231) (lf 860231)) (node (lf 136904835899561) (lf 7305757404690416893960) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 51129505521677) (lf 3293515) (lf 51129505521677) (lf 51129505521677)) (node (lf 11879686313) (lf 1026904285441196056) (lf 11879686313) (lf 11879686313)) (node (lf 122609976533143) (lf 9298185950421209350228) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372022478413690945710) (lf 8117414146134136815628) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 10000375941) (lf 17114816747) (lf 8560009907512451268628) (lf 10000375941)) (node (lf 15100813471) (lf 878296495806578716) (lf 15100813471) (lf 15100813471)) (node (lf 35738222026797) (lf 963856089681149980) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 10335182874) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1155209) (lf 70926889590881) (lf 8707601881097975398432) (lf 1155209)) (node (lf 26940786647049) (lf 107214866874426) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325167) (lf 7896161319033439420456) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 5460866824533992112136) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1677910025) (lf 3293473) (lf 8707854098070271393852) (lf 1677910025)) (node (lf 97318390243469) (lf 6198817661073102192664) (lf 97318390243469) (lf 97318390243469)) (node (lf 128657491869890) (lf 8265096203806836424750) (lf 128657491869890) (lf 128657491869890)) (node (lf 16040943843) (lf 8560289124092278980616) (lf 16040943843) (lf 16040943843))) (node (node (lf 121508719730843) (lf 3375461) (lf 121508719730843) (lf 121508719730843)) (node (lf 93091568007182266614972436) (lf 711654510547943452) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 794709) (lf 9298185957018279116896) (lf 794709) (lf 794709)) (node (lf 111830139851395718072385586) (lf 8560280119092047478796) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 11208351879) (lf 141304224768221) (lf 127553281785876) (lf 11208351879)) (node (lf 1351843) (lf 878307491057238046) (lf 1351843) (lf 1351843)) (node (lf 68723570810925) (lf 9372062967922403770396) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 11811577904) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10403094675) (lf 141304358772929) (lf 8560181050895361425440) (lf 10403094675)) (node (lf 97318121808009) (lf 1035944475614822484) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744817) (lf 9150611973642008690728) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 8117233999950018412552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 828750302635278472) (lf 3260721) (lf 140752387571806) (lf 828750302635278472)) (node (lf 11879702695) (lf 6862963498122637312024) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 963869283820683316) (lf 14966972559) (lf 14966972559)) (node (lf 139104127639781) (lf 9445399575458545303564) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 52229017165851) (lf 3260783) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564857) (lf 6420241642551826022428) (lf 1564857) (lf 1564857)) (node (lf 6376087635) (lf 9372081032898448162936) (lf 6376087635) (lf 6376087635)) (node (lf 2007157) (lf 8117234003248553295886) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 286727) (lf 16443416757) (lf 8191147080333092323342) (lf 286727)) (node (lf 122608365592719) (lf 3187075) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362543129) (lf 783712104586002460) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 1112516660705427468) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 1155085) (lf 9445872510601273245884) (lf 96767358402586) (lf 1155085)) (node (lf 125905692598437) (lf 878307491996762156) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472861) (lf 9298113863140357341214) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212065) (lf 14899142750) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 86321931657349) (lf 3244301) (lf 140748495257636) (lf 86321931657349)) (node (lf 102266259734690) (lf 125357412712548) (lf 102266259734690) (lf 102266259734690)) (node (lf 1728707) (lf 9371783753541599313964) (lf 1728707) (lf 1728707)) (node (lf 7584161893) (lf 6936714436824497684488) (lf 7584161893) (lf 7584161893))) (node (node (lf 33537319477275) (lf 3277117) (lf 33537319477275) (lf 33537319477275)) (node (lf 62126769446953) (lf 8265096191712208519192) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330785941) (lf 1026926275673751616) (lf 121510330785941) (lf 121510330785941)) (node (lf 110621361578709332567638062) (lf 6493992581253686394892) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1597603) (lf 1153058410315284712) (lf 5903651739295679725588) (lf 1597603)) (node (lf 53330676293661) (lf 878287699444989976) (lf 53330676293661) (lf 53330676293661)) (node (lf 11585104751532957909018) (lf 7896071240443822080028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135030266232520860) (lf 1112485874916261908) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 11745353871) (lf 2105473) (lf 8707854079378573721626) (lf 11745353871)) (node (lf 11745435815) (lf 878307492533633076) (lf 11745435815) (lf 11745435815)) (node (lf 4228341791) (lf 9371720700947792756776) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 1112519963132674118) (lf 1876069) (lf 1876069))) (node (node (lf 10671562903) (lf 3162395) (lf 8781650074967428808752) (lf 10671562903)) (node (lf 11068532865974057410596) (lf 6346382606463792283672) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 745551) (lf 9298167914032467279916) (lf 745551) (lf 745551)) (node (lf 1117020816129425576) (lf 122054918258696) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 51131384569877) (lf 3178845) (lf 51131384569877) (lf 51131384569877)) (node (lf 434227) (lf 9298275989428408090648) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 1117009263874408532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084202601) (lf 108861046964236) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 1105927) (lf 9372081034554964132026) (lf 8117306064141126238228) (lf 1105927)) (node (lf 12953329821) (lf 954870333855924252) (lf 12953329821) (lf 12953329821)) (node (lf 33539064504349) (lf 1008892085954936860) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 999897533902471194) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1319049) (lf 70926889394241) (lf 103364830920736) (lf 1319049)) (node (lf 31339370061833) (lf 954870336271843392) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356162593) (lf 9150539916047970631720) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040484) (lf 9445363544462503018504) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 2214797321) (lf 3195173) (lf 127556637229126) (lf 2214797321)) (node (lf 103915460010125) (lf 7895918115857467949080) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 1008901981559586862) (lf 5302181903) (lf 5302181903)) (node (lf 2056427) (lf 8781713103371979554824) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 3359079) (lf 103914386137229) (lf 103914386137229)) (node (lf 134702591025317) (lf 6346436651858344083484) (lf 134702591025317) (lf 134702591025317)) (node (lf 696345) (lf 9298276029010826690656) (lf 696345) (lf 696345)) (node (lf 2007251) (lf 8707863078881247084556) (lf 2007251) (lf 2007251)))) (node (node (node (lf 7305658333200028598407) (lf 139105067049149) (lf 8560181044298291658772) (lf 7305658333200028598407)) (node (lf 1859747) (lf 1135014319085289502) (lf 1859747) (lf 1859747)) (node (lf 95509714830349899516968988) (lf 7084306415907579953182) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161129118) (lf 1112518862144634928) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 14161240211) (lf 141303956119745) (lf 8781641058972081029152) (lf 14161240211)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728441) (lf 1116985074618597416) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266394310) (lf 8781316786604770230280) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 85231410240267290920763402) (lf 3391797) (lf 130857722298476) (lf 85231410240267290920763402)) (node (lf 11745419407) (lf 9297933715856727310360) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 1135006070466281524) (lf 1728595) (lf 1728595)) (node (lf 130307833233580) (lf 84671790792716) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 52229017165839) (lf 3375473) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564851) (lf 7822194192156302082076) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 738665113665699848) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 6936669404126758780942) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 548883) (lf 974951) (lf 120955809267726) (lf 548883)) (node (lf 8191210140627843104910) (lf 3416479) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 9529876494) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 9887652997285959254020) (lf 115457138711704186634616894) (lf 8560136011600552755226) (lf 9887652997285959254020)) (node (lf 125906229436549) (lf 1116999921515298860) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905906333) (lf 9150593953745941037086) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101304993) (lf 15570231400) (lf 15101304993) (lf 15101304993))) (node (node (lf 117110136316053) (lf 3162383) (lf 103365904662576) (lf 117110136316053)) (node (lf 128655344124066) (lf 126456924340326) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821735768159698950) (lf 9298023798844391161900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258153) (lf 8707601867903835865096) (lf 7047258153) (lf 7047258153))) (node (node (lf 51129237069845) (lf 3375425) (lf 51129237069845) (lf 51129237069845)) (node (lf 11216124835161333678120) (lf 9371900836136794882072) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1098999269653364884) (lf 9298276011418640646208) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773485231) (lf 8707601870102859120652) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1409359877) (lf 1153058410315186360) (lf 8117261028144852451348) (lf 1409359877)) (node (lf 87046201075363972919820312) (lf 878304192119652376) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12685107355) (lf 9298023790048298139676) (lf 12685107355) (lf 12685107355)) (node (lf 53332690034775) (lf 9933086740) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11879440525) (lf 70927023841345) (lf 8781650062872800903194) (lf 11879440525)) (node (lf 15503515811) (lf 107214464221236) (lf 15503515811) (lf 15503515811)) (node (lf 12953575611) (lf 7822284270745919422504) (lf 12953575611) (lf 12953575611)) (node (lf 13134568226422340206628) (lf 1112516666074136668) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 14429642899) (lf 3293467) (lf 122058407919676) (lf 14429642899)) (node (lf 15906250925) (lf 7822122132363240767512) (lf 15906250925) (lf 15906250925)) (node (lf 876635) (lf 9298185928430976794668) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 140746616209416) (lf 7449976939) (lf 7449976939))) (node (node (lf 88521223397525) (lf 3293533) (lf 88521223397525) (lf 88521223397525)) (node (lf 1482931) (lf 6420178592157042720796) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 9372062998708729348180) (lf 8120885333) (lf 8120885333)) (node (lf 62129722695729) (lf 129751768203276) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1543626759) (lf 70926889492541) (lf 103364025614356) (lf 1543626759)) (node (lf 15100813465) (lf 85769423708188) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860061) (lf 1026906484464451612) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195679) (lf 10738393120) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1204243) (lf 70926084087873) (lf 8781496943784004911136) (lf 1204243)) (node (lf 89464347826474012186542088) (lf 1035935129564659776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 70922862567457) (lf 9150548923247225389096) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 6936615357632695353352) (lf 1892455) (lf 1892455))) (node (node (lf 88520954912905) (lf 3375401) (lf 122060555403356) (lf 88520954912905)) (node (lf 8707709976289488437388) (lf 9297870665461944008728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695943) (lf 9298276001523035996206) (lf 1695943) (lf 1695943)) (node (lf 62129722662957) (lf 5682263784414951669772) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 6936696433977169445004) (lf 3539303) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 134702322458773) (lf 7822176177757792567324) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967193) (lf 9150621013826612281444) (lf 8120967193) (lf 8120967193)) (node (lf 2023635) (lf 9445777877827245113356) (lf 2023635) (lf 2023635)))) (node (node (node (lf 9740061028098481635332) (lf 141304224653533) (lf 8781641052375011262484) (lf 9740061028098481635332)) (node (lf 55528357437477) (lf 878307491728326696) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472891) (lf 8264916051025648255006) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338141) (lf 16577429564) (lf 6510338141) (lf 6510338141))) (node (node (lf 46731190542357) (lf 1157564758855778496) (lf 8117360116132747804708) (lf 46731190542357)) (node (lf 6789194545579406164104) (lf 117660831318102) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197695665) (lf 9372062974519473537064) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 84671522357256) (lf 1908841) (lf 1908841))) (node (node (lf 87421711769747) (lf 3522869) (lf 8781650087062056714310) (lf 87421711769747)) (node (lf 16040452239) (lf 9297942723055982067736) (lf 16040452239) (lf 16040452239)) (node (lf 14430150867) (lf 9150539925943575281722) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 8559982881516640485388) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572614550765582) (lf 3482023) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564823) (lf 8486276978811053899804) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 16577003528) (lf 16846151899) (lf 16846151899)) (node (lf 7852564565) (lf 6493974567954688507918) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1204357) (lf 2023655) (lf 130851414065166) (lf 1204357)) (node (lf 18144022470681) (lf 3359103) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526425) (lf 7084387479601361141788) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 891790796242968590) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 94568470126724) (lf 141304358887615) (lf 122056126218266) (lf 94568470126724)) (node (lf 8412526037914533249156) (lf 878307492130979886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401632412) (lf 1134993975838375966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1859683) (lf 15973376110) (lf 1859683) (lf 1859683))) (node (node (lf 7822122132367603810436) (lf 3293455) (lf 122057602613296) (lf 7822122132367603810436)) (node (lf 59926672416805) (lf 138551552344176) (lf 59926672416805) (lf 59926672416805)) (node (lf 963883583311200390) (lf 8486457131592242069548) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 7305703361494888349704) (lf 8121032745) (lf 8121032745))) (node (node (lf 18143888187405) (lf 3547567) (lf 18143888187405) (lf 18143888187405)) (node (lf 106114751783081) (lf 1008889886931681304) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 963886876006727764) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 8560081960708442816524) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 2483200005) (lf 17114833147) (lf 6493974571253223391252) (lf 2483200005)) (node (lf 10805829785) (lf 107212585173016) (lf 10805829785) (lf 10805829785)) (node (lf 16845856923) (lf 954848890426392604) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 1153019920830693396) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1171593) (lf 70927023743073) (lf 6493992592248802672672) (lf 1171593)) (node (lf 8486285992611741450374) (lf 878307492936286266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325103) (lf 864783494948585512) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425509) (lf 1112516666208354398) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7895918115861830975622) (lf 3490079) (lf 140750105870396) (lf 7895918115861830975622)) (node (lf 12684992653) (lf 702645112269930520) (lf 12684992653) (lf 12684992653)) (node (lf 1925327) (lf 9298276000423524368428) (lf 1925327) (lf 1925327)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235))) (node (node (lf 103914386186389) (lf 3277151) (lf 103914386186389) (lf 103914386186389)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 6510272537) (lf 1117010363386036310) (lf 6510272537) (lf 6510272537)) (node (lf 111225898279995991999184944) (lf 8707754992490189996044) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 10134560903) (lf 114852675792889672658419772) (lf 8781496937186935144468) (lf 10134560903)) (node (lf 1335331) (lf 1116999920441557020) (lf 1335331) (lf 1335331)) (node (lf 35738221912093) (lf 1116978477548830748) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 12013830180) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 5570224147) (lf 141304359002337) (lf 127554087092256) (lf 5570224147)) (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788228421268288241696) (lf 9298167911833444024360) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214755541699262988326) (lf 6051198663690790535176) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 6789122479188201341064) (lf 3457327) (lf 140752253354076) (lf 6789122479188201341064)) (node (lf 61026184060943) (lf 8412471985918548705304) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 7822284277342989189172) (lf 14966972615) (lf 14966972615)) (node (lf 13429734148749317144620) (lf 81373255860236) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 8117414155484147122316) (lf 3309933) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9002839869819446395028) (lf 756690506821730332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376104027) (lf 9298276032309361573990) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 5682263785514463297550) (lf 1859795) (lf 1859795)))) (node (node (node (lf 10268778629) (lf 139104664527037) (lf 9445804903823055896596) (lf 10268778629)) (node (lf 88255274414894044227608610) (lf 1026927928699289640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916399599773) (lf 9297942726354516951070) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338081) (lf 13288529990) (lf 6510338081) (lf 6510338081))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 8707709969688055742500) (lf 83418980732527781374738436)) (node (lf 8560118009301034107016) (lf 1026943873429831776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933595545760) (lf 7084360466799689891884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273498665) (lf 8781343808202534502408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 837756402579759250) (lf 3473719) (lf 8781650099156684619868) (lf 837756402579759250)) (node (lf 26941189365801) (lf 7822257240352062128152) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 1135009369001164858) (lf 14430134419) (lf 14430134419)) (node (lf 62129856897071) (lf 6493974566855176880140) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 105014166282395) (lf 3424627) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023575) (lf 9371720694350722990108) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 999873892053663752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 8707583856803861233678) (lf 16712114405) (lf 16712114405)))))) (node (node (node (node (node (lf 286725) (lf 16980549813) (lf 8191093037137563779086) (lf 286725)) (node (lf 122606218076303) (lf 3424633) (lf 122606218076303) (lf 122606218076303)) (node (lf 3825639449) (lf 8264925057125391384604) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 12013633548) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 106507) (lf 9445872513900345000124) (lf 8560009910810986151962) (lf 106507)) (node (lf 99517413499043) (lf 1144021519011135528) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472885) (lf 9371810767442782191646) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838113) (lf 16577691740) (lf 8657838113) (lf 8657838113))) (node (node (lf 117108257235091) (lf 3293449) (lf 127554355527716) (lf 117108257235091)) (node (lf 15772000419) (lf 1144037459110920259) (lf 15772000419) (lf 15772000419)) (node (lf 680003) (lf 7896044227642150830124) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 8117288043145546956808) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1286173) (lf 3473723) (lf 9445804952201567518828) (lf 1286173)) (node (lf 35737416605737) (lf 9298023787849274884120) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995624981) (lf 9150593972437638709312) (lf 51132995624981) (lf 51132995624981)) (node (lf 110621361578709332567834702) (lf 8707583855704349605900) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 1597575) (lf 141303956283625) (lf 8707863079980758712334) (lf 1597575)) (node (lf 53330676293663) (lf 3506559) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 1112511163281424398) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 9961593105864873598986) (lf 9445881521099733975230) (lf 8707755000186771390490) (lf 9961593105864873598986)) (node (lf 6912548903) (lf 1116999921649516590) (lf 6912548903) (lf 6912548903)) (node (lf 4362592303) (lf 8264916056523206393896) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 17181892736) (lf 15772475619) (lf 15772475619))) (node (node (lf 1237015) (lf 3227925) (lf 8560280138883256778800) (lf 1237015)) (node (lf 59927477723173) (lf 1144052856904466556) (lf 59927477723173) (lf 59927477723173)) (node (lf 581641) (lf 9298122878036193493036) (lf 581641) (lf 581641)) (node (lf 136355080093924) (lf 8117414143935113560072) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 51131384602653) (lf 3342667) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953460909) (lf 1116976278525575192) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951430) (lf 1035944470044786772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129856946281) (lf 8560136003903971360780) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11074117765) (lf 17114816731) (lf 8707583860102396117012) (lf 11074117765)) (node (lf 123708011454623) (lf 878300893853155356) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026781) (lf 9371909845535072895004) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 12013748250) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1319053) (lf 70926889590849) (lf 8781388857392947822624) (lf 1319053)) (node (lf 57727649128485) (lf 1116999922454822970) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325151) (lf 8265096200508301541416) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 76974940848136) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 18143619751945) (lf 3326241) (lf 8781641074365243818044) (lf 18143619751945)) (node (lf 130304007577765) (lf 6346391613663047041048) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 954858786031042606) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 8781650052977196253192) (lf 16846282987) (lf 16846282987))) (node (node (lf 103914654638229) (lf 3391845) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916265447589) (lf 9150296715071022415900) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967253) (lf 1117015860944175200) (lf 8120967253) (lf 8120967253)) (node (lf 2023669) (lf 8707854071681992327180) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13355835527) (lf 141304224768189) (lf 129752305074196) (lf 13355835527)) (node (lf 15235063971) (lf 954870333990141982) (lf 15235063971) (lf 15235063971)) (node (lf 95507501207548606221221916) (lf 9372080982320913285148) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 12013928496) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 14161191059) (lf 141304224751841) (lf 8191345248612301635616) (lf 14161191059)) (node (lf 128104984289445) (lf 116561319690324) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197744801) (lf 1035920280788975656) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 8191020976244990836744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 828750302635262088) (lf 3309873) (lf 129757942218856) (lf 828750302635262088)) (node (lf 12819243183) (lf 7822194189957278826520) (lf 12819243183) (lf 12819243183)) (node (lf 16040714383) (lf 1008905280094470196) (lf 16040714383) (lf 16040714383)) (node (lf 139104127639725) (lf 5903651734897633214476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18144022421519) (lf 3285391) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515687) (lf 6641602571436743295004) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 806221308240166920) (lf 8255168603) (lf 8255168603)) (node (lf 8389599349) (lf 8191020979543525720078) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 548871) (lf 9298276040562678857908) (lf 8707655914397899292686) (lf 548871)) (node (lf 7010483411371519295630) (lf 3219847) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120705081) (lf 9150368772665060474908) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 1062947927746248716) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 1206980094170578948) (lf 2089087) (lf 8781442897289941483546) (lf 1206980094170578948)) (node (lf 125906229469349) (lf 1008913530458210348) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996946589) (lf 8265105202209998159902) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821471) (lf 16577708126) (lf 17248821471) (lf 17248821471))) (node (node (lf 99516339658901) (lf 3260685) (lf 8707854084876131860516) (lf 99516339658901)) (node (lf 128654538801314) (lf 1117018065000661092) (lf 128654538801314) (lf 128654538801314)) (node (lf 1859779) (lf 8265006130714777223212) (lf 1859779) (lf 1859779)) (node (lf 62129454227497) (lf 90169080578056) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 51129505521691) (lf 3309885) (lf 51129505521691) (lf 51129505521691)) (node (lf 11215908654132681343016) (lf 954846691403137048) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206549) (lf 1116998268758130752) (lf 134705007206549) (lf 134705007206549)) (node (lf 110621361578709332299202606) (lf 6936714439023520940044) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 873787397950718084) (lf 9445854497302812360888) (lf 6493947549655459119124) (lf 873787397950718084)) (node (lf 53330676293657) (lf 878294296514854936) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819341499) (lf 8265006121918684200988) (lf 12819341499) (lf 12819341499)) (node (lf 1135028616763703452) (lf 846775146168942612) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 13892837519) (lf 70927023841401) (lf 8781641055673546145818) (lf 13892837519)) (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 8523341883) (lf 7822203205952626606120) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 1153057307581481030) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10268893319) (lf 3195163) (lf 8707908134668730171440) (lf 10268893319)) (node (lf 11068532865974057410572) (lf 6420169582758764707864) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 876623) (lf 9371954890327439704108) (lf 876623) (lf 876623)) (node (lf 136355080093864) (lf 127552476479496) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 51131384569869) (lf 3195229) (lf 51131384569869) (lf 51131384569869)) (node (lf 483379) (lf 9372062965723380514840) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 1135023662652325972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856913457) (lf 120955675049996) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1006706695) (lf 2072701) (lf 96766955749396) (lf 1006706695)) (node (lf 15100813469) (lf 963877533110681628) (lf 15100813469) (lf 15100813469)) (node (lf 68723570860085) (lf 9150593952646429409308) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424395685918) (lf 1112485875721568288) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1450121) (lf 70926621089889) (lf 8117414157129253093408) (lf 1450121)) (node (lf 57727649128457) (lf 963877535526600768) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738222010401) (lf 9298113868637915480104) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099005867797004452) (lf 5682236760618164142088) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 88520954929301) (lf 3227941) (lf 129755660517446) (lf 88520954929301)) (node (lf 130304812884133) (lf 8264852997332330070040) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 9298194936729743179822) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 6936615359831718608908) (lf 1941613) (lf 1941613))) (node (node (lf 121506572181645) (lf 3408231) (lf 121506572181645) (lf 121506572181645)) (node (lf 103915996881045) (lf 6420223628153316507676) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120868889) (lf 9372063005305799114848) (lf 8120868889) (lf 8120868889)) (node (lf 2007219) (lf 8781650055176219508748) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1122313) (lf 141304224719085) (lf 9445624759837960749076) (lf 1122313)) (node (lf 1351717) (lf 1144021518340046878) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 756691606333358110) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 12616958003) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7748434236364146507923) (lf 1157564759124410592) (lf 8781713116566119088160) (lf 7748434236364146507923)) (node (lf 128105521225897) (lf 1008923977362178134) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557105825) (lf 1134999473396514856) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 9445399573259522048008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 85232590831888008332066826) (lf 3424565) (lf 140753327095916) (lf 85232590831888008332066826)) (node (lf 16040452263) (lf 7822203197156533583896) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 864793390553235514) (lf 5839167571) (lf 5839167571)) (node (lf 138554371817644) (lf 7305604284502109274124) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 52231030448159) (lf 3408241) (lf 52231030448159) (lf 52231030448159)) (node (lf 1466535) (lf 7895981168451274506268) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 9127223304) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 84671925010446) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 548899) (lf 974935) (lf 122055320911886) (lf 548899)) (node (lf 8191210140627843072142) (lf 3441021) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416622745) (lf 7084360458003596869660) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 12013649934) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 10537246853) (lf 115457101795695841518534718) (lf 8707709964190497603610) (lf 10537246853)) (node (lf 6641602578041397330052) (lf 1135014320024813612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 1035914783230836766) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474209) (lf 16577790056) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 117108525670533) (lf 3211535) (lf 8707709976285125509168) (lf 117108525670533)) (node (lf 1417261) (lf 1117019164512288870) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 9371810775139363586092) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 8781388844198808289288) (lf 8121098345) (lf 8121098345))) (node (node (lf 33537051025421) (lf 3408193) (lf 33537051025421) (lf 33537051025421)) (node (lf 11216124835161333661736) (lf 8265105198911463276568) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134154714497172) (lf 9372062987713613070400) (lf 134154714497172) (lf 134154714497172)) (node (lf 140203773452463) (lf 6936768482219049484300) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 2483101701) (lf 8523849851) (lf 8191048004439824875540) (lf 2483101701)) (node (lf 10625756967207516225564) (lf 878307490654584856) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845873339) (lf 9371810766343270563868) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701915) (lf 16577101844) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1171597) (lf 70927023808625) (lf 8707908122574102265882) (lf 1171597)) (node (lf 11745419399) (lf 1116999922052169780) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 7896071247040891846696) (lf 12953575599) (lf 12953575599)) (node (lf 13134604255219359170596) (lf 1112518865097424988) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 10671546503) (lf 3326235) (lf 127555966140476) (lf 10671546503)) (node (lf 12684992677) (lf 7895909108658213191704) (lf 12684992677) (lf 12684992677)) (node (lf 12175328519692063621130) (lf 9150620983040286703660) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7315742819) (lf 8117459179931387346952) (lf 7315742819) (lf 7315742819))) (node (node (lf 103914654638235) (lf 3342685) (lf 103914654638235) (lf 103914654638235)) (node (lf 1532083) (lf 6641539521041959993372) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 9372081013107238862932) (lf 5839167513) (lf 5839167513)) (node (lf 70926084186161) (lf 130851279847436) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 2617368583) (lf 70926889361469) (lf 7305757411287486660628) (lf 2617368583)) (node (lf 123708011454617) (lf 107212853608476) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977645) (lf 9150611967044938924060) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 16577200160) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1543675923) (lf 116061638510497148659695712) (lf 108862389141536) (lf 1543675923)) (node (lf 89464347826477860678582280) (lf 107215269527616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35737953509409) (lf 8412724196293774934056) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029942616135) (lf 78074452492296) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 101715631349909) (lf 3424553) (lf 127558113624156) (lf 101715631349909)) (node (lf 1433647) (lf 7084306412609045069848) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 7084387492795500675124) (lf 1827023) (lf 1827023)) (node (lf 68727060930605) (lf 5903624713299868942348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 8117288054694580748428) (lf 3178861) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6936804533563976614036) (lf 8264898035527627112476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 991257) (lf 1117018059967430756) (lf 991257) (lf 991257)) (node (lf 2056419) (lf 8781713105571002810380) (lf 2056419) (lf 2056419)))) (node (node (node (lf 10268778631) (lf 141304224653501) (lf 9445723839029763080212) (lf 10268778631)) (node (lf 55528894308389) (lf 954870334661230632) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665325) (lf 9150359766565317345310) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 990895284127760444) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 46732801155093) (lf 1157563659344150720) (lf 8707655926492527198244) (lf 46732801155093)) (node (lf 8560118009301034123428) (lf 1117010368419266646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197695649) (lf 9372080988917983051816) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243941) (lf 8117261021547782684680) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 102815008792731) (lf 3359031) (lf 9445732873716808532038) (lf 102815008792731)) (node (lf 131404458745999) (lf 9371729699350954491928) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 9298113878533520130106) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574827) (lf 8707556834106585333772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86441664369572064459407374) (lf 3539313) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2023615) (lf 774704905331245084) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 891787497708085256) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 6936696425724523053070) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1335429) (lf 2023639) (lf 140747018862606) (lf 1335429)) (node (lf 35736342749213) (lf 3383707) (lf 35736342749213) (lf 35736342749213)) (node (lf 16711688377) (lf 7822257242551085383708) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 990890333842407438) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 1171471) (lf 141304358756543) (lf 127553684439066) (lf 1171471)) (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298010295745849426076) (lf 1144001175227334686) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 16577839214) (lf 6913040483) (lf 6913040483))) (node (node (lf 7822230220957885309074) (lf 3326223) (lf 127555160834096) (lf 7822230220957885309074)) (node (lf 33538393350157) (lf 139646433361987) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035941177349128326) (lf 9150539918246993887276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 8117360100739585015816) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 33537319477269) (lf 3162439) (lf 33537319477269) (lf 33537319477269)) (node (lf 11879702697) (lf 9150593950447406153752) (lf 11879702697) (lf 11879702697)) (node (lf 6376054855) (lf 9150548947436481200212) (lf 6376054855) (lf 6376054855)) (node (lf 1076488969238724782) (lf 8707655913298387664908) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 9463472261) (lf 16980599019) (lf 6936696429023057936404) (lf 9463472261)) (node (lf 106113677910169) (lf 1116999920173121560) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227824150620029082) (lf 9150539909450900865052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 806232304564568090) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1319055) (lf 70927023743041) (lf 90170691190816) (lf 1319055)) (node (lf 1384489) (lf 954870335869190202) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 9150449844055423057960) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 1112518865902731368) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1253401) (lf 3178785) (lf 8560181066288524214332) (lf 1253401)) (node (lf 15906349229) (lf 9150287705672744402968) (lf 15906349229) (lf 15906349229)) (node (lf 1794243) (lf 9372062976718496792620) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 8560280116893024223240) (lf 15906726115) (lf 15906726115))) (node (node (lf 121506572230805) (lf 3318163) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661720085) (lf 7895918118056491204636) (lf 33538661720085) (lf 33538661720085)) (node (lf 991319) (lf 1144031961552912470) (lf 991319) (lf 991319)) (node (lf 13577380161132323242032) (lf 8781541968785162420236) (lf 13577380161132323242032) (lf 13577380161132323242032)))) (node (node (node (lf 11208302727) (lf 114852675792889672658288700) (lf 108861583835156) (lf 11208302727)) (node (lf 2617548835) (lf 1135014318951071772) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311917) (lf 1134992876326748188) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 11006828580) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5570256915) (lf 141304359002305) (lf 129753110380576) (lf 5570256915)) (node (lf 128104984289447) (lf 963886881576763476) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421873) (lf 9371954888128416448552) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 6493920521460625080328) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 720660063086346376) (lf 3178801) (lf 127558247841886) (lf 720660063086346376)) (node (lf 61026049777679) (lf 9297915701458217795608) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714439) (lf 8265006135112823734324) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314407980) (lf 8117234002149041668108) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 8117414157133615890572) (lf 3342701) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9002857884217955877012) (lf 9150341751067296202780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241869907) (lf 1135043453861691504) (lf 6241869907) (lf 6241869907)) (node (lf 1859763) (lf 5903624714399380570126) (lf 1859763) (lf 1859763)))) (node (node (node (lf 11342520453) (lf 139104664395965) (lf 6051252716781923729434) (lf 11342520453)) (node (lf 88255274378863047984037892) (lf 1035935127954047016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 7084387480700872769566) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329633) (lf 16577511494) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 83418980840616371656237074) (lf 3547567) (lf 8781496945983028166692) (lf 83418980840616371656237074)) (node (lf 11745468579) (lf 123152819290179) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595480224) (lf 8264952087519248678956) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642343) (lf 9445426594857286320136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 981871590655615122) (lf 3522871) (lf 8781695135152958406748) (lf 981871590655615122)) (node (lf 62125695688749) (lf 7822284261949826400280) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 9298276008120105762874) (lf 14698569875) (lf 14698569875)) (node (lf 69826572574767) (lf 6936696424625011425292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122606352326811) (lf 3539315) (lf 122606352326811) (lf 122606352326811)) (node (lf 9076653869361316282518) (lf 6862972507520915324956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 1044909887320383496) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 9445453619753585475598) (lf 16712114389) (lf 16712114389)))))) (node (node (node (node (node (lf 548869) (lf 16443547861) (lf 8707601871202370748430) (lf 548869)) (node (lf 122608365592731) (lf 3449251) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639541) (lf 8412499009715336232988) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 16577036300) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 122891) (lf 9445872513899808129212) (lf 8707583863400931000346) (lf 122891)) (node (lf 125906229436579) (lf 878297596391964716) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557073053) (lf 954849989938020382) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321437) (lf 14898937907) (lf 15101321437) (lf 15101321437))) (node (node (lf 117108525670547) (lf 3178765) (lf 129753378816036) (lf 117108525670547)) (node (lf 15772115117) (lf 1144037463741677664) (lf 15772115117) (lf 15772115117)) (node (lf 811075) (lf 9150422824656682041388) (lf 811075) (lf 811075)) (node (lf 7047274537) (lf 8191075019440519381000) (lf 7047274537) (lf 7047274537))) (node (node (lf 18143888236565) (lf 3506491) (lf 18143888236565) (lf 18143888236565)) (node (lf 62125695672361) (lf 9371810764144247308312) (lf 62125695672361) (lf 62125695672361)) (node (lf 7852499029) (lf 9298167925027583557696) (lf 7852499029) (lf 7852499029)) (node (lf 110621361578709332567834670) (lf 8781370831999322030092) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 1335443) (lf 136905641238713) (lf 8707908115977032499214) (lf 1335443)) (node (lf 35736342732825) (lf 3539327) (lf 35736342732825) (lf 35736342732825)) (node (lf 11585104751533025091634) (lf 9297996768450533867548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135030266232520916) (lf 1112518859862933518) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 10671480967) (lf 9445881518900173848766) (lf 9445624763136495632410) (lf 10671480967)) (node (lf 6912598055) (lf 1144021519413788718) (lf 6912598055) (lf 6912598055)) (node (lf 8523358271) (lf 9150359772062875484200) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 1112510067527876678) (lf 15504007331) (lf 15504007331))) (node (node (lf 5838725143) (lf 3277077) (lf 8707854091473201627184) (lf 5838725143)) (node (lf 59926403915789) (lf 5829873772398985314328) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047012361) (lf 8412724198492798189612) (lf 7047012361) (lf 7047012361)) (node (lf 1117020816129425576) (lf 108860778528776) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 33537050976269) (lf 3342675) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953460905) (lf 1134990677303492632) (lf 12953460905) (lf 12953460905)) (node (lf 1108007568553951382) (lf 9150621005030519259220) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084202605) (lf 8707709956493916209164) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 11074183301) (lf 17114816699) (lf 8781370836397368541204) (lf 11074183301)) (node (lf 106113677893785) (lf 878304192388087836) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311931) (lf 8412724189696705167388) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 10335739930) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1450125) (lf 70926889525345) (lf 96767761055776) (lf 1450125)) (node (lf 31338833158153) (lf 1135014320964337722) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371810785588751483038) (lf 8486457129393218813992) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008067021611234) (lf 8190984947447971807240) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 2214797333) (lf 3391779) (lf 120959567364166) (lf 2214797333)) (node (lf 103915728511117) (lf 7084261376612771282968) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 9150539919346505515054) (lf 6375989319) (lf 6375989319)) (node (lf 1958123) (lf 8707908112678497615880) (lf 1958123) (lf 1958123))) (node (node (lf 121506840682645) (lf 3457381) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916265447573) (lf 9297870667660967264284) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510256153) (lf 1135030259722092640) (lf 6510256153) (lf 6510256153)) (node (lf 2056437) (lf 8781641047976964751372) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13355901063) (lf 139105067180253) (lf 130851816718356) (lf 13355901063)) (node (lf 1368227) (lf 107212987826206) (lf 1368227) (lf 1368227)) (node (lf 95509714830349899919622172) (lf 6346436652957855711262) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 11812134960) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10403111059) (lf 141304224751809) (lf 8560280130087163756576) (lf 10403111059)) (node (lf 101716168319113) (lf 1117009268907638868) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171377) (lf 9150620980841263448104) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 8559955857719852957704) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269787) (lf 3326257) (lf 130857453863016) (lf 1269787)) (node (lf 16040468655) (lf 8412490000317058220056) (lf 16040468655) (lf 16040468655)) (node (lf 1843407) (lf 9298167918430513791028) (lf 1843407) (lf 1843407)) (node (lf 139104127590573) (lf 6051225687487578062860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52229017165847) (lf 3309935) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515671) (lf 6862963500321660567580) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 1112466082901360648) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 6051225688587089690638) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 155659) (lf 991351) (lf 103363622961166) (lf 155659)) (node (lf 8191075032088930599054) (lf 3375485) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8120639529) (lf 9297942725255005323292) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 806229005224329230) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 1206988890263601156) (lf 70927023726687) (lf 103364428267546) (lf 1206988890263601156)) (node (lf 125905424130181) (lf 1026927928967725100) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100905971885) (lf 963857189192777758) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321377) (lf 15570108467) (lf 15101321377) (lf 15101321377))) (node (node (lf 99516071190661) (lf 3293453) (lf 8781641061171104284708) (lf 99516071190661)) (node (lf 128655344124076) (lf 1135032463510175844) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630279) (lf 864785693971841068) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 8117306057544056471560) (lf 8121032805) (lf 8121032805))) (node (node (lf 15944730714125) (lf 3326269) (lf 15944730714125) (lf 15944730714125)) (node (lf 11216124826914795126824) (lf 9150539907251877609496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134155184283858) (lf 1135012667536048192) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773485287) (lf 90169349013516) (lf 140203773485287) (lf 140203773485287)))) (node (node (node (lf 1089541) (lf 1153058410315284664) (lf 6936669407425293664276) (lf 1089541)) (node (lf 10625612834976808796184) (lf 878297595049787416) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105016045559963) (lf 864776897878818844) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232471708) (lf 9932529684) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 927837191354310790) (lf 70927023841393) (lf 9445723842328297963546) (lf 927837191354310790)) (node (lf 15503532199) (lf 1008913530995081268) (lf 15503532199) (lf 15503532199)) (node (lf 8523341871) (lf 9297942731852075089960) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 999920075568562268) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14429659287) (lf 3244315) (lf 108864268189756) (lf 14429659287)) (node (lf 11879686309) (lf 6641530511643681980440) (lf 11879686309) (lf 11879686309)) (node (lf 647179) (lf 8486529189186280128556) (lf 647179) (lf 647179)) (node (lf 136355080077480) (lf 129751499767816) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 85837127663781805736280084) (lf 3244381) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 417827) (lf 9372080980121890029592) (lf 417827) (lf 417827)) (node (lf 6510272597) (lf 1144030862041284692) (lf 6510272597) (lf 6510272597)) (node (lf 70926084202545) (lf 122055186694156) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1543577607) (lf 68727732019293) (lf 7305703368091958116372) (lf 1543577607)) (node (lf 123708011454621) (lf 1008913529384468508) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064438813) (lf 9298167905236374257692) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025195735) (lf 10737836064) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1450145) (lf 70926621089857) (lf 8560136014899087638560) (lf 1450145)) (node (lf 89464347826477860678582308) (lf 1008913531800387648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738221944865) (lf 9371900844932887904296) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099008066820260004) (lf 5903597689503081414664) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 84122774184073) (lf 3260709) (lf 130855172161606) (lf 84122774184073)) (node (lf 130303739076749) (lf 711652311524687896) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 1116988373153480750) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 78074720927756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 121508719730837) (lf 3424615) (lf 121508719730837) (lf 121508719730837)) (node (lf 134702859460773) (lf 6862945485923151052828) (lf 134702859460773) (lf 134702859460773)) (node (lf 991329) (lf 9372081019704308629600) (lf 991329) (lf 991329)) (node (lf 2056439) (lf 9445732841830971326476) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2751537159) (lf 141304224719069) (lf 8560280123490093989908) (lf 2751537159)) (node (lf 29140078370853) (lf 878300894658461736) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 7084324430306089467934) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 12617932860) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1220629) (lf 1157564759124410560) (lf 6936768495413189017636) (lf 1220629)) (node (lf 128104984289417) (lf 1026938375871692886) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197728433) (lf 1144006672785473576) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076843046387410583718) (lf 6051225685288554807304) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 85232590957989897477251082) (lf 3473717) (lf 140753461313646) (lf 85232590957989897477251082)) (node (lf 12819226767) (lf 8264925054926368129048) (lf 12819226767) (lf 12819226767)) (node (lf 5704933395) (lf 9298023806540972556346) (lf 5704933395) (lf 5704933395)) (node (lf 1135037413930598572) (lf 8117261023746805940236) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 52228882915351) (lf 3441009) (lf 52228882915351) (lf 52228882915351)) (node (lf 1466519) (lf 8264916049926136627228) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 12013600776) (lf 14832853147) (lf 14832853147)) (node (lf 8389566549) (lf 8191048001141289992206) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2040055) (lf 127552879132686) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 3473789) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622837) (lf 8264952078723155656732) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977949) (lf 9530433550) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 11610988677) (lf 141304358985967) (lf 108861986488346) (lf 11610988677)) (node (lf 8412526040113757855906) (lf 1144021519279570988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697964) (lf 9298194927933650157598) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821409) (lf 15839158380) (lf 17248821409) (lf 17248821409))) (node (node (lf 117110136348821) (lf 3244303) (lf 108863462883376) (lf 117110136348821)) (node (lf 33538393350181) (lf 1135033563021803622) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044231) (lf 7896161321232462676012) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642281) (lf 9445471630853560107016) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 51129237069837) (lf 3440961) (lf 51129237069837) (lf 51129237069837)) (node (lf 97318524526761) (lf 963853890657894424) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653364884) (lf 9372081002112122585152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773255855) (lf 96766418878476) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1409392645) (lf 8389615675) (lf 8781343814799604269076) (lf 1409392645)) (node (lf 10625756967207516225560) (lf 954870333587488792) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 138001394393243) (lf 8265096193911231774748) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690034719) (lf 1071955127537877012) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 10805698697) (lf 70927023808609) (lf 8781713113267584204826) (lf 10805698697)) (node (lf 15503581351) (lf 1135014320561684532) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777316) (lf 1071977669606621276) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 14429708439) (lf 3490077) (lf 129754989428796) (lf 14429708439)) (node (lf 11611185293) (lf 8264843990133075312664) (lf 11611185293) (lf 11611185293)) (node (lf 1695939) (lf 1116987273641852972) (lf 1695939) (lf 1695939)) (node (lf 8255283307) (lf 8191246156226359771144) (lf 8255283307) (lf 8255283307))) (node (node (lf 121506840682651) (lf 3162463) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466531) (lf 6862900449926877265948) (lf 1466531) (lf 1466531)) (node (lf 794711) (lf 1008923971792142422) (lf 794711) (lf 794711)) (node (lf 70926084153393) (lf 140746884644876) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 4764852231) (lf 68727329366109) (lf 8117414150532183326740) (lf 4764852231)) (node (lf 15101075617) (lf 1116978477548142603) (lf 15101075617) (lf 15101075617)) (node (lf 35738221977629) (lf 9298185919634883772444) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 990890335050367008) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1812111379) (lf 116061638510497148122693696) (lf 120957017227296) (lf 1812111379)) (node (lf 97318121824421) (lf 1116999922857476160) (lf 97318121824421) (lf 97318121824421)) (node (lf 70922862469153) (lf 1008898683024703528) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029808136231) (lf 8190993954647226564616) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 101715094446217) (lf 3457321) (lf 129757136912476) (lf 101715094446217)) (node (lf 61026184060967) (lf 7822176175558769311768) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958095) (lf 837768494254080052) (lf 1958095) (lf 1958095)) (node (lf 68726792429613) (lf 6493920523659648335884) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9002857885867424759972) (lf 8412471988117571960860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449786155032) (lf 1117019159479058534) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056403) (lf 9445795892225754628108) (lf 2056403) (lf 2056403)))) (node (node (node (lf 11342520455) (lf 141304224522429) (lf 8781650059574266019860) (lf 11342520455)) (node (lf 55528894341157) (lf 963877533915988008) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665309) (lf 7084333437505344225310) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051105) (lf 13288128563) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 46732801187861) (lf 3162371) (lf 103365099356196) (lf 46732801187861)) (node (lf 8560081976655523119240) (lf 1135024766928781398) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7121298999747529801888) (lf 9150368781461153497132) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500755045) (lf 8191047997842755108872) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 120409073885339) (lf 3408183) (lf 8707908146763358076998) (lf 120409073885339)) (node (lf 8781505959783715618958) (lf 7084360455804573614104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 963872582355566650) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 8781343810401557757964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88521357615255) (lf 3359091) (lf 88521357615255) (lf 88521357615255)) (node (lf 1368215) (lf 9150359765465805717532) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 891787500996575240) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 87970459942926) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 8191246159524894654478) (lf 1597573)) (node (lf 53328528793629) (lf 3408255) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416524441) (lf 8264979100320919928860) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 999877188910473230) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 9961448981879698046982) (lf 140204578824383) (lf 129752707727386) (lf 9961448981879698046982)) (node (lf 8412526040113757855876) (lf 963877534318641198) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808193998979228) (lf 9372080983420424912926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 17180917811) (lf 15504023779) (lf 15504023779))) (node (node (lf 7822230218758660702340) (lf 3522835) (lf 129754184122416) (lf 7822230218758660702340)) (node (lf 59927477755949) (lf 139651063988336) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575395639430) (lf 9298113870836938735660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659625) (lf 8707655911099364409352) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 51129505521685) (lf 3162443) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953460911) (lf 9298167903037351002136) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631495) (lf 8412724220483030745172) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144045712696787118) (lf 103363488743436) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 10000343173) (lf 16980599003) (lf 87970862596116) (lf 10000343173)) (node (lf 123705863954585) (lf 1135014318682636312) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1112485875318915098) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1450127) (lf 70927023611969) (lf 7305649331493499338784) (lf 1450127)) (node (lf 22542605918217) (lf 1008913531397734458) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325179) (lf 9298023796645367906344) (lf 17114325179) (lf 17114325179)) (node (lf 134706081112293) (lf 1071986465699643500) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 13745439023113) (lf 3211553) (lf 8191345264005464424508) (lf 13745439023113)) (node (lf 15906218125) (lf 9297861658262689251352) (lf 15906218125) (lf 15906218125)) (node (lf 1925315) (lf 9372080991117006307372) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 8781641045777941495816) (lf 16846266603) (lf 16846266603))) (node (node (lf 103914386186381) (lf 3342687) (lf 103914386186381) (lf 103914386186381)) (node (lf 93091568025198314593337380) (lf 8264852999531353325596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 712729) (lf 9372081014206750490710) (lf 712729) (lf 712729)) (node (lf 13577380161132323209264) (lf 9445624755439914237964) (lf 13577380161132323209264) (lf 13577380161132323209264)))) (node (node (node (lf 13355786375) (lf 114852565098911132447113276) (lf 120956211920916) (lf 13355786375)) (node (lf 10699552943005363372067) (lf 1144021518205829148) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 68723839311901) (lf 1144000075715706908) (lf 68723839311901) (lf 68723839311901)) (node (lf 122610245099679) (lf 16577232932) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 82814444134824463330082835) (lf 141304358969569) (lf 130852622024736) (lf 82814444134824463330082835)) (node (lf 128104447402121) (lf 1008922877850550356) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421857) (lf 8486529186987256873000) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 6936642379230459625480) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 828750302635278484) (lf 3211569) (lf 129757271130206) (lf 828750302635278484)) (node (lf 61027123585039) (lf 9371702677753190219800) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893165199) (lf 864790092018352180) (lf 13893165199) (lf 13893165199)) (node (lf 13429788191944845590572) (lf 8559955859918876213260) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1302559) (lf 3162479) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123072213014) (lf 9297915703657241051164) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 1144050653250650224) (lf 8255152219) (lf 8255152219)) (node (lf 1728691) (lf 6936642382528994508814) (lf 1728691) (lf 1728691)))) (node (node (node (lf 92919001325701) (lf 139104127525053) (lf 6936696432321592819738) (lf 92919001325701)) (node (lf 88255274414894044026257412) (lf 107213658914856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100906021021) (lf 8265006123018195828766) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838173) (lf 14764703795) (lf 8657838173) (lf 8657838173))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 108862657576996) (lf 83418980840616371656237060)) (node (lf 12550791341) (lf 123158389456992) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933327044768) (lf 9297969755648862617644) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584161895) (lf 6051252706886319079432) (lf 7584161895) (lf 7584161895))) (node (node (lf 981886983952629915) (lf 3359035) (lf 8781713149551467921500) (lf 981886983952629915)) (node (lf 35737416622121) (lf 8265006119719660945432) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 954868681635692608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856700463) (lf 87970325725196) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421577519247) (lf 3252619) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1044933528968298504) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114357) (lf 6493992582353198022670) (lf 16712114357) (lf 16712114357)))))))
set_option maxRecDepth 524288 in
private def p40463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea951c2052545248e5068922a5ff466420d92fd87e613da97dc4c511494be6486894104714bde0a380faa5eb199440e81370b5124964ff8924a5e7098c14d52f18a1a1d242a152ef8e964bb63a487e0a5d7051429792e9845e24ae4958a0b12794b9e1b992b8a46b17a491a49459322251292bc81d24ad4b963a287430fc14b8e2678234a5c30c4c01180aea5bf13941fe882911e94b761c8823525b70d540ef80aea5b300a42a152d78bea05fa96ac26b06254b4e44c879ea5a31fe444452c1808a4b02967c50d0fc14b36131830aa59719ec0a58238a4df098c14a525d8b1a49ba33ac6750c1914be297852b24b94b262648390a58f006c0c052b3808a098c95952c58bea060a4c5c9e513154b0e18f831d1f7524464c88910a5830cdc04d52bf912e1e7a4a0c9e512814af63a3928b86264a2c18752bb941a26b295cc7470f3d4ade3a383130056150a95ac7470a854ace19b8294a56317a444c86890cd54abe1b992ad8e8e334a955c80311054aa60d2860ca54f038c44552a58e8e0c4a951c0e3254317d40be529f8132344a94ec031011d4a6e40e88190cdd4a6640e88190cc94a5e10584c3015d4a56131802ca5271b843ce529185ce020a947c43302fd4a360c4927701ae496a498c9e512614a2e131835290e3098c189486590ca21c43f0528980be1472943c2c523bd4a1619a826305314a0e93f808e89eb216419481ad0eba469404844e589ca13d41fe528187720edc016527fa34a1d7293ec2c304f113ae27583fca3bb00c416691dca4f71b8428e4965937a259293cc2f102ae020a93bc085006e066c0465187854a461a93ac037012646943ad49db937a276a336c41f02c519a633685390cd149ce29d85410ccd49c609985a6a427206425f9212914b2064452526f9082220a489c835102222bc3be88909203244c5058900a46b1a2c31549a5934a14d2481c9ff120520ce40b8832943748d450d49d7941a275a8dfc817237d485e90b83c0a4db108c8df4429875a05a4214526b875a10a2934c3e707c60832933c993143b287450d5265a42e1362931c5e703e205b2930c3f309fd497e12584fca4bb035c0b6525b82da49668d48906a4af15cc2d4525587ee08324b6ca0712d9494e07a83c092ff28744bf5251832e40c2927c2af0ddd493681f8f5b031240c24b5c189206d23ee47d896b0781492e35c87e0a49303d48315247902e1c8c4165211902e4842922c4b709fd490e3eb8884a483130c3ce523f859e46d61ef91b512a548f60d6905892e706ac7b748fd91fa25ca1e0c3ab078148ee40c883b114148e60c99080a46f0ecc2428411100a0f6291aca1d140148b691682d492af27cc4ab523381ee180c0b49032940b281c5025231900222121eec3b307b948be41d8882a45b255c4f98a0884274854501420f841e0fcc109522b83263d92914c231244f2424912ca0d127d488e3ea8880a05f40bc0cb9056a4432014442499991fa266290fd0a91f860624873521d8d3e1b1a4e8c9f313a1486e40b87fb24320f9441649f7902e1ffc20b882c91ff23fc4fb87c2a4331a7c3775217932a4856509896aa427211c452497591fe25d41ef4955940e25524e5ca1d139548463fc882c93e327cc4f8502b834640aa907c83b0fc1483640483daa417065c0c49040a4130ed440c88470fc10f5e1d983d687b70ecc1ed5207a23e214488c52058952480e41b8427875a109a900c83b114547fe3a08cd384c60c32493c9e5124d32f62b98594911717bc0be43d587660f52443c88b0f8e221a65ac81d025e15cc2d346d1902e1fec66946cb90360acc35386ec8a0332f465a85b31965059636587c90da105760b283e702b913f628083e309f947f66c48dc9119e37328fdcd8d1bba22cc6ef51f983fa47de071817ca3eb201c36351f391c612e445251f1883e0be2279c4f309c60ff28f7c41905f247b61f884f8a3d71074419451d8a1214722ccc817084220ca17dc2fb07e6229a2c8c5910f9616628f4c7c70fae163a4adc9f312b5479e097816285f720642d387d711410bde17b83e505f5334e2108830971f479c5c78b990b5e2e72665c4231065330e6618cd319b216bc6654cc3998633442d98cc4998716e42e28cc2a3cf2e245ca85b317152e262dc85c51711479615b869f0dd9478e3fd882aa3c304dc33184c50b4e1f5c45251df80720c648eec08f23b70e3c8ecc909141a257a8ebc3670f39475648689b193ca26c28e9c2b305621e728e8c7410a85473e0158557239b1cec2a151cb84d61f828e4c33f0ed525464de8950a38f17c43f051c58e761daa8e1c35b014547062fa8542a34700e48d1808f810a023a8dfc7f9105d028e04380a2a37b108417951bb883613fa8dcca1313f12676505899ca36f1ea43ad51b5943a25d28d9c02b00461b8428e51b1828a08c28d7c05701454686262883b234146b648391ab9416244a0a8c15107f946a6505892aa34f24b45068914a34b276c4de890ea34709f4485894d93fe25328d0c8190cb6236c452410b8202042c016519f90360abc1fe519d897e211c21e519b8aca02ba8ccc41b04a2058a8cbc8190f2a465615b86f0a327464c6eb870d19cd464e37a86fb19d5464615786eca31f1bd434e86b0a31b0e8c04c835285db04bc2d342dd85da0b741fe518b80ce14828c4c401088213628c3c69d0db1) (ReplayFast.packedGroup 6 0xf629f1c8730ed94f869a987e10e7e150a9efc3f324014f763878bdca7b70dcc18953d98a9e4ac29ebc3330ed54a4e39d9292a7ab4e24480c90100e54f0e2a793c2a7a71b041a282e50ee24f46397829710f221cc9e7c417105d4f360138298a6bf1cec9b34123a6be0f6208ec123003604729e5c5ed0bde4caa9e4c5f70fc14f1e1b989e48d6327344d386b0a78b1da49a3c87910ce4d4c9a387e0a78707c405053c186721daa9dfd1ad235d4ef64848092a77721b43f053b990e61da29dbc915121202429dac5790cba169a9d9c41310160f629d8c4bf108e22a2925c6bf249547763d691dc93a31a7c37643df93a20f7a9d7c5730b4d4e262a8938882b3176c305415182b205429c7c5db271d4eb6488808ca757241c04653a98d821daa9d3c35513c94e9625d932aa747200c44253a18aee03b29cfc8990cc94e76424843ca7370ff49ccc131026a00b29cbd1ab014124c6498891901411d8642887b50ec14e563ed86cea7271b8428c51c18ac247029c8d32b25a904fe09f8072a71f19cc305538d90a21ed43ae538b9356182a9c4c04d23854e1e3708728a57f099495f5385836647da9c1c7c3058e25f29c0c7a30cd21b4c2cd8512a6ff157c0328355015d4df6130802ca6f717840b74a279312289a9bcc1a9006e024a9bbc5330c194dd6369851282ab011c0aa537393ce1e229b7d1a90bc24dbc0b653718bb614d29b7c01312914cc606b8170a61b00c404652eb8e8e4a4e2ae9292a5cf179c50552e1809a0282969c32125394afe35d86dd0d514ac602680a2a51b157c03280aea4f7157428d52798b3a144a93ac35b235d49c60f889f924c70024050525b8e660d6c3c5520b80ca266a8c4c04d120e46ac051518780be142494a4b898aca4b82514c3b52619284e044928c9423061c9754a0d810a49d2505c03724b5281e2b2933093ff1d1495f49fd807e49e24fdc56125a527e6044926293e7204c8c349df831e482a17dc81905f5271e2e98b888db7204c36d46d990261b62215c3ad0855208e407882291272044449489590222252448c8111121144e281851282d702240b54171811205c20b7c08902dd05b6044816c814b021c05243bf87560efa1e1c3ab0785027e043809e8143021c05049c589464622046c0850119024604280908127021404949c18aca4b9a4cdc55d24f526462b092b084bf266c12f40df9336037a4c4c99b131125e65038978928f281c4a3498f9322263a49ac991126924a64c88928923b264448e4535941a14d24a5ca0d129524de4e08936937b27cc4e3495993e625624dbca1313f123e650988f89353284c50849a7942627124c0ca131301268e4de8a28931b26f44c6401793fe005a4d0c9ff13512526505894891ef282c47b499f9416277a4bdca0b136d1f0e4fe87c292f327ec3e14571934e15c229ac9a10a6925de4d185349293267c29a43df92f60f7a4a3c97907bd247e4bb83de84bf252412f48f9928e097a06fc91f01bd005e47c801691ef23dc00b51af8a96021c8d7526d902e49b2489c4af1225493e40d924ea48f15ec93852019032480290dc421248d486638e921aa3ff206c90c51f3903247ca8f0c81923c1332e40b8ccaa3c7205c8f151eb902e47aa8f2c81b23c9148628485208a33142428c518b8a12462a450c819114122a640c88a891472064451457f8a1615fa418c817106120b640b882c9057205c41548a79032229a076c3b901d920be40b882e87b30ecc1ec46ef90361bba8cac81b23291bc640d86f08dd7206c375519190364642376c81b0dd9147e284851e8a37142428d46a98a1a1aa28d9c55d23650bb640e82ec8b4b20742d245ad903a16b22d3c81d0b4d16ae40e85aa93cb0ce48ff46d18e461b424ddc9e51375496e042818f01ae496c049536d804e0c0c0c0536b865e334a0aac3fd02aa0f2408c5369865e0a629b3c55d0a854d4e2f69352a52b010494a53658d4600b24f3c9bd13cd4d8e1978296a6c3223c3c5535f808e0a629aec84106214d6e02d805d07f94d66399878aa6af216430651b982961a0411c429f87be1f0c8dc8976852f0a7c00e8296a6ab07fc1fe53538bd61f82972d2e50f314d4617883fc92fb0f7c4cd897ca5a323c496888f2925b283449652d58e924b529a7c3fd00c60dac05752258c1a08e44d6d22513594d36397872d0d3e1bc29a5d07f1efa3da40c68fa2a0ff41fc0c481a3212141fe866819720fd24265068908a6930a2c17b53478a16150a9a2d13110a244ea9a1c4d7227546761da919ca68317a4314533f908a229299ec8590eb94cee01882cd011e4ce68ec8394a66f33c466d88b719e94cd68ec8390a6670dbc1fe533191360dd43cf530d8c5618a4420880326194c9e25b9327042910f61da84bd08793d967b281a1031606947b7532f86e6466a7b2d32f035a06647b2532f9f020654841532d8d061832995c3b508794ca61b9874706194c9e1f384f68b5320742d453258fc24b942868542a64725041175321899e0e4298fc74b0fc14c7619b931b84c60c424e7ca07139d4c663a3830e92cf26444b353178ae61f824fcc9f90f854a7e94f8c32a62b02bc989c02103054c460118298a5c30dcc3a392e09277270449d530f8b8230aa986c58b26174bc43f052b786e64ada984c22f0ba208d2983c189260b078c33d9303829608c2980c1470066)) (q (ReplayFast.packedGroup 6 0x9cc13a846aa5b34b640c05433803250caaa8c3a509f9553e023811f004e0a6aaa6cb31182a03d4614554583e24b8267cc3230125118630f8803110104460e8809a820b0444082802c88b7169c2dd444f88b611842278d5497cb33e467d8be508822fa267dccf9088a112c67d4d01868a532267ccbe719f2115c6804fa7aa8a3e9a7ced0f51f39344e0e4849a99ff55346898cff08823422aa6d54d1a02113467d554d888e116467c554ba33a1e7a87dc11321f504b6292914a825304b4094802c86db0db41b883fcaa9321dc3175547858a3382aa2c32121e94a5629e9294aa871abc7d85271a35246ac2a79270aa3b0d54a8e5541a23607c4804553f858a0ef4140553d877a3f82773c2c505863b9aa9dc6b926a517069fe85c1122a000c9de55398a463eaaa9bc133005944561db826b26a543ee40583da864b0c947ca50ef86520c9c87750f5a1f6445419190f4a1f70c7418c90fa9f4f54c47d39535862e3e4aa99c86f100e18ba952c4c1097a4a926dcc83529ae21744d48a1e973354cc6dc8b950b9e2e626dcc5d50ba236e2a99c5b70b7a16fc5ce518b8dca462aa8ed08b2a3a035c826553186420c6c18f8f8c96cf2dac5b4875116cd51ae3f5946aaa5f23f450c552d92fe283a673c6ff0e2a1c64673552b8a8214e4a94c81b10321e62a93c541013600741884f8b832a0242192c3251f155496033851caa47011c08c552181c20462a8fc53d07de01ac940551da23617048044b8f8b4e04e428e49f981ae17024e3c391290e46ba2e0d3fd234e27e22ddcb8f0b82271c2dd85b51b41271e6ce85c71b7117062e689c70b823662a8dd51b2a3a1c643858ce2aa3b546c67587131ba9546e38a871b0e1e3382a8cd35b0105545e2ab8568aa2b1624a875397809a4e5c483551386421ea43ae5511a4c605b2a87c1a9124254368ea860aaa17017c28d55098722257c4ae89092356023c000809ea8bf0d6ca2f550783120c840485505887210ec4515503911e192a93fd27f0125540619f94ff8e820c42a7ec589271d53ee0ab83c7023153e6487891b011e000405054f7830253d60138310924300dc0d4808c8a5f05140c380d701f624848d591a90a5d53ce07194f188660602a77c8a711420f8c3e3882ea9db0adc37654eb87ee1bba8f9c65523e61f5c17642b1805a4a0415883fca9d320f441f8542a9cf08ec0558214a9cb0064011829ca9c7017c4cd549180721abca4854e18e8e4daaa6fc83b11b62202a6ec83924d5536e259932aa9b31fbc303885ca9af20d444854d5a1ae214486e54d3900a210499583e3097627941eb54d19166533e25384daa99b1f1c3e586550b4e0fcc45254cb8f8a1f4c2ca54c98e761db2a63c83b114919d62ed8674a98b17a42b08542a98700e4193808ea983000404654bf8d5e468aa5ec32f04c615042f785ed19a60c441b2932a86870d0c04d54bb898a22a2a5cc57f27e152de426876ca96b15fc9f954b38a7649cc33284c5114552c639d8768a95f255c4b75465a8ca47daa56c5e9292952ae2a0876aa95306dc2f78628a94f150431454a58086073404d54a38bea06e48fb54a18062527e0d1808ca73f15849cf549d832e178430551f9836647e2a4dc8170e4d4fc63b8876b107a4fc2a4cc8730d2a18aca4bc5410ed152562b18666a92700c4a48c75b234a023aa47c037011d52369fb87e0a91708741c85489871e0294a43d1ab12b94a460ab9290a90b1a2431554838dc60ff2a40d1ab28ed51fe2fa8214a8eb1cec3cf53db901251d29b9c74727b525de9b98976a8fb2104995547b801201caa3cc69f0fc151862f99460a8ef015c2a580a0a8eb0a441eb54738296515aa38c6470b36146aa37c35b0149470e2a891c2a8db21443418610a8d7101c41154698c5618a4401883d0fc1211e06b9436897f211c25f88a2a8cf17bc10a9465897a0602a16c1eb0cee50b214fc5df053d518e0ac9423123a26d2a30c74b0a85517e0f08551014a1e24a2ec9e7123514be026852ea8b707849705459a8520292a2bc04d285d51562ce8646a6a304dc2d551b78e6646da16fc2df26a14e2e2f094370cee46a49c554538bd24742a28c54d1291513e20a83d8925324a44da544d82ea0c4aa25c58b27e54cce1b59332a89316d411842098412082c1fe54478af616a20acc67702b151160de944381c60602a20c5e90c4d50fe072859f0afd50f62ed943c850f0a1c016543d8a9a191aa1dc9890f8550e61f18210a86f078c2f3816ca86b13241d4535580c2018c1fe420384064d52495c5e103c205b44958230926317840f0893102d950ce011829aa5ef162497b54318b86172c118535f8a124d7aa17c1eb0cf650b6a11942b846250a64a08918a84f01a41fe54238a9e508a297c1e10a5e0282a12c0d701f5508e0f580a0a843015c2a5941f83c20624a0ec0a1235a02329b4c26326d1506e43c858d0c59506639d91c0a82f10540b154158e8e4702a09c30d06220aaca08c4bb06ed503e1a780450135503619f809aa8170234a04c9271219501e18c808ea80b09ac35453cf8ffe4f3aa01c1f11415500620c82f4a7ff0d8c18653fd8a9e07c405253fb81c604649fcc28300594fde08c880b02354fd634a862aa7e71cfc9f8c73d0fc14fbe08c811b27db202c1eb53eb90120f729f4c0d7031e27e29f3c26b0d994f9614a82990d8a) (q (ReplayFast.packedGroup 6 0x53ee018958a825b14a4096452f806614ba7c5c3291f1543be19090eea9cf00fca7d53a987da547a1d8c4c129cd0ebe1a293a881bf0ec406f425f875e097a47cc3af11f115c62828570a56f159495b569386725a4ab1ec33d2d3156b601f95acab5f0104ad75633894e58f2ad0c4ad2c65566e37d959a8fd71facad056c58aaa55e2ac4c3352b11462e2ae918aa9a711e4a6954dd895a53724f9c6fb13e54a5e2b19296ac971214b2555938e82564aa02c749280943ee20a90faa57f04bc92b47438e864afa923c81d248d486e3fd921aad8714ec3b6412382460a5ab60c5ef26cd5afe2f7939cad7b04ac10a56bb8ab61424a2956b98bde06dc31556b7909a18b2b5ac4d707215ace25a8376ad631ea43c456af8bb6191ab56c1df03054e76284939cad5725ec32555cd825e1684ae656a986ce5662920d2410f310b8e02082e2ad4f1a7c38f9190ad4b038cab255b5808e56d2953c1bd254d5a8e3488568a4fb0ebc1d5927cad430ebc1d5803904f15a7e472926cad3717bc0e1862c83fb07f4b4d569d866210b41b2830aad3717d40da817cad331d04216830ead2f002449f892301f528a62aa868714515a5633d859d0a8e191ab49c04105d6098cb48c6c105315a3e3e487fb0de21ca2b46c423105d5a2e2ad8542ad13040c01656878c2a150ab42c7410ed55a0e0269422ad034f3c397567f8bb61832b3ec3450e824ea2967c50b259d211e0c38846acf70514b3cc187284959de3fe882aaceb01cc005827ca3af1d1c8eb56738a06176c2a38948a3f317d48fc56718e820c32b37c54f28e14e762a991d082f305e49ce55c783d6153c33b85db2b8d59b62a780a0acd7010c04d5669833651cab33c6870ad159962b985a4a8a3176ca28564d8632024aa35c55b0ac21baa3d0c4ad1072109c51388908f371e8429d879a84275934109946aacc7038c0bd537d8a1201a49be56618352069c792565f825e057a3cbc7930f2e150aa70c36729c1597641b885cacb71fb441b875110b559663fa83c0a6973d949a556579016044ca275655881e208ab29c46304ee0efab28c7e50e2e208ab27c7f1078159363f583beac971044b24c80507ad591e473841d237d591608681d285c70b8c14c56438ff220aab20ca1d29ad58fe26188a6ac7b22ccb1dc83511254e5e2cc829aa61b4e5c9865639831a027ab1bc9a914051e2e2a8878aab57130ca6352598bc256ac92c8090ac6b21dc31556339072224ab17c80b197958ae3ff962e82db58ac0b65631882e0f62b17c417106158b620b87ff07ad58ae29580a0ac5321d43b65627920601cab12c87f0ed9588e284850b2ab158861c891d90125587e0618f2eaa17154ca85561d81963cbab0dc39523b20242b0cc2b706ed571eae38646ac2f24744df5615890e13f2b09c0a5290e0e42a2ac5db28a958460d18090ac1f1624832416b83c206240528915121224b4046800302d5583602083c505ce0a52b05c38f08120e42b04d137063a3eca088c33b0221581e18b9320ac0b0744af054078072501ab01c5ef29e158068c8851cabff21f43f055f18bd21554af8528f8bde070c94755fd87fa4ccc216830aabf70b0c18c8394aacb10cc0bd54f3837653ca027c04f2ac957e60278072abef18ac314854310fa21ac2c592ceabeb062484f55f3878a0ba414a55f18d0e19aaaf7c2c300e557b69c4835b2bd528460c881e1099e051450855458a9e5512af5d487071d578602295e094232844117942925c157a60e895e78086579619d809aabc7133c8dc55e18696026a8d8c19f236156e626895b8abbf107c17955dd87ee0bca1eac41507a9576e3a387a2abb3051c118529180824a423c5c78b0145575e67a8071175d575621c830aaba704f411c55d18a7e00b2ae7c05303ca0282ae6d3f70b1e046a988c01926211e2e48d89e70f15572e01186cb0a394a262a99288ab931a7c37555c7937e247405055c5a2ca148c8a655c3861657060138180ab7f17840f0816eab7b14a48b255bb8306009c18555b990aa119a04fc1e1046a24fc49e892d2356029404f852b001205b20fbc0e703ee05f2adbc1a525c556d61e68294ab670cd466955b183764a8a278c1c509e2127aad7c2d904c20a52ad6c0e1029e047aad5c19702d956a630695a7a3aa0242ad2c34d0e825622ad1c6c50d7a1f82ad0c4070785567e42c873324fd567620a811302c1566e15286db8d3a1b6aaccc433061d4b662fc843725b1565e2b486552725565643f869303921dbc31586c50d7a4d4aac9c3392635564614c829704ca0f3c3f0558f8bc206340b6558d834a19dc2ed9356ab17068404954718bb625ec8d58677284607ac0259470ab13098c2198310ab0f0c84047558589ae5532ac1c1370b4d56063608770aaff068cabec60d275b4eb44da557b8bea167c075857eaaf31a342b4550daa1a024aabbc8030b2555d692c808caae7068cab8d50d01214a969528214a84f019ca13556f8102107c0ad556da4e2241aab5c205030555a62a6888f0f09559e0ca9270aacb01444ba5563804e007408f556184c60a72979d2f306a5553634282389ab70e7c1864b77aa9a2ddc07980f11ab52dde5bb8b30a6cf14249b3555f828a2cbe1de8b2e96ef2ddc07b8b7caabb01942af851aa72715749c9555b883613eaaacc12f0b51555e1f983e302c555562b3851aaaa7) (ReplayFast.packedGroup 6 0x1dbabfdc7d30b1d5ba63a096e8aff30d5415e83a8aa0715442f381f12a055fde9e7882f0ff60a6abfac4b90f3d12f625e82149fbf066c0d08fdeafe7066c04957f1837647dabf7c81b102e1cb2bf6c3b3076e0a52bf5c8db23e95fa6239830eac07070cb0157e78346066c77157e58342068c79257e38d2223c2bf0c3312fb15706219959906161504ae057dfa37e20bc3fe862cafbb154cb51577387665dcabedc6710ad1599e2aa9666a57317bc51451f586ce4ae2132c047079a5734ada802704ca47d409057d9a9e61504acc57d7a44e0232beac8e5279d5f4e27783a8afa3214c269846aaf9f0ed41db8312af9b214ca2157cb8dc24e4ca9287992482169c3eb88a4af932144a2157c78fae2202be2c0210a355f0e447878aaf8311e418857bf8dbe5012bdec2e52e4d5eee39987a70eb15ee6349862aaf6f069c8a0523da47a41babdac027003a0482bd9c3b3076a125283ac1a7035a41d2bd8c32f06215ebe3d387332f5b214c0d3927eaf4f0f24a1354438f4e510a0aac5ef03ee0552ae6c3412b9905560e380470bde4e14071815491e7205c40c88f2af4b157437097a72a4a5e9416e57abadaa060aacbc1ad2b2d5ea6bd188010e5d5e9e2ae86e113361cb4a92806910520ff4bd2c36911361e6abd1c72f0e5a1a7c36757a1a5620d5419783a8af3f157437091d6a5f714249b3879f298a17b497d579d8d22545abcdc1a326595c360c481e32e194cb6428932caf3320444098784af2f17bc0e1862aaf2b213430088f5099208e2b72c3cd2dc93a9e8758ea6a63f0c4c96a931ea8831a1ca20576baed6169abc9d19d17115e46acd96330f0d5cb62a696fea89319ecb9645af8b5e5122bc7c18904615e360d1967f8cee59fa989c5f526255e2e0ca818921a155260e79548af13071c317577f84064a32abac1892aea5dfabc3c4d704715e16286826500595e0e33e84d7046d5ad63da96b48e731ce42f28948af0317bc0c1577f831250da3bac7750c895df640086ceaef7286c44845ad8ae616b2bbcd1db2b0d5dde0e4862eaeeb1d2c186577388220ff2044c54d01115dc60a4819301f55dbe072858eaedb562421981b50a8205fa4bbc73312ed5dae2b9811aaed3166c0ef96aeaecf207440c8668aecb21640cc860caec7467495e576191ba4802bafc49f05fe1262baec4b509f15d6e3999450aeb32164b8b52e983c64ba44235757900e163abaac4350fc15d4e399854912915d460a39704ae9f12e4453574d83c6179c32551e7a48e048408d841523cd521643b9484ae97099435454858bd2521246bc4d7111e235aba4c42508cd5d1e1bf8236a8871ccc3ae46d98372510a358c69d0d621b62ba2c9b7139a27caaa7c3cd2a9d5d0e1318335078a0a72aedc5651032206c1b995daad2b176cb4a47a3911a1e8aa91c1572a455d0622c8212ae7f039c016573d87660edc14d573b8006563a9c5c00327155ce61d983b70f9a1f74363829aae6f00fc0a780e102355cd61f8821085cf0b9c16c83fcae6706ecb5257318b1a1f82b97c1bb03015cb62ce96feaa470f24a915321863e4c82b93c2632e4d5cae01680e126655ca60a780e102755c9e19a95b4ae4b078cb8f5483839e18a2957c335255d27f64fe94830a395c0602082e72e014dfe1c881df26fd5c8e013829483f70cd40fd5721840a4a3ab8fc18b25c55c761ba928ca1d7157c875571b9132270299ec31f26795c462f09710ae331ed426b95270ec15c5e11c89ad0c21263e4c789dc926705144238933125e59d64a889032ce95c560e692c0ae2707049605711831a182ab87c12b01ce222ab86c4d70cfa08d2b85c9ab2b195c0e1319702ae13039c0c15707838217bc3165705833a08e2b81c433066a0c2ab80c3c905295bfe0f185e70c8d549eb7f8394a58f0cec21981bf2a4e4b1c04d56ff93ae257ab7ec981123d5bee4478d90adcb038c0dd952281130224b7256d18bea5b42b7cc6c30fc15bdea348542adeb491c8c356f38372598aa22c4d707294f360d286772b1a26b49715083834208d2815c5ef2889277e34184d304690a4e4ef8293033606a4841429393be40ac819428785260a1a83fc01b27993d960458f6520fd5bc60ee96d103b15bbe8ea8092addb17840cb860ca6270814989919aa27f15043b650eb90362074866c0650a4141060c281a1033641fc89f92a320ad40f682081ad035240f2820d0cd034e4102869d0d3035a43aab75c5730b1d4f5e3a093d6a087439c0d49042add30d24b1256e783460562b72c5e712915b8e2f381e302dd5b861d983b5093943061dc83b5030141f6860819720f95b7e3a08768adbb17bca7956db84c65b4ab6cc8070b295b5e07181bb008e0f3409056d58bf24f22b69c311274a0c32ab0c02702f54df62a0876e83f7011c1e6956082ab07ec9be8154ada3038c0c156cf90120f5ab66c7c70faa1b32b65c81d026e0ff2b64c875298d526e40d949aad8f1d04188959327cd5a6643f81c924694d862a69360aca7200436656518256057aae6c3cd052d567e09995ccab2f0ca4acf553f8aa6565a9fdc03b2a7d24c60c68930a6df011c9fd492b831a24aa92cc08926dd33ee0cb9258889f113c67d54038bce500aa48c32729214e2e0c6938aa4b71ea492d44f5810a13d293ec03524f9084e2038212ab7f1fb4b29558b831a56faa8fc8c12ca1)))) (q (q (ReplayFast.packedGroup 6 0x39c28d8137111563ce28c9525275d5aa619896a8b1e32e342ea8daaa6370cd498d58efa79e1084c53811eb1db148c7d858ebb1d645948b687b7223d63aec75911d0f62448ac75c7b50f6645a2c74d3bf26f1639e24398e588e20c42a9cd5391f61638e826858922315506aa0908aa21b130c4514d9daa863e3a6cccd990b6e173c6ce50f59002488c36750efa1de43d26d0c319064244326cccd990b7a3682c70c5ab1731637e7d685891eb5637625d8310b1b7634c8fd98d7b1a6635ac6ad8db23f6634cc6a58db916a22f44578d92b1b313041bb58d79192378ac69c8cf1172634ac6ac8b5115a363ac69c8c51bc163461f787df0b4d344645a88bd1a21633e7d580571e9d34c6193832121e134be69787031a6157aeaf580a2abb319ecaec542d833e50b2a7ec921035253f23c8c5ef037a18a2352c791056e1a92a31d6e70346518c4da80011222527a21bc5f9086d63362679612a7eb21cc9fa58cb89a608e2c64c33f2991631eb7892d6ad1717d4284968ab18b010ca0658c3a356470aa41c687290563063a087490d9162fe39987a9267962f63d49320b17717c42f985410ac22264a64876b0f3221b4a3c58b986a25e6e43a94c8a71b0c84b08890f121a276c4d8938d0a665e6ac5bc68d2a2d62d64868941316719ecb9258b18062024ab95c1bf2bc11a9e15986a70ddd4dde0f0947692e30244487890d13b626c49bb875e8783098cb9541af878206bc49b8970b15f0acc0165741883a1fec475882eacbf2314ba054af84aa106cb2f42d3877e52bc169574590261a74ba258adb15a0c7418c90f6b15b444c19190f0aff71f14bfd4c1b8fbe1f342c74be58b1244c2227cbe5089e306c60984431829306e22a844918353736c5698af1b0a22f46e658af9176234c6ca58ad919e233445a8d88b157011c1e6829c9ed33e8c7ac81931ed14e8639e86a882e70fdc1f28160820f04c40b98107274141be4289282a08741bc8218f82a0df62ac7e1819b20dd62ae0cf81a31ebd62a641c84268cb319643288542ac1f583c8ab57878d065e1a1a1c045068559b6026966cb14f1ff441758a58a4a3cbac51c0650abe147204ac3ed07c2627404a86c105f162863e687df07660ee42c78120b13f0d1417286c1052d02561db83b3069e503c04a829cb13b0edc1d98045069e0a52c4dc2c323bd06de0db987eb1331ceca624e75876e0ed49b94e4180fe01e40164e2d876a068c0cd81891cea38b48158e40b12f0ed41d998871829625618a94feb1270cf4a7fc3b7076a53fac48c2c31cb5623e2678a8ab11b06fca3f588b87da0fac1db83b506160c443a383768447622c111821b1859622e5bf821f1661521ea439320aa030edc1da95009aaf11642238d56b11314cc3075781876a0ee4bc05833807660caa3fc3eb07de0ed41dc817b28fe4302a40d02b1c894b16a408906a42f0ed41dc81df03c207ac72292c51d11395e1db83b5066653fa71ec1850352063c72b987f1c7927162008441242e2712c43cc33089a306ac42c1c330fd620e0b18118b1030d4404d587f8bde4302c3ec11b082a04829f0c6bf27c150de0c49436b0f70ca4790572f927a08c2a1bd1a90112004ca1b443781c610dcb975849834a6122c3cc86530ef23d44788829113a0ff2c3ac84d250561ce2c096d6b0e30ca4be6586fa75e18b2352c6a50dd961b611896af30d725ec49e5869833e3eb2ae1c3312b850f2e1e586c3052d619e8ea8610b0cb1094b785863ae4e3c82a9dc6bf2a7561860c49098b0bf14e4316585d840a02baa4ac5f5040a5252a29c56328a5616e2128182b0b310942345857a48e222ac2ac5f5040a05f2c29c2052da16146071972ea65b17840c6932caf772144bdd584f86625662c26c43303b9612e0d5984990b21842c23c68d1715570e2f781c32b8561164478ba8b087162459958418a4a3c0abf9c0372fe524d649a8846b07f06a49bc94fda3aa53f2c1ec549111e19e4326c59d0c9933e601c8cf8926b5bfc49a89beb0772a2413a8a8e941b1abc506583780760674c1b583999fa329413a8d26b06f0ef407c57d1825e16aa4c7c98f2fa160d6194832721ed60ce1de827eb06360bc7ad803b1f1d60be01c80372091594e286853f0eda594c3b5582d9f4a062c7c15091831e4242c04c1a3301141f60d1907cb0570624856582982564fba921c7cb248540be8178195035a40cac13c19b0346068482b4497a41a125a820c1a32081558e3668809100e558abcbc87f2f2d609632b85a6941b0c9c39987a5141957fe43b979690d721acaff58238836057abc5c58b01ca046a84ac8070b1e1f6c3665087af1642540d0908682ab071c0aa55d5a8fe0602ac7c48d023d475e36991d685af0b8416b83fca4c70d94aea514383c2498cac750d1a1a206840d690e8a1a343440d19142b04311c40c1581fb0161daac0ec3f707ca057ac0dc0eb03010ac615882b507f9570e21995c2b03310cc0c152ed83be4a3a689c5ef039210cc689818110d621f401380eb25da0c42c05c7413015605e0cb9270b02b4d74b6958138ff22212c08c3330ed94fc61a4877110f64fc2c07c8550ce960362a0862cb01710cc3b6887b2d8d4d063439340b01306248555807a1d2065c843548d84d604aca4654b9a95652e2c02c1e12b1d600e2fa94f2b00352ac2fb924aafff21843f057fd90fe) (q (ReplayFast.packedGroup 6 0x439e42a885322ad319662e8c61116a3192673cce7219e424c0c6914099cf339c842819921cd42a620a83d719cb03246724ce7834a062c8544ce38192338c672c39f074a4b32381d1f519ce1c0c38d8ce497b31ba439d855d32f21e7a388cbd90e2152d63b6913f296965f625b919297b31c0c38d8bd8b2f715fc42587e0b2f3206425c9772b2e7040cbc296890a121bbacb7c4b510360adcbb951f599ce375c3838ceaa3275754106471197ba1c1c62c42e38d561c441715191882a057a7c2cf7503163e124b9d19112e63d4c0cc8f5c92e706444b95191834e40ba6e9c8ad19b903b61ec87cb01d934be0d3905e99c710541eb87c90f8a58b4b6786f30192464cbb984b91a5e0c546e98ce306ce1bb26e9c41507ae1f24b1696cf0de6464437cc6f923ea374438a8dd2a3eb1c0c37f8dd48df31be4385870f1bad34be25c841507ae1f24b1696cf0de665bc1d091911a5e1be43878d34a32346448fa86eeb2df12e420a83d70f9258b4b6786f319c61bbc37691f58aba47d28c9c41507aa040c087962d2d9e03248c99957329a338aaead5d502f5308662b8c2108a22fc2ca6c2b332dd464e015853f23260e6c189519399c60adc29f802b06251c46388870914fd0b8e5408b190e1a2c32064c41509660b8c1ea96cf07ae58b43e2977304ce0324cba836332e6099c081810f2d12655c15c8ce3b29a464c6ea8ce31ba565d620a9976819312cc17183d5082a0f5c3e2977304ce65d4064997784a213dacbac41507661424a139688819312cc20a82e307ae1f14bb987c704ce0d8ca6d83d52c5a5b3c1d980c923f2058c9ad968932e714fc1d2830cb2e3181c3028ade81935dcc133810d0206043ccb8823d019247dc29e968932ae0ae43939940b2e3043420a83b302c64d6c05c9689042a14f48fb596f85725a22cb6c7130df2339266fc7190e161bfc66f4c458eaa44da171c4b304a2105413184f7065e0b8c0b18c4526d70e7c9b54c458a7e01d4b44463d865221644b8463bb2da18ec620864318a118ee31e863b188965b65df8bbd0c722f22b04d609063e0c847cf596b97de2fe43008bea85c710541ec815b10120b8a143c2872d9d5a260879688b2af0ab4cab55dd883e55bc04095dcaee300cc2c49770ae5f0784938972ea4e746a449e95d88f27150433792730f26130c34688a2b2d3017c28d85a3320627f23a7c74f2cfd659e33f88512dd919d64288674ad2f07aca1796972bb161d6c3a9440b2cb077cb365963a35a508acb0c7410672564c131876b0eda1b1435e981510824b3c3f085f70a85657e2f79948905720ac8f187f90ed14be6a5081a325f165760f5946e86cf0d9c98c595b9082534c44159598512104acabc2a900591f9e3f387091045655661c85c918a9654e42188a0b22b0f34ad757ff85560dda8e6c56523995b4e90984c5041e085499f813103014fce20e97de9e3b1d04187428185024fcc43686bf0ee10a063b5876d0d7e1ae4bff427b806a01ca002c281000a09ea787c8492da50b2616490f3322a3c3a164c2c9224a0b0c79e42c9858a0b2478e59518d5e4552678ccf1116a33d2ca5d94b21b54d4632b9350993f1f6c3ea85fa98f7326c63d877d193d653e3ed87c90b1d338e3808ce2b2931424ca450b183d60784858594db29a653c67086f719c9653e38887051ba1653638b86fd0e12337aca5d94721b965262a98542b28f1abc85e59458e42493aca1c779327946563b99194b28304b47964517a48e00b428b81390b5564fe3be993d91221efcc9dc9f1144559ae0e5966ab2730fc41f182f2b26f0cfca52593583724b02c99c79f0f320adc37754718a9e068ca385931a54e40ac0de888b09795c2e2ed97532e154fa64bf98a8a34f4fa48d39544b033077cc0c592f8d0264b62c48b8ab25707acaec59298aaa15a2c93c803197964960a39678a3371d04b6d437586ea466a2bbc5770aea0602b35c3512cd549ae41b885b2a5a49aa209c4132c91648e1d9841307f9648625b82450429480e2559202b23f0a24b164dcf917a373a6aac46308a23552c8ec5590ad1634e45c88bd19d53566221845d08aa35628fdd8d523f6634c6c8591b87ca0fdc0b14f95a26e54c48778f94b233017c0415917858664561669104a0af068c0cd9056b1ab2234c6a525b8aa2496aa32c0e328c938b60d08e2c9c7b066c71e58a9895a62a21e5c2e9079550fe2f8943eaf63098cbd8572980b65ca2b54c7472d515cf63fe96eaaa3f0d14ac05447881e547a1d8c12b076104ce0999446abef073cafb53818ac24e02514c5e9145156561a69594ab235cf4ac854698a8251a2c89c8430a8558fe6a5963f1b91644648a8909280d589e1618031280e468c485800b2c4d643e3409570a9830614a395471a8e2571c48394c0b21b038c0dc85f503be05f2975c35525d5642e8d694a0b213153c04391ab12920034a1159078d1a44ca4fec05f13f96416399854d2d615d4e2819752a4b3065c2a881e124b2241ca4f8001000624c2c81c20708725b42c80c5610e7654a41319593067253243b588011082605496791c0a5ef067c97b53e18d724f82c7fc34f0ed563f618d827cb1f71e64920933eb1f31a5ca8b55138e66544ac7bc7ad06b64a1a9dfc35b277d63d63db9444a0df0c9c3d3873320dd51be2a8946eaa9b135c0a5954ca6474c8c48c488b80ce) (ReplayFast.packedGroup 6 0x1714c06848108da10541d984a100f20f6c08782690d6312d418742698a1a0eccbb9935b04d200b203cc7d50a1a1f6c02080792b2117161ec84e584aa505a250d35332f510a6c9c84fe87b301fc24184850c5e43ec241848508da18ac2a0931a85b30b641304079808201e49fc43d380fe1214240877085df1054089815e850b13fc25a963c8507618486b4247a43e42740c681971f0507be0d48921281203fa0bfcc5718721804623407f85de105403f83f132ed03b625584288193114cb2e407f81921bccb1580c902fe421c12380ed1b460bbc0f786f3082a0bd48f8807f00f20a3414182850e1e296c016428594a200b20f7c0c902fe421c1238da307aa105440493db03de0324379817f210e091c6d18711243a53244e841efb05a368c0bf9087048e032440284152c9248dc17781ef050a043c379828323e201e4cb986f8850b60b46d1817f210e091c0648805082a5924a8d81ef8de60a3438891ff0d3e1bb45ec921c819310540f788050192239c41740c985de07bc1e9817f210e091c6d1997509420fd4c16997901920ecc14283d91156139420a81632cae02042e78c1f2ef631421ecc2ef2d9d0f4e12a82a791d213f2142c2ef050a22acb6742859b4665d40bf9087048e65e4064982d03de128461284152c924b34631883932b2660a0f7c28532f207bc17791992322054c47684fc850b1054153997507ea65e4064965707661ffcb1683d9050a20bc27283d302c507be20a82a727b605fc84382471b4665d425b84a1305a65e417780c92cae095427e88ab11d611440f78c01176630446068c0718161fcc3588bcd2caa280450e963b29ae18c432187730ef2300c60482ed0fb61cbc37641ef882a595c9ed99552cae128422887ed0b8a316c6118bc318be07bc3588bda83df20dc1d681ee8b8b595c22887ed082a171463186b117c20a8c2079655070228244ab82d50f7301b40b146b185120204c9c45c58ea21df44898a2313e21ee2228cc3f0b923182153c17f210e091c6d1982d32f20bbc0648c210d561ac45fe82a708a2095427e8771115617145fc8c5d0ea6303a2e2c5c50eae303e9668f9c8b8b2fec5fa877d12261d44c9d87ba88a3595c842862f18aa11443008c0f0b8a66345fb4c0f8eae3c7489344518b8a663463042a7819260b46d1817f210e091c177997918421ac45fe82a706fa31742288c22854f3084b2b80c91b4605fc843824705de65e4c1686b1210a2ff420a82a7181e17145f7825517ea0e045e58bf38102058a358d98d0d622fe45fd8be717ee22b49f48a0f2cb62fd2358cf1d259a3e52153d62d04da10543ff83d92cae2fe45f58bfb14862f8c3f78f8517960a0cb44807905f21c845f98bf50ef20a9c3a886b09f0b0e045fa4c2182fe421c1238da3305a0bbc0648c211f096636966962c9f0b444c20a8f85180e2fc41be8c52984305fc84382471b4660b406484151f0a3082607cc2518c211445fb4bfd97fa303c2288be2ac8b1fa43f78c60848f091cb22577b907231446028c37189a312c5ea87e90efa5dec38b9654b307318c6068c5b17ba0e04c9f508785de421cb67c25109f907be1518811081e5954500897f143a25d421581ef2c75421e0619086a7bb23ac397531d8b923092843c3b332ea0fd4272941698ab307c8438c4e97af2f5c38c8c528e171c2c3898bda87ab0f5438993dc87ab315438d8bd687a701d41e9417fb2ea12dc064841507aa15040bf8247021a057a6e1c02706250f56c1680c91b8604341ea4dc3b05a0324cba84b72cc60f5643883d49b4765d425b982d019206146d1966302fe0f542a088709b47368c177825509fa23a40c2982d0192595c20a80ed1b86660c29f931d0136006400e96ceb3070324c16830f263b0bbc6d1825509fa23accba841527b6555c040872f2a36436c84e818b2269370e0c2934b301a4a2c9dc93db0ed9368e0c29975096e60b40649657082a09448c896631b464d2c31794a73305339667291369b470324cba84b7030a4644b3182512cae4c74317998a9b3f367c30186051b45367e6cf86071b850f4e1e98103021e0eccb4497850a7a14fcb11997ab317662ccc490d703164262cc5d131211e0634865531da3221054b249715030a1054b24940f100a0324444883d263966260d28199210146461289190b30f33143038cdab30721c4b24597585de65d2c16c2ef082a12d4cbb56cf882a5a2401683d50082056a8a0c23d215312dc10840ed882a040c0765091847a65f2843c45117dd41661b182672ba20c4a817cc65118222b462f4fa5b29a65e27c2d2cd2d9d3da60d0819521010986130829899cb421c7c2497392e6339481781a9212133964b98f6899c741647d281a9228131160d4905285df338c0649657082a42a440287ff101233941ea810d305a40accc182ef1889661662d85c9187531161d38c44a10b2fac60e8451187d31161d2872f188a4412177c62f04aa421439782ef02c5660e1d294a4b05b42a44048ce507aa043408187ff100a338c0648251074e0e941cf872f220a311467381810a820c3a622c771219e314c5f88c21188a315a867d0cf17f22fd43a89164a19f09cc5ed875322c9424e19792cca10b4214c168f72a10b433c84981a12109433e0ca8189219d660684e9135032a3ec2cbfc817103223b28fac6c10e5d439e8739345226d))) (q (ReplayFast.packedGroup 6 0xa363dd826111c601fc27084ef115610fc50b8a010f42180403f84850efa1de41468a511aa665bc6ed428d80f201fc242841514463534674828d055602041794a23876665bc8cf8cae942f25fc50e8bb28f77098413488e311560954177860100fe11b4242843f142e1eec500897f143a288c3038de1176635ea511cdaf1ae220e4a6e95a101da059c3189141190d285e6ee86071b551eee130826911c601fc27088ab04aa0bbc2368485087e10541d987bb142e288c3038cc905565dcc40e85bd1b35288e2e48dac942f288c3038ced1aa237846bd919f142e3762511ccc91a8a36bc6b8919f1b4a285e3c187a08f7701fc242825505de1eec4558a228f771fa43f28dac84c301fc241860104aa0bbccc2807f09061204300825505de09843dd807f087e121423684830c02095417788ab17e211444f8c8370eaa216cb2287e518791eee03f843f090a11b424184810c02095417788ab11c62fc450a8a0f142e28144bf89f117c20af46048c0f106e511c5ec8c0d32de1c443dd4c0f80fe22ac12a82ef0c02120c2428c6114a230fa3ddc387288e1d5462c8c630ef21eea604cbf7288e2fe25f0ca0f12fe01fc21f846d0906180412a82ef11c62fc45f08bf3882a09545f94bf1a63a30725f0d8a917c12f662548426976701fc242843f095a20e407694dd2b4222440b38631228231ec64d996f0ef2325a528c7e914451a2641c897f143a03b4a6e95a10d12322a511c71b2ca91f4ea6e95a10d13059c318914084d3095420a826902bd0f663f78bd884d31f4c03f83cd11c6138412a82ef00f220242408483090a1054c06868902c6589413487d10d9d09a603f84850906617cc0683cd0206043c03c8809082a0ecc134935307b21b223e9c07f079a040c08788e309c209543008079101210540b1808100ea288c39687031d6609a436644dfac46137a300c07f2322040c0878817090211b45d993ce8b2759ac367428385063eb226fc50d296a1b3a1e9c4b911c213fa16cc30f1efe61a47ad415185262fc47b78f5d030e3e02089c845238d01ee7b58fad03263d6a03cc07b2b3a01fc240807b21f6044c4058079082a0ecc16c815f09be05443e9859285b3010416c417f82fe48e481f417f831a067c818407b80f601fc24084832322043c04d407b9812464403f83cd00f601e41e984810906121420a83b3055a18040bf8c0f279e294460f951b1fa1307e1568251183e0e7ca8d97d91fa6091c4288c56983f546c7e98f9b220a214418d8d32981f05fc27088eb2a36239c7d84601882a464403f83cd055a302403d83d30902120c2428f8f1f66550c5288600976713845d94a51a7ba5a02300ca5104e61802604d191021e01fc03d80790902120c04d8fac97e32fc49158f5497e3067c0c68f5297b30324a6c88351a1501ee20a825100f6057a187c30f20be066c86b430f834606a481f407b981201e41e9807f0902120c236841502060ab403d872f04a22fc41878bd897e30f548b24bd9b012601a156c25117e501ee03f83cd00f60944604808b00f20f4c2408483090a10541d982ad09ba0e7c473951b220a5f6412390cf17e10ab603f807b04a2302403c8481090611b420a83b304c20ab45ec872f00fe0f441e68103021e022c241846d082a04f41d98eb3220a449412399512c4e598c5fe8f3d096e09a25eccc092a350ab6a8d81970346094486d908111ce12dcb31426197ee17245f5407b98120f4c03f8481090611b420a807b2322043c08183cd055a0f545ec832704c234c2156c081074e0ab25ecc48307aa2f64397912d063244125ecc48108da0ecc26e88e71d7a2eca0f7c03703dd09861d984dd11ce4a14882407b84a2022c03c83d300fe120423684150766098460f8321064e01ec0878103079a30847308c0e80f70944045956f02b601ec5ec84dd11ce546c821426184a20f4c03f8481082a068c0d48c232ade056c61c8e29208a01ec26e9773064e098481c4c2384a201e41e9807f0902120c2368103079a308c187d66330a242442a080ab061d30e60d181a920760c848224c23834641f41939806983f01e41e9807f090611b48748c1f0312066c25b90ab2cc641c2610cc0321e5307e03c83d300fe12042368eb521d25dcc0cd9071180f043c6034c11906e03b4a9680c8981330248cc4c0f89ba2eca604c2510ffe01fc20a962b105e057c27088e1010201d4511872897672eccbb94c0782062eca5efccf732de34d25ecd127064e4a14879417f9b3e05fa5d9cbd904ce0ad418542ad85e60ab45ec4a51b2d62ecc5288d2a9767181c3028d188c032f7c5d986050c022f4a5efcccd19b6180c5ef4c039b423f1418d8f9097fb614421b93c897b3099cae883109767661c5ea4a518c06347a511c07f07a2040c087846d090a0ecc40d97730566288cae8884b259e6532511c53d0059239e397919f0e49171625b85c504190f6603f83d10206043c2368485082a0ecc13489fd2fa265ea03cc07f09020f6412a82ef090a120cc06846d29ea01e23f9c4b73242171605c84fe80f30f6403f8483090a01e434382ed0af261ba03cc5c507b2105403c83f504aa1a4406684fe80f301fc23683d904aa01e425c85c5082a238c27f83b326b61fcccbc407980fe0f6412a841500f20f440af47f380f64162250d0db0336418a03cc07f090a120c1ec825505de) (q (ReplayFast.packedGroup 6 0x54da344c9bd12dd198e3fe8cbc8c7711fca3e4601b2a648ec3b645ff8236047c1e681d88b8b154c2b445938a6a39441da8e3d0346062471894811d0114d60678e6489df149473c44e5909a55f226fc61f0b1d137606b892a895b1a045c544a9acce163a241c7330aa22692228c0cd1cc9103e0ef92c487b30f640f581e31c3a5e0470743d99c423abc0f097811c950ede4288970875b0ed41dc85f52ad50d8644c92d0865b035cbb8432b95fa14d2177d56d011d0b561f683e105f25ce2168c7dd07da0edc1f783b90dde01acae8879c855b6354c6d8d96854300c4941428da3124a72142cdef050a149475442858a4e39e2138c6772d5d09a694e91a5236d09861ad85512bd5049e34e89cd134e1ad2087d8911bdd040e02b98c280ff198c5cc4079a332094403f841504c201e2064c0c917ba1c6462d40c98e361c545ed40b9a0ca3ecc0cd90dc80f301fc05c80c90c0201e44048481090a043c081805d32f223b2087c50d0a7e049a081c079082a4834081810f005a1a8c05c8809055a1b34064860100fe12144768fa50e5902e620a807f017209861e6815e841b142c31585968173105403c920d0206043c87d808101921804404807f090211b424283b304c2137405c872d2fde5dcc26f935b315d02e603f846d0906105403c920d0206121424088090c02032404090fb04c202e484884dd241a2024106805d02b61b3434f86a3057508364048481090611b424299792ee6207440d9767041a18ec3818eba84c313fc13098c10d610986396869f0d9e5b0c2b440c997e6105412a815f00fe0f34130825500f2202420a826909fe12d4064869f0d9e1054130825500fe09a4142420d90361f44bf787030b2608343644269882a09540668162824f1db436740c981920954177860100f201fc240848308da121420a872d0e06057c40483cd024e083496a86c8841b44fcc288247301a5892093d66b02c9032620a825504c2056c064825505de01fc2418c010c02172460640c98192098412a82ef0c0201fc241846d090a105412a812709fe12e41068c5b17b640bc1bd9122841b0df4891902f18ca22bc6314127887e0de4cc284510eaa049c61e8a5914ae30945ee9645106e12a490282a3130a26244ad895914320d84195832d10be1dfc3bb82710bfe25249d541279182049c5e792052a5a27c2093d447140225fc9028bf08193098412a860100fe1204241846d090a10540648bf717f22f9c5e5880f081e056c5f18bf51812049c500415b896a0e7c27f4127943a0eb448984a905462fec4ba91f307b22fb40938bb081930954177860100fe120424280c91a76172468f40c982b6180403f84811a6e1724130825505de180403f848108da10fc20a8ca31a3a340c207883704d2348445680c90bfa0a3407694dd18e2059c0c68197096e08347c480b309fd0a364c08a1f2b4218c434c426984aa0bbc03f846d0902340c1d686011a3a203c130843f082a65e48f983d90542345c63884ab01da049cb7e40c984aa0bbc03f846d0902340c41b86011a3a1f941308483087e10540648a0f12fe03b40af816318e2040c3f985c52b6242420adc26104aa0bbc300807f0902120c236843f082a0a34134815b1946347468194470fca2304b1b80c882b7105403f843f08da120c240860104aa0bbc130828d04d21fbc16a84b923e613fc1bc83d902b623041689447140626a406485b31a090b466508c1118cd056e16a997905421fbc300807900fe1204236843f082a329c6838d23075a20dc40a856d18ea03b44c1898912aa25e450c869b0192217c3d8874d095a48340ad826d00da0b42256c809079a1b3a1ecc4b904aa196c3f988a5228210dc0ad42d58fde180403f848108da10fc16a8d071a7a22bc2568db90efa1de45ef42d591820f6450a8a0f140a25fc50e94471956328441a87d301da319a146c25505de180403f848108da12146548d3b1a3e342420787170fd20a3469f88b5142e2804411428d80fe121412a82ef0902347c3008d3b23e616cc692426984aa181c6518d1d1a06511c4608837140225fc50e80ed18e212dc27f87d31a42196c05f96d284c30954177860100fe120423688ab09de238c13482610f760a343038bf305aa206c2728ca31a4234746818d1b288e12b43bc964114011396303848108da121421f8755112239347358953033e44fc71f98511c550b565f9826904c20a3430387bb11c601fc27084ef115609541778601090211b421f97730542139403682d50eaa22444a98689196235cca23840f0e2e48b2344c9570fca36cc34494dd1b4e2604cb78a1f1226351a4abc83710b649ac50a84ad140a36cca238cce92a706340cb81931ef64324b35903a91230e1c1be8ccf196232b4cb787a10ef2331a16acca31a4234746819447081e1c5c41a87e5095a28045048a03143a255c4d4889105aa1ea442d4689895a1de4a6e8a2729ad0a363dd88e300fe1384455825505de11b4242843f082a0ecc1468d751b6a1a24666919f1b521de43d0468980fe10fc242825505de22ac130828d08da35d44718db50d12254c3008db10902347c3dd84e1082a0e1c207871702c601b416a82a1054a5dcc40d8da8851b01fc242846d051a18042e48d7c851b238c03f84e104aa1804242828d1bc6288cbb9881d0b6636fa511c41502be01fc240846d180d) (ReplayFast.packedGroup 6 0x1764abe49898a2a01043608eb11312650269dc57f0a2a011c022802f0d82213469d9154931300643b199490aa6262269dc6711f62457483185db035255f22bfc515008e010402286c10afe64a47968fb1323a15a42a9855722aa45748319167202e452c490804d1a42241c86d91ab019e49d488e483f8ec64d9ca9587631a764d9c41f95a28aff145402386c10ec620042c88d4d102e20c441583e707c22184ad1801f003615a44d285390aa616ac2bf4d4d851e1b046ba87029313262428d48678be6568a28ac767051e35346b9870310361af440086c129fe4d4c3b1801f0a8651ac28a88669aeb15a42a985572b91219e1478d4d1ae61c0c40d8867008e010435e86c10ec61d9c40094ff26a635d49b38d7c9aeb1bbc0b98b989ae735d440d801f0d7a1d8c3b388011ae6150ca7f93529ae735cc6ba86bd0d8215746bed4ed13c935d600c8d730aa614726b9c0410d82650228ac51529d616aa6b8d1e30e05219e30f8623003e1d8cb4386151ae221fc00e801b0ece599c2a98693302a05f443393510afd219e311861510ce1d8c3b3987f030205f4ad18cd309760fec10a4d71803e1d8cc8e85592d0d354e89d831d224535462f798149a9b21cc36087631055351e80b915d20c6469c84e4d4590025b1a69fc3f10dde490269dc0190aba146c2bc935e9313207441f898899c314349b24c09823e3024b164707b2da33843838dd09a6b370c0c04d338aca0dcc6814d258f520c84130835b00025de2691c3710e8e0c4c186842d06a53486cb192769a3f02043364d1d90761fe446c88829a3714d47284d1984c60cd4b064d17a07a32bc7aa81ab1f01342eb8080272a4532be6859057195e3e8a685d03d1ef9342602d973e9a0f15d42c74d05896a0e6c27f49879082656c95392208d130efc344918e926f04dcc124605883e04a472081608a43123ccac43a188320e8427b41b18bd218aa0d7d4270a4103b60b4860501da06bc4c38c1d126e06c2681d355015d28c6301923302d228c4079903299ef28ac2e38a4a99d3493460e8f7f030e3daa667c41d105d333612891ba9993104424084f8998f206c15b83fc99631e6415b879e995f067c0d28f58995b00e4191808e995751849854ca98d4e1bbc286802c994f1cec3cc4ca388f60c4a650d6dd226d326e2c5858d2649325e8ab99512201325643087688f83133c0d0961a8d6f15542a991488d671acc3e086b69917301c8e64c3f8a7a30fa63dc34d0ee131d619e876c92af255cc064c7193364e4c00c91e698cf15e428d44f1879a0cd42784c659b8a371c4628d828d2b1a54b1a4c63a7ea54eca4c4c5f867a59c260ec18f183a317c7794c61a3561ccc4a4800d2385317e0cd818f0196420262ed0970a46427262cd0b50a46429261fcc070ed130e619a92ac984b1d0419e9624983b30840cd818f210206140d38c25006e307461c8c3f1879315e9a996f698ab207440d8518987f154c284909f211e0cd462a97b932924ad442688770e62428485187a725060c8461f4c55809a15042f48cd321360d542a780a3122a2424ac38c3f819e422a61cc74113ca564c61e83b5097665249e58e492b29307661081a7031e066c840869301de30e43a08c3d329217ac847887f067a3074bbb4c3d8a4a425a61ccc21031e066c8408c250d26013484f9089101e241ca8b91ab2142033c8e1908a984b066c0c79081017a3fb2611d587235a470a610c18f0352426260fc3192c4d3076b6c937c982321d43b84c0f87ce0f8c10a4c0d8ec6150a604d58f0235301e2f5853927c12fee43a8bf7867a53225fac1cb2bc12fcec72809a97e3104420c829a97db14fc01584b317cf12d41894be38a7e0d445f0cbb30ed92f7e23b831097bb200c2c74bd98e3a1e625e7c6d515a52ece434887b259d2bf6133836b2ce12966a7492aa94af0fc41f182f894a3334c1ce97268cbf197cac142cf896e0852151c2a306fe0b3a513c4d1062e0e42511c73b10551fce39987f2942f0c848db89d513ba46ac48891c30002561a50ad7d523e9283e0de85ef254e519410a489186360b0c4484a09b02a1db2501c1b9318903b641b80ec9403121c27d49598642256486e49f1ae4e0384173474b8e9610d498d49a98a4642fa4d3c0e5008e073c1e6858b0241256618a94ff0e82256418e8319217a334c36095930d8a1af41aa90db084a432c72a9589086a4204ad192cf134a43644d3853926a615f42bc90d713523fdc9e391e513e23c0c29390cd21a927c602c92949353065c9fe81f1122a24b49bd49a7a1b2420486d99490a8643542ac85571fee083c86f91e503e21eb436a8c94934b15542f885428fa71afc3e9876c931315e4ad149858b3e1a624bfc5e10cfe55f24acc74112b1256e4ad8c31186a22dc616495b92b6318c45f8c4c92b722e44688c5092b30c543b549578a82506ca25463b8e82564c4f2940f0d8212ec31d876e92ab1eb416695ec92a7153c1ad888f0f1924ae03486e90a39244e1a794a491c71b84c7948918f5257b240ac6e12a7e1e62407c32725391fce3d294908fdf006428d47e985d65c9a3f2d4f3067a44fa3eec8592af91f4e43487e08783011c1e0423d847a59423e8c41d10591eee25c933e8f6313049cd477f8fe211641df47778ffa5a3238ac49124411b2604c81dc8d631ffcb18469b8ffe105c1ed41398272))))) (q (q (q (ReplayFast.packedGroup 6 0x382c5d98e410e12493c1718bcf15a11c2658a87091611093e379828502d61c043db87ab224234fc6f183af0a1a142412783e508321bbc53e8b149a7f14fc28685370a1234fa127c2851cca05ac29e801f005213fc27c80c517662f847cb8e29199211bc243824f04aa1a4c0c081190a291c060b586f31bc60ebc142850d0a122c4c92786ef07da0f941f8871705c62f3c56a84ff09f22ecc12b8e28875f376c3808d5302d61bcc6f18ddb0e021c1436982850a7e14dc70e87b70dfa39941d78ad7161a49043ce841909f20aac5f0828b05e938760b58ddb0e02208458c4de38a7e14dc70e47059bc61c1458c47018de61c5c6d5841d15aa1c045394ddb8de614fc4158dda9c971bd437d8a7e9bb72f3c6a9c6f70dea2c625e7c4c9050a05ac5e78d529b57108438b4d538de6142c58c8dd1161a1edc70587671cca39a46a94bcf904205aa560c81910764b3a3bfc4010efd1b5629f8bb3067a1dba29ac0f5209113eec568f9f1f2e0c5c7c743af8a12448436a911685a31fec366428586f20ebc14282d11582142428686eb02d60f841f585351a3639bc73c8e911d3613ec2698bce958305ac1d782d10666594c56082850a6e6582560c5090a1a1bac73e8e951b563a72544c02b003e27dc53dd21b05291c6e58c8b130e0b1c1453f42d1850a0ebc29f85370a1254a438d82d11d224f5c41f8e4130211c6e29f882a8e2f14fc908882d0ff61da2168c53723ae0ebc28685090e3602fc14283af06f2143400f85370a121c5c1d983b507c20fac1f685351cde114416886ef09f60e645448ac08e2f14dc29f95290a1a142453d924f0dde0b8c65887170e322a0253dc5370a7e54a43cc8ddb299239048e2471782d6230438b8a7b1c822a0a38dcb191626493c38d8a7e9c8314fc2868537268e20ec9184285875e05ac29f8537050a387674a8e1d2a523a7270ec5091cfa206c6d5c6d50f562c4a142c3af06f214246d5845105090ebe0b583af1c3a624c6d54e1d8a7e0d243b68817103238747058b1f163222e456a4e1d88e6387271fc16b244258b441d8e0a952f14fc285876b152e20ec9254dd19ba22c6c58c88c515a938a67148b011606230457f4e3d94ba2954715c8c114b538a67148b1b119a2c82714c8c711862c626d1ce0b163e22e458c4aaf955e22fc55c43af82d60ebc72b8da2875f031c29f83af102e20647038e5f1ce60c8c1998a97952e2a4445a8a929c3b14fc01583330621382e70588bd119e2c8a6d1c3331b452c9670e88bd11922c9270ecb1f11662c6a707c0711475382e56d88b515ad37660388a3e9ba3374456c88c115ad374646788c9164136ce4678b00849f36cc46088c914b6093c56b4db394ba2c8412788cf15b136beb77860c9b5b065c8474da38a7e00ac2858dac9aa7594c41d95a295bf07aca0e416b9ba22b7c284816b22a12f8629f8be09a7750d411c416b9b5e34ec6d1853f1bb23a8475280cd0176448c80e816b22da1db45d9913b1aa613f4c47416b8a9634ec29f802b06420c341888355084a46bc0b58915214624242198db30121341620c8d049c1314dc2b44db3834244ea6d3c50d0a1621acb4d4d3b9a76369c6d98e0b203936ce284915101762b7a6d3cdb31f6e3a946d190e11d42068c0c4819b1c12456c8519069259e369c2c6969a9c1714248a880570a9636cc7db8da321c234ec29e8029066a442c01c9421283a60648514e099b663edc6d190e10a7e14dc0c2818925b2428a6d2d24b0ed134ee69d80cd1b49378e37e87011501376e29f85370f3a2c541cb8a7d8e2e29f269dcd3b1b5f36cc7db4d3b9b4613f48918dd122760c5429b8dd9099e06846ed80bb1b5e29cc04085690ce2368c27e91232276133c51a8a491b66007c014901d1a76458c34381dd31de175456b4daf9b5e448c89d83151ba237646ed80bb03420e0480e93b7235d376e6d191232276376426781a11b6614dc06885690ce2378c4868ddb128208e40388f329bc753ec7994ddb899e009429b890f121a25944a0838d25b64b8a6d7cdd11b5e448c0668ade9b5f36bc6eccda321c1374628491509b870abc3784dbf88fe0c426dccbdf052910a620c84289b6b2c2c53d8717161936ce0618da495132a24545844915552a262218441151136c600f80290136295410d822714ce2b542378d9f32f936be1bc8da3227613f42678ad49b5b1dac3b6935d249536ae29f834917c136a62e385cd19b136962848da49b4f14342858ea11d4a21aa6d2cadf22a1368e284915101962b7e2928f328ba72b7c573850b0a12174c2dc8a372ab22b726d0c8010d8d05b6008800b235246ac0b64ce187663384baa828680b7017c02d85a89b3f0f9c9304c27b10e110422c8c269b37069c67c4d7d88660cf4a7b4d758d823ec26b9c5630b3e1e4c9464d4d8e76155c3cf4d3b8a8e015c0f580a11a2f50a497141178c4e045c3154c21823a5dbc08c416d83c205b2381c5a72d1616a22bfd4fd22b51456610925120bd0ade4c486ea851f0a3c28a857f0ece34ec472870329fe0ada657cd17195e06840d2819d1eb934ee28a828f0d821d8c3b394ff056e20ac38149898aae20fa15bc2b713c920fe65891ff0f310ade35e86c129da0adc41f91fe8a2b15fc28a8047008a007c01786c10ec6213469d89891a9a382470589a50aaa53a4ad14d4d8ce2155434785432086) (q (ReplayFast.packedGroup 6 0x396c87f8e5f1f1e272454d9109278a23f417f92b722020f0cc749002955b14fc3b4815301ea0af40b5801f004a14246e887fb2d1a2a1651a85d3010601c47934a7182d614fc2868537076658b46e88e0b0ece38fc40c93c4945b05a484742d18a7e0b443b482d1050a39a4732815301ea0af40b5853f0a1a00ac00f8537268e2ecc5168ad115aa29c4878829b244220ec540d3cf154929c613682751c7e2aaa537d83b04de09cc5584a2d850a39947348bb309fa444c29b850d0a7e4d1c168816b1c9a00ac00f841d08222fc453890f08dab14fc015975d06250b461428e691cca093c88e853f0056142c92582d10ece4d72168c2851cca093c88e8e690a16492c284911702a60b442e9cad902d6142c2848dd115aa486446388af15a62b3c56d8511075e2b32168c28505a2431c7348e6502d614fc29e802909fa1db45f1961508de3e5c0c0884b211612e40c484ff14aa1074714828502d614fc29b825709fa5854863835125b23e5c84581891c562972168c509222e032c2928f1882a7054c29f8769049e0a14168911d0d7e054c07a82bd02d6007c01285d301063c646ec88c91c1d174e0b5815309925a346e842d182a6132407a82bd050a05ac00f802509a2135c1688a2d2196174c36a86c10d7e42f41618f031ba25a3404146d59ca21b52516c15302d62c9416880f50716054c15e816b0a7e14f4286801f0a160094014876916361afc465920915fe2b0c126824304a629540be8a671476020c0b480711de50b460b58153099237440b5824f09a244d40a9853f0a1a1db43b4834d05a11c5e0388f2c82a7093c142816b02a63a54748911d1766134489a4153850a05ac53781530766201438b8a2d259e20ec2648da2945b39a42688e728e2f14fc0158413891e5f020a9ca6f01ea104c0a945d39cd2135c72a44df821e2ecc7348df30586397a209c4df057a206c396415381ea0af43918a6f050a05ac29f850d0a6e1c5c5408e73145a444c9a384d721962a140a9859108262f9412985d2950b007c0128082950303d415e872314de0a140b5853f0a1a14dc58a84d11cd243c49a38a71a232142c33f8a7117ba007c28580290a12047c090955904922c042e985b315d929c688c859114e24132537c0f5057a0a140b5853f0a1a007c28585370052205c3fc91bf279e49b41f0872317664d1c2c7811f14de134488c904d21e229c62c483bd155929be15e801f004a020c516410f821e3992516d1131e420b0c87b47238056007c360829a8e2f39942688e6e89bf624c5d94413a0a638c45d940f59502104c3fc881709be14fc286801f0a1614dc01491bf279e49b41f08421145a2ecc9a38a6f0e46163c5388a75023e110407a90528827104c38b850d0a12398454291970e492a160b584df150a368a730c4df150a05ac6d18a810ece1c5c35f853f0a1a00ac2858e41a4120c4226fca8514e62a040b58ad509be34fc70544df950a2a045398ad5082605ac26194c709be2b5c69fc421237d137e28588cd159e195456685b31596200c26f4a8195021c5c0b58a851c823742540ca851cc205aa209ca85082629cc0b5853f00565f3c1898ddb1a7e1c8c53f88cf150134fe0b58a83119229fa391c8170a7e143429b8841268e604a209c7170a7e143401585372f9e0c4c6ed8413102e1c8c72093c51082604a209cddb0a7e00ac1898a850e2e05ac286850b08262b5c552919d24264824a828d3f15aa200c4668acb159e19547354aa59c162b52209c717150a2a940b584131b452a9e45c8b1e8827376c29f802b06262794142816b0a1a142c8ce92092a0a34fc2098803154e2c642e48ae4954f14f446788d307062ad4580911321e2468458a83bd270a4132552cddb0a7e00ac189816b0a6e2a6c7548aa7233a5414551879d119e1c845524ea9917a2a8a752c4c52401390629f87230ed136ae3d795ec97db2c5488984d721952c5626884d3218d2a16142853f00562a1420c8d53162a0cf45f64d3f8a7e14dc3ce871f0ed12fb629f876c962b2a1420c82850a7e00ac5f684f908e612241884a859a7e2a1458a816b14fe22d4b238a809a7f34fc58a8285103212e427c8bb3091253fa69fcb150e2e05ac1f483e1083a2ecc5408a7f116a2a14720872e962b0a140b58a8314fe230445788c715022a1453c841d04ae0f4a38bc16b0e2e2c546d584c9083a10645e7cd3f179e2a0a6d5c16b1ba236ac730ca7f14e623245414b158e2e2c541278285223a3a4474a816b0a7e143400f853700524d1c5d9913509a234fc3d791670f3220ec91093a31d4a29cc5558acb083e398451a4ea5803e00a420c841b14de29d45168e61823e492269fca7f08322b5238bc71702d6093c142911d1d223a545d9913509a214dc286853f268e48447308ad515ae1ebc70588cd22ce20ec5678d3f114a4e8c32a8acb1cd716cc5664e61850a393629f802b1aa75d746a984f88e2f05ac29f87170eda37445f682851c3b0cf427c4de3804a14dc12080ae9bb714fc015833d0619354e2598312962b1434284924f0dde0f9458a8a8302d629fc38b8bcf91822a0258ac6d3049e0a1488e8e911d2a05ac5d98b09226a13443804b098a1a142440d86ef176629f61f291ec8e0314342848ad3249e29ca1d7c6550b49093e379853f10560a140b587010f6e39943798de3075e1434284824f1ba2) (ReplayFast.packedGroup 6 0x3d405b816b07fe2a54463872287ff5b8424e843507fe1ed43aa8f97209a29742198c1c87ff00ac00f8e99223e3ecc9678319220e1b0c14e426f8a7e00ac13740ed816214fc01580ed049609bc128801f0052046429f802b021e0a1429e802907fe09040be40ed816210fc10c853d00521204243846f09122acc52a818115862c6c3f8824104a2095c5338a3b15fe101407643ff94aa14f403d82570c5509560b5801f0052046409082550eee38a2058c53f00560ffc186839f01610ffe1d280b086f714fc29b84b52fe90d2e04f909e85a31d4454740b1899202dc0b5853d003e00a427e82d12c2a1204237848903020dec27f841d0832106c71e8bcf023233a41a583a701621ed486e909f030e4192058c01f0052046451d8ab301e2412481f82c31b6202c477043a7a18e422c0c3904c86f714fc0158be685a314fc01582d109fe12d418642d189fa0b4429f802b021d0b4627e801f0056104420d841d02d614fc5f9853f0056007c014831108e210cc1ff4285803e0dea127c65b242503d6286850901ea093c1d28a7d0dde02dcc758b1324be2954014853d2aa209040be80cb018a47bccc08e4b0e0a2c2c3fd87d0849f14fc0158d5b01ea02dc00f98eb24be2a4404d96091f2e447c194911281eb14fc01598e701e9054e5858757163503d60a980f5016e14f400f8029049e026c14282d109ce0e9c23682e313ee1f4490887fd024218b416c42e385c636d2236c50d0056007c0b286c7079e0a52168c24f02a603d405b853f005663ac168846d02b60c32236c50d0a120f9420c86ef0e350b464fb841d2422127425984fe850b03d414283a714aa1c645204285816e63ac52a424f816e0e94c758a55016e0e94c7580290a7a11bc0c084890902054c07a801f16362acc1278119147633a407895e1209241940b286af1615093e0b58ccb199a2c6425c88ad163d054e05b853d003e00a4276824b0482094412b98eb02fa054c2408489023218ac52a80c500f5054e05b98eb049e295400f809b005214f40be815300f7145403d424f803e14fc015802904de04620a9c53d0a7e00ac315810f88e60c4207ac0b702d614fc29e801f0a6e00a48b28e951d2203d4276824b0482094412b911d02fa4274087809b1f620c84521818f032e418cafb9154821f14f400f80290902122408c862b20c645540c9885114b903d605b916501ea054c1d298eb021e0cec7d8410f821e29520a9c53f003e026c7d8810f14860c84193911d26d64412087d0db1d223a542508189034642748aa84371b4e163496740f58a7e00acc7340b7850a054c23684b5199a02dc127810f1d220b4407a853d003e00a426f84fd2eba497c05e80cb018a090420881191e5a3ec40be8d473202645a26fce911d2a0af400f802517c20d34c8b80831e5911b60a9828508da0a1412780f502a6043c05b8e9105a214fc28685370a12032c3ce8f2d16121bbcc8b876d069a29f205bc10f02a60b4407a824f22ce02dc26f901706b6212c12880cb0e2e28ba425c285016e11b40a944df816e054c1428de308db376c27e40b79096043c0a982d101ea093c142846d09be564c27e9917016e3cb2236c84b02a60a1423680bd09f911b617f8153049e043c16880f5057a007c236926f322e02ec796484b82a612d4127810f1d223a54142853f06ee29f45d98c7489bf14fc015833d062109be2368310821f054c29f826f0ed21afc667810e878733dc527410f8a7e09bc3b486bf0d821db40a982850a16137c08783c324960fd470e43c390960f0a087c15301ea0a141f5810f019613fa425c53f0eda11bc0b58e290a7a212c25c84e984ae13fa26fc53f0eda054c142816b003e14dc01483e907c2106c20892cf0786121c1a884e925b20ffe08c8ce91c790f0e0b58e2904ae13f2137c15301ea0af4142816b003e0f0c54084df04de0fa41f08bb3152e13f427d837b8496026a137c1532c960b4407a828513e62a44559837b04de2a8c72d8e5f07fd27ce0b5838707022a4c54388cd02b61c8e12b8a8c89bf14fc1e1876b01ea0af4540815305a20a1400f80250a6e142420e921913e60e1c1c08723150e4904bae8ccd0106137a4f9c153083a205cb2582d101ea0a145488ab306f609bc5518e5b07fd1c8e0a9841d102e0b4407a828502d60e1c1c087af150e3a6c1ffcbb32eb90f0e0a982850a7e00ac24483c3083a354a1e1c28502a6122453e80f5057a1d9ca4d824f0e9a05ac29f850d0056007c29b85090e4e1c8c3789475096a5d7466483e107fe2fc49a38a7107862c4458588b516190f0e28582750fea1acc88089c911fa0f0c07785892aee27ca538cab3156a22d455c49f395ce2b9445a8aea8e4703d415e87672936054c24482d1050a14fc286801f0a6e00a428484b91076465c66484f90e460f8420d93472746047c538838116162acc51d89f315c929c600f8029023e2a8454c8a2f153a27ce13a853482a727cc19e82d102a629c407a4a818056007cb4849f382a603d416889f314e32a2c1c38ad493e705ac55689f3067258b46e849f3955a0b440a980f5049e1d340b5850d0a121d9c5688ad507021ebc5388a9b04da1acc4e189cb13e62b4c8cb8a80955b0cfc18a82d102a603d415e824f0e9a05ac29f853d0a1a00ac00f85370a122aac2018aad0ece2b4414d8ad504ea1fd435983810f5e))) (q (ReplayFast.packedGroup 6 0x232c14543c3841a05ac1e18b25041a05ac07683c304a2104423882491196232414580f488e300ac00f8a7b0539104607682510a7e11c2128c0f501da0944208962d039e1a6a208c251041a03d407680b702d612042088623100a48bc13744818a7e00ac2504251816205ac1288dd104a2083407a80ed02d6188c2368db315fd11b646988d1163109be1378b0711722c02137c8d1117e2c8a128c26f04a20ffe07680f50c4608340b58d3f07fd10d658f88bf15fd0ffe53f88d314f10f0e40b80f50a1a142c1dfc86b07c246fa128c26f0ff203b407a862304a21aac10680b702d60efc3ec8e5b1106124c53743bf8ff2205c286850b10d64b3c68e8841155e09d487b8441157e22fc564426f877e083407a80ed02d60f0c3108ae9164a09bc23643c382d60ffc58143bf841a05ac46588c901ea03b4592828b95fe09bc310827395e616c45724251841a03d407680b702d60944286862304e65df457d88d1161909ce1e18afb11a62c2a128c20d01ea03b40b58251161e232c4598afb162218841378ae10b622bba128c0b1016e05ac1e18dd0841b02c405b850d04a2083436783c3100e1202106c0b115a2094407a80ed016202dc0b5850915aa083456c8dd10ea24534883828b14e609d41398aab086a2a2a145c0b102d613b42cc420d8a7e1434015850b0c462b3c45d88cd15b62b5c3fc8d1d2412083212ac5c91595094614580b104aa2b4456c80b702d6142456a8dd1118e22bc3a88acf15b645341378acd077e4f3c12843bf8056007c4fb9396851703d407680b10c46189456785c31595095607a80ed016202dc0b582550516188c4008883159e20ec1d7cadb11762b52145c0b102d6007c01285091ba2486c3fd968d150a29ca12ac26d01ea17f407680b1087e0954249848d08f60d041458ad915562aec53987f1106e100c1df88fd14320ebc42f44819596172456b43af816205ac2848ad50f6a174c88b425581da02c429f8255075e11c623b931a875f05ac015801f052a486c6e842558a7e11fc98d40f581da03d429f80b104aa11c456c4255816202dc0b5848104aa05945688c9710a2459456a86f50e1a1c0212ac16b016e120426f83af21ce02c412a83c315a213b4539827504e6139a276c72115aa2b4c46388af0a222b3c56d826f1599139e545848d155512060b5884d016237440b580b7075e439c42680b10a7e00ac56a88c7115e2b3c56d826f159a1204250c48d17bd12060588ad5016e00ac00f825131d60d04544829c84a300ac00f85d30a220a6c3908ad281eb03b40b580b704a2439c07a848d04aa0cd40b580b709be0ebc46588c9109a143428483c3164a2bfc5858ab304de2bcc13a8a7f0942493c24044dfa20e214488044a18e4212062888b12875f14248a68851228d09be2858509075d03d60b588c9016e120412a83c315222c2c137875701ea2aca240c16b016e439c29f802b003e36e40b580b721ce14fc015801f04aa486c5ef829c84ab05ac426825484a314fc12880ed08e302dc4438493005636fa128c251082305ac12ac0b11ba10946076825104aa09242088435891a58b2208c2490822108441787fd15d210d43fe8ae90a1614242384411956e02dc1e18b0f0a161424541827508221ddc5748471aab211b62d88af68823142c20887fd0b1d104651f801f00522ba46048534878714341e1424982d6143400f850b004a0924148921b0ff62adc5418b25163648241c58ac708825a346ec80831e420d0478c42498056007c58793cf156e0a6c21084111606629c5748249086b172c51f42498fea1004136816b0a1614241248ccb05ca1c84aac8b1b162a2c5c57b86890a221ed488b441182d60ffe4698b1a84ab094405b802b003e2a5412a83ff161e0a7414c89f705ca2c6c1c48753223d0ffe015801f24364f3c14a425581da02dc286826f04aa0f0e3fd86ce84df14fc0158bdf2c5909561288b0f152a02dc55b8277220e1d4c58d425181da02dc29f802b110e1fe44408841041b124c18840f5a20e09dc54840ed816202dc0b58a4901da03d452d820d119622fc52e8a5f04831fe441d8880841b083452280f5279e296a106ca4f01ea296c07680b1149202dc00f850b00520eec2008241145604641068a5d110e1fe421f85971102537c525884114be1fdc9298a4727d225a2106c0b1149208340b5424181ea296c0588a4902d65a7c52e820d9192295207ac0b1149203d40b540ed816229240b580ed14b603d64678a5481db02c4524816b01da293c4698a5481db02c452480ed2d3e28ac30f8a4b0a7a142c28497df07ce16a42da8a4c81db05ac29e801f0a1600a452e862d118a296c3bb93cf0ffa04642ca40b18162095c058824b0a7e03b405880f5003e00a4128811908224fdc1eb820d09664dac27c420d882203b405880cf0da903d607680b70a7a142c07a88870c52043e401859481eb05ac714820d0162094407a8aff15ca171c51d40f5805214f4058824102fa05ac062810e81db02c405b816b0a7a00a427680ed01ea1204243846f0912060412a824104a2095c714862b041a0f0c1378ac7160629ac5188ae884df481ccb887b522ad083629e87fd0419043e29e862b00f629744638a4e81eb14fc01598e504de02c400f802901ea094408c40f58a7e00ac08780f4850b38c443540f584de02c414280ed09da) (q (ReplayFast.packedGroup 6 0x128c223842689030aacc6c42d1961e2b44586965f1561054e0a98a9505a22a420a9c1530eaa1d4c5874471881a1f9a236ca1b1045115e7cf88591f59112e257993e888b1504a5941918652064221ac219208105b60c4816c882b1d046be44118e7e32521ffc1c90d290f6628589a487af0cdc31d42a388120a8a1e9c1df07b10f0e1a496288227206408943bf88ba35521d7c8bd31ad0d1e2a39448868717a4a414169806e05a211ec41b04790cee20e83d2851715e432f42858aba24aa137c4b92ec10956479987684a3157497d424f806624ca124c67730d908fe19e980a841b1574be541fd836e344a0c8c0372f59063ebf7934c82d71a8cab14155836e05520b4c3292f5d043e2a6873881ef061c97440f5834a277a079c31727f503c62868509328903b60c08150816f07c484040b38b7a2bda058c16b01ea02cc59280b301ea02c40b58adb15b222bc56a40b381ea02c40b580b303fa09441d740b3821e03cc40b850d0a160efc0c7810f0c3e03ccb4f87f901ee05a40768185016202dc0b5853d0052220c4208181032203c405991be81e3414c818818b207d02ce0c280290a7a06045bb80f117da02cc9344191841a30747cf81911ed508368299031032a3d6a0fec0f5016205ac1288ace831f1a4c08740f1830a00a429e817d16ee0a2c1e18aa901e228ca087c0f30ff203dc0b480ed030a02c405b853f0a6e221c44092d91082125419d807a81ef05a407980ed030a007c01480f681eb05a407980ed030a007c01480f501ef04843bb811881eb02c408780f715562b6407980ed030a02dc0b5850d0a160834873849924121ff4565860701e9043e07980ed030a02dc29e87f910762b0444083e12fbd03de07980ed030a02dc0b5853d003e00a40b4818f0eee18b409080f7119207f48ab860715c903de0768185003e05a401480f3031e1ddc090853d0c5a2adc574845701ee414c82f86031606043c208418f831e03b40c280f302d2007c0148119041a02dc0b588c903fa419455980f11475083629e850b0c5a1ff42ca41fd82d62144076845f02d2061405880b7268a10d424f82d921ae0d1c26b9206831f03b40c28169003e00a408c80b1147e2adc11380f108ae414c81f8499242607f491a841082d34f3c079c0b102d603cc6e8410f8a7a00a40c0824f02f903ce058816b01e6043c1d988051582382c0b48aa70766201456080ed030a02c405b816b003e2b6c45b8acf031e026c2478887289e187c51a85cd1595063e058816b076620145608adb116e2b3c01480ed030a14f405b83ff0302142c284807b19d2063c30f868b146a2b2c2d285b5159905a605b83ff01da02c40b581690492221a0b4c3b3100a2b0401481850a7a060429f802b003e095456d8abb116e2b3c30f811b041a1054567818507ae4b040b482531ed23dfc0c58f6a82d3423c7cf81690312298c11f90ca84ab0ecc4028ac10052061429e8181003e22e41378ac90c3e111408d84150492423c1e183d7068629b2087c0ed030a02c40b5801f00521424087812102324afc12a861f050a23444678afe850b2b342dc8ace84ab03b40c2801f005204840bfc8030a16163a087c0b1021e2aac0bf859104a905fe0b580b7016203b4142817f15490a160c2853d1d2e43047188e4515aa061c3da8d1a82ff20ec40c81850a7a1434285802910d64b3c4018acb0c5203dc8d0905302fa112c8ce8aba821f05ac28588b9119e043c0bf8284886b03b40c2853d005210440c081fd24250a1605b888701da061400f8285016e221c07681850a7a00a4a784411830a007c142d5e500f505fe076818502d614f4314817f050a414c2698457088a40fc55c8aa90d16484a142c1850a7a00a414291a102fa467414583c3155203dc55e43c3888a28b2145ca6101ee29920bfc53d030a18a4286850b005221f40bf828510324684904886b02fa3914533816915850a1657580f7157105fe286850b1c6a0a12079c0ed030a02c40b5850d003e142c0148ad7051605fc30f8ae701e62ad4090845701ee38d4718841081e705ac07680b115ae0a2c30f8ae7030a02dc29e850d0a1600a41d983ff03022b1422283c3031e28f40798e35082321ac829418f900a0ecc0c2850d0a161054a2783db10d657847248e35031e381a1e1c185003e00a41e1811a87ff2014420847911050f0e20a88050516061429e802903022b14222824907ae423c0b48a69068708fc5f690cb06860b4e0c48f9e849314fc015820c82ff142c5ee80b7110e05ac07680b115ae0a2c0c2853d003e00a458c8e0b29be4684402817d024205fc03d847d01350836247831082ff2b9c0c2801f00522ad409080f720be061429e802903022b14818817f02d2090c53440f581ee417a076c0b102d603b407a820d04923744311828b02d602c407680f5041a09246e888cf11a2188c57f428b88da2c02124c3c3041a03d407680b702d609243118d1d04a310d446988bd160d0926145825104da083407680b702d61434015801f0a120ffc238829b04921fec90c88c90d8e5a345898ab3147629fc37982a5080211643f8807105a50ffe0b5820d164a0f0c12880f501da14fc286850b0ffe1ac490481c72f622fb2145c3c3041a05ac29f850d0056142c15e83ff164a0a2cc8f87ff1c810a2e0b5820d057a0ffc592825101ea03b423882491192) (ReplayFast.packedGroup 6 0x1a521b0c8fd06c1299678686af1e5d298e2128f1c94c3098c34a4a5f90e665fc6314a5d8bb2150a52dc5f30a8529662b1985c878301841e04a55869a30420bfc5df02fd293e0d295e28a7f159439d95290a7d2936a9d8704948f17bc5234a4b8bde1c12524c741067a5ff2523c1c3082929162f787528e8b15842f492990e321d140e68c9b294d290e39d93b89483205c390924105bd28fe2f48752947b1d1c38c4a3b8b1616349774a39899e03da51bc4cf2ea128d6499912309a6444a519c3e5056128c62f485630a85255e3b28956945f0cc421995ba945b1ce48994a2ba1124b1c87b4a1b8e8e24c62b08717126128660089832854710248da82a29413216495449f3a4ea0d6ca4349df8d5626963a091c89267133c9a149318ac254a48e38542925706940c68ef091fb158438b48eb86625f4a46ec1df06aa4e02462c71b0bf521f69a98752803f007c670485f803e342242ec01f1819216e00f8caa9097007c62b4605803e181241bc01f14b1208e00f96868fff007c9cc47b1803e1ec2158c01f056104e600f81388fef007ccab4129803e04a2143c01f050d1f9e00f91cc8a2f007c28b47d1803e50623cbc01f28a5196600f86588783007c1e04779803e4f823abc01f0f2d041600f81048ea7007c95a4739803e5052391c01f25011c6e00f94e88e33007ca624717803e5182386c01f23811c2600f936e8e0b007c8e84543803e150a085c01f021500b600f802c8e03065c84046a98bea6084950453f803e1cec8e6853f180e1f2436e91150d511bfe00f98988dfb17c492546f7898249541bb46c99e1e0c42363c9af124a03f234ac74114111a260a4903e8cbf12e446e94c68c7706b4865460380623dfa2e9c1ad26ad14fe00f873b0aca322c9e245378f9617ea03cc14f00f114560d996628a1b1d04189439785560e5c179450b83e2153c0cb941c844b08946358c7707023202112c22518d20e0c636422586fe0e2c63c422384460894110821d166d1426403931689db178450944e7839a52942f780fe89bf22ac34c44d989a6062c616444b8222444a07fc01f01c6010c0be9465042a4db49cc40fd81fe000c07e43a580ae152c498800328410e8e607982904290e8645591be86f7007c15982b900590b8e00f933f3226229214dc18905350b6e00f85550d0e150c978929928d10a6e9db937680bb017415d4289886606d4139d5610625092e330933e8427100426f417f88b21b1a0a9c30d19a64f9a078c7b3267502ce12586c88163068c56f401f803e142c28480b1016655640788ae70baa28da078c5c90c0502ce05985c90b622bd2059cae70b7a2b72058ce09003e02c447588df11ca054c139817f15d22b2c5758add094e20d405980f109b229d4379838b016222ac2868509089664f48ca8a9c81672bac29f85370a121e640598ae282ff02c4455853f0a6e14242d885cb15ee2be45668a39106a129c0bf879915e21bfc3bc9943229e0e2c2928a7701023cc20bfcaf9094e02c4455850d0a1203c426c8a770de60e2c225993d232a2a7a0a9c0b11c12142c284868d0b4900a62ce83a4803f00a400f40b38a221de48a7402b90ba54bcb274029816214dcb51401f8a7e142c284817f09da163c60d85910ba65fec3b487fd0536007c012d8a52299007e273850d0a1614240a9802b003e02cc01283e708320ba42d4924f005102ce0a9853f0ed2142c28483f707e20b6c15785a9074200a6171828901650096273815307460be439280250d29007e2738153005609b400f850b005214249fb95590166197c101d1470a4a3ca2012c1530a7e1da4012837b074100960a9809909ce0e8c058850d0a16009429b850911ea23bc12691971132034405785a50406076421f8213016500ae1d1853f0ed202c4286802b003e00a428482f70e4a0abc179862108324fdc34488ee89cf1424a8d872f32810a6e285858f0ffa14fc0bf84ed0ed2174c015801f004a142427380830536546c3979559220a459428a8b0d0b7a2bba273c50b0b1e1ff40bf84ed0ba6164460d8581003e00a404093f70a7e1da4058850d0056142c29b85090ad2032c06680c301761a342d286f7249e139c178863b06f60e84c7284f68c771424286924f05e2139c04080b1004a00a447791970c76226c09d919e8def1c9437c901721b645747d8946322a90e9602b95c684270bcc13682128743092c00f83a5090e02641d092f28d93121c364453587ce4bf2171c50d0a1214d492782e28deb06740c590348dab40b4889819920a11b3e24495508d8f1fc43bf952f10b51a8e0df98808d3749a4b2846958e5e139c392468b85be1cba344d19719464632059c0b31641197e42c82128c7714fc01580bb289a083a310c0812bbd180e2e58a3c89db142cbab44d98a1a142427686ea8947128c26c45d38a16202c2c7453d8242054228ac51504ea2acc3a88ab68a2b2a0c3a88a7e89db14fc00f80250a6e00a42848cb119521e62109c0b11156143428485150ea22c3455882130de6493c27645158a1a14245598b1904261bcc9278514895f128c93542d1a26e43bca9a8f9c851309b40a98289095e1d44168453589da2c6428ac4ed16261bdc58544af96262b5458c8b0b095e2aca276c7090dea1bf458644e78a1a14246e144df88b2593a257c6f72cbd128625d9592893f0aacb594427906e)))) (q (q (ReplayFast.packedGroup 6 0x51bcb058789054a566c02984b107bd336eae5851699b300dcc924483923a120a669c5c30c1d20b6447867911563724ba7923b105911e64028478905b20b45ee4bcf979e373c6c34c6998aa3aaa0c9c19318d23d820c9cc1d1f8e064c7bb4ccf8bce078cb55893c9143654c45088450a8533260a297049957077c9538bfe99530cf469c4ca3904630fa513ccad23b2289a64dcdc92e9e360a63cc33d0e8231e4c0f4c95a81229f253fc33314fd303642a8c0c991732b48ea8a6e98f72e1c0388cc098f306d420a4c77aa8a2b5eb0b9502882b2b5c20a4c6d9976634c67746439b9232443218db695672acc2a145cd9676316c2e68c3a917334dc45c8d0e88bb373422e8c6d11a222fc6ef4c6d88ba37346c888b71b1931ae0da981a88f3210423c888498d341cc0cb903698cb15042f685eb2b461da2631c74106721db2630c4a12ffd20b645388a107c61f1c4164c57a1d65dfa556c53931f51eee2a087ba94c3598455649f1b10a27c2257c33914c10b6e2f482da888f111c2574c4d83125cba54bca9721a515f61da857c8b33478c2cc45a18a82168209dc067027522ee46388ba979f23245e74b1990322c62555c6c11555142640e85088d9315043644c139cea304a4c3c479130d127ec13903c87370e6c24f4a918d7a2a4200fc809003d1f4e35c87d2984f65fc96f4c19810e31822ffc0470bfd0ade34f82b68f830c743e04c159156439a609d5db1a6530463eb8d7294a30cc45284987900a261a4a9c7af12a5120e04384828f2714ec3c947ff8f9616a210bc7ff042d0ba69e791bf05d20a5a606c1ad2af9302e3e487d51109212626b809e8afb21242be87e0980f189c08b962e97ff2fcc80a90d903c2426a5f9c0b71fee078c7f643859b0634a41c28cd690cf17c4433459993ee166414b4be1918e2f825f8c4732b252f9e99b88b1118633ca56ac9f7243649ba469cbe711a6316c4688c2e91a7234c56a4be7989a312c4678c2c97cb37246e388b31b05168642496da8277168409d4bd780365c8a406c83310190efe1df913a962f14d4c114441888235b46af844d1b1d2a6e1428b168e171c2c5eb41ab99c62a6c7af81ab1f852f8e598930f18612f8646688d31b252f7e2ae8b1b2e392f365e68c2f17b60dfc6054bcd979a0e0c1c08bd0979b2f341c58bfe97bb31945ee8dcb119e361a5eec8c9118e23046c248bb91a622ec6cb4bcf915e231c6c44bb3984e304c60c844718292c9699b8dd319b12c8e26282e29643038cb6a818094ef29dc9dd88ee963f36343878d8a8883355c6b584411af52c6e26284c10f3d066689d8b1b03323f2258dc1ad032a42ba58cc803241d118e38d923088bb37348fe8dc51172360a0ccc1991ef111265938bbb0b9a2f121dfd0751ec606ac7e443af963233fc1df8d61089235ba156d8d5055a47ec1d788c11b29115658d845d1ace11546c3445d88c611746ae4b1b99fa34ac22c8d0c963313246ac8cfe962f5b2ca13927a962b21ec3f04b0b961632da589c0430372026a588c52922092c3e26294c6961b069c9de4b0b99b622cc66e40f590aa03d426981df30b6119a584d56d01212c1e02680b096070ef42c4814703dd09c648689b11282241c4bd81a303d6153c13896e6960324fc49e892d2356544257fc1eb034a4b8cb37893c95f70024a0e4af9807e2ad253aca7507192bde0f592e295eb1a040a384dc95e713f46374af1899e420a27bc3e509ed00f601e86a295df16bcb5742718b5e09c2576d33901252bae1e382f494c70d545314ae995ce43cc18e90f895cf0c8c18c9112829b011c1e681c5029a5482572c1ad19f247549c74ae3ad9a2abc452883e95c3161c2c189788c5b59942d285eb0c592b7e3fb82f495bb17840cb950c95b70eeca194ad98bde1f9a56bc5f930010256022989d012a01dc3914ad5919a30c2569c3b907660fbc1f0988295a30d44b124a67867e503400e8a66816f07ac05b4acfac2e191a3ddc5390f761e7a566d79718392b2e8df83e3298d2b2609c85aa958f0074a064ac589ae1a0c11a4ac388fe3512560c4d70d06360a55fc4d725b92af60d1990e88d70eec2354ab9ad9a2ae22cbc803274659ac2cb4abb8af2150a55ccc9f0bf61f2c36640e581ca038c2fd4ab79076236c4424ab581c600b2559c71b0a6f14dc442470799be1c1a558c3e107da0be4bf64aaf87e247fc9204aad9dbe06b47714aab869a4712554c3290642444a24ec1971de510c643587e107fa10c424e426586820992553c37b0de12a9636192ee954745540d691349543077c0f092a7213d2a660d08a98953f068c0cd9072953b069c60e928f226d2a6e91e81a92f6d2a660cd905a952f068c0d09144952b21fc63d49f1934e5b5c21b97308f630f3402382630e8e0cd498d8d192b6656bc216836d0f624d6c4f88129027204ea549c855226d296e2f097648e7f1cfc52d4a918e7a5d2a547c5870b0626da546c5790b492a263a08a8895174904171879895130cf4acc4a8783be5eaa1bac4c506e92a162f6854295070ccca644a818ffe08524c8c99122cd29fe526968494fb0ef40d380fc94f75e4c4e04a7981c6047a53bc86111dd29d615e838b2ba6020a539d84d030529c60ef938494df06b4c074a6d8e8e27ea46ec0572356267405188dd28ed29ae075818294d3002497b4a2da58e28b2533c7412c4a) (q (ReplayFast.packedGroup 6 0x2402651c95721ae0314651503b8a4a451a651cfad12af40ec8388f7f210a030c8488043039a2b4c4ab90a51fed255e2a98c5512ae15a46519948a14b4244a528337214920de3439341106e06c2852c0c70186421c86350918aa65a8c06180c72cce431c3b988a102ba3c0c870903f21b205243d79844a10f42f4781889121b942167bf80c320f9420e9a081b1100632f4752507db0824352838c0c520e141d60659058a0e3032c34985c520b33b1482bc5251f5541462928fbaa08f13443d783909d4b3a94333504586b61cccbe150438a46451a81dd03b1efe030c7e850418a523c0a81ed6bb0a2d40ee0629039819640d67d885291d8940ce33c8ad6929709841c7800b1296257a817d3410b160b6a816c55b0bd2150a7e9d1550a523ca27e8cf031f9314a486d4ea59d4a19927e2c5e91f8715543824a558d8229527d2d11920be28dc898447788ee318414a4f9dab962be2271c1df03c24a9c844436384ce0d8a1d4c4e306ca0ea24d3c1e1283910c61e689a7039e10c26abc5ef1f390d8e37183630575252e4a58d569f471624c254325aa620c927cec1c10c5509960e782649f37453c02b901a9f33400ca9e900e95c32b845104ee583c25e3a001c1e100051b1e2c483bd028e1b1a220d6b9088137ee7cc8fa106b6581a6fcd8ab2d4e56d24e8c6cb27fe2742524c20b06de4a3243ccdfb1dae37e47208ee48c8346ac32046dba48e580a093c1270db51dbe2fa85428247098c19c874114921dbc43c81229f2b052c0a490469bb31b846ec4d599ab24f927c8d0cb062e42f27c5c57905013c1eb02855d0e8e1d4c13183372d821b225c7c6e10aba2e3c9c94f05867e1d04011806906225044b38410b85fa042a780d59313ca1c1425d93ca9deb25a4b2c4813a6fe08ba3c6c81110261e323bac97b0ee9216e437885a8eeb176c3ba9450816f02dc7838ef703c23b5a495c92b1e4a3c140c58ef4925766244958f009f1306547794f858b163e0e2c6885a9f0315842cf86e125c93df62a185eb0b2a1f2440393c492af07344ab94a49ef7564ccb0847f1d991bf639f89a50dfa1c127bcc18503a228d411c43cb84c61d2c19a83cb2bf93dbe3a581fb134e5be27b4c4fd146a2e027b1d4e11e193d7e0aa8ef29ebb0784a15945a9eb3062ca394f5390e63b3278ecc771ed5325694e814519293c3e1fb9734903b0c9c19490fc82634a3cb0183650261147e40e851e826304c410a4ef18296052481d4ee38f92488a767d2470b4e17dc0be47a3a35625ec051864506aa1e8a6c4c909125a5ceca4f474f8e9e3aa205bc0b71b113b363a098109d7b0c8c0014ebb889e1d945d947d58faa4e4275ac3291c95174e19485d29d635c4449496788d8f067c36398489d5f17d43824eab83be46c2754c5db32110f2e1e587e09ceb53848014e6fab121504a794a89867a1d04b144497b1260cf43a08a8908660c44013826704d60ddcb5983f507c61304bd5887b092e1dba4eec7a9317e0d6c4ee8967264139ae2ad99689a2f069433b8d1693e71ea44f94e618bea631a68bc1eb1a2e6572241c5030bb6120a726c55b0e2d392e27a85330ba5391642c890f121a276c4d89889267939060298db49c7f05548454e3d863a0c8489b41a7877a069c07c4e2b858a5222714c32100a6023a70ed2c3226e0c847d04e0fa7ee341c08d4ad795ae4ff2029c90f00a6241a705c86710b9382618e93350121378e8ec94069a670c7401b81a72c412e5e5cb85bf1a65376ea63845c848b0db461c41fd866a07242f7976d086631acac481fd0e920914a344afba7761da2250c4a12c3123ce47998788007065c67d800315f5110647888f5233a58ac2204d6f808235ba6ecc7470f31117e1ad87a9063a245448d89d712ca544c22f83909ba7140c24148dd8a9623726e8c7472a964af26e7c0392c9934be4398c6527e931166228d2f226131160d68c449b5b36b48988195213136b60d68dac9b9b47641c6449b8932126c1a683da9b974b140484dc5837a35aa6e1d113258e422a008c327002233ea1ffc53907fd147e40d851e9993133c6644dbf834244ba6ddd12f034e4172029c96513ce46ac0294db986e65d8c4e04db58642523a6d9c0911b4636c60c48f69211d369e808912f1b26425a6d1cf7f1ed2432a6cbc31b06423e3a6cac0e32f0a27c2540ca81254d364eab389071f15362676781e31d9936162ae86e11afb1d1c5454d7b816e02826b9c67b1ad92a062f78047037a51945404d6d8a9e179c0c58d6c9adf0bacc8c4d6d96025c7a6b5d1f728ca5cdc10a4d6787de0fb403587229ac353f48324d5d8002470a1efc5192a4a0f7a241c48324e915ee2bc857b030119063208c189a7f1ecc69f4d5b8a9e2c1e0188b0680571fc40154641a4b61904a374d5987ca0dda6abc2c50d5e63f26aacb9b0baa37126a9d55d2ed24a326a3c0210241351651b8037277a24fa687d2471a1e04822e9c1ad2b4e174a69fc6af2a8d34ce2de8ba49a5707ac9e64b2f833a2cba689c5db1579343e65a81189a1b077c1444d098e4a370c3974cff806255fa67ec19d2bb133e6607965099ef585cb5740118022468a5cbcb970baa36ea671d15d0d5e440a670c1e12e3d337e19082c5297d212e2c6858b1095337618f913287bf491cbb542a58e3e6462029c3210f521ccc1ad8551142e34948e1925b24ea) (ReplayFast.packedGroup 6 0x1c142f78bfe94532c3448a494b9d1e38a48b244f7819642f2271cf6d2209112e29190d487bb0ca404941119946124410c80c3022207042f783dd09ce1b642aa8687253228a21eec0c70432057422583dd02963f5c271904c87bb031c10c815d08964b1c10c815d03820f747708b2f1e41138e96381c107ba2cbc889444b8bde3dd4225804d21e20d6c9c4891b1232279c4a0852521fe154cca496a30e62442c26b87af0d0a4d843c582371d92440a225cf7503821dcc7848edb06b64b1c78482191e16133c0ce8b31165a5acc25a84f68223030c2a882191db2010c0e680c715a6138c088814b1fae3ee44a5844a9f73031c845494b8296062ca398f5d0a4a1a1435b96a3224504460618ed90086252c088835b294a0c542a88ef31e4207842679613326e1ea4797494b818e3c62271d4a5062a031c2a88fb9029643c41ad93891f7e43dc271891b2cd625944f391070f525ad492d961322162234264894a9f73031c0e6804302223c2477781e128de24644a08f0b1f725c7c09e867b2f160b6c7884ed98aa2031c76c8fcb208a052c7eb904d0432422c1d38eeca08b08640ae8f191dc20d6c0e88773028e3bcc816c21903c2061c59386f716593f2e2a88f0d211241247d0c1871dd93b660638fcb1db2052c7eb8fa122253f5e01a804d05864f527d0d04d0aa206748458eed82963e842974ed99e423b640a38f191dd33e347794ed99dba3b641ad8317099e062c774809f0d0a1d0419f93e31dd93f2e7ba90f121ee3efe7c690889f733c2c7848f8d1ddd0f761ee880510165c1a7d0c5c31eb93e4e0ce94729dd3133c1ad855103c23e34b09814b028e1ea47744f758296051c76d4b2f828e2cba66dc4cf06b63e342e8809e920324047ba901719b63dd606180c71eea5814796911d226a052c7c6971321393e3626781e103163e4a7bac0c32e26031cb028f8d281e06140e68f750a523bcc7908ee103c2133c0a38f929f1b58140638f750aa20d6c3d685291de63c847c68f2e9f274c8ca374f8d863e0784c664de58cf65cba480c901202e336e0618f1c9203031c0618cdb220a44744808f2c99b70bdc6f28cdb1eea148c162852904323c9c2a999372d761c140ae8ee11e5617bc0a381eb041e2d0a6f2ccdb1eea09846f24f758a523c627b8c523222d3db629190fe9ecf07accae94292bb13c762948ed49bcb14a47974cdb8a523c32326d50b19b64a22248cfad194619342488de51bcf08640684de59bca0d146f382e50d824f44a8f4de59bca3d3a765cf971f663ebc8228fb69d932234763c1df2be137966f28553092208643b996672d4615a4762867102963ecc7d78fb70f4e31dc4478f6b0f1264c40ae4dfb87ee1bb4a924de7892240d26f2d05909233d3c6f296930922542cb3396f48923379417580411bce0d6c7d987330f5212447d7995d123624644b289e713764c849b08fab068e3edc7cf8f6b11071a44aff44918ee61554b5186870aaa17a413187170a86111409c85a924ae1f2ca20934111061244249926e9bcf03347cb4de580821dcca9c88a7aa16229c9444d5183d63792453c6cb2cce145a326cca30c9a08640688f4f1bf6086482c8553114e599c2b496a30ce23544c988faf1e3a3eda6f2c1e11ee135460a582190ee605747d78fb71eb65a0c0f59473111e24640ce878912823e7c11b88a110fe23245d748a79bf641642a98de51bce29fc82c96bb0aa608646a88f531d923b1c3b98ecb0f56208444787892aae332c4538dde9aa3154c09e81471d860ccc9eb8c251d9a1d04382816b1aa137ee7a790590aa615a433896a32cce3b140a58faf2d0607ac48d89191f663edc4f389410e6631dc3d39361046e3dac1aa84d32b863e7a49ac1470f1322845d4464d994603347a789350f12599c3268ad78aa6542c9448c5531a23d9a326c7891f2e599c32696a30ad219c456b8d4b8f5e3eda56bcf8f06b6352c7dc8fbf32ba2b5c48d8f6d12ca291c6fd464dacce14e429d864d0f5e3edcb33869110e64ee4313862b2cca06147d781eb32ba19ec48c8941046a08c4264838b11ea1b442df8cd08c9b3e3c1ad85510ee619346a58fb91f7e19ec44785672c7d352e1ad91af123624644b289bb2c0e352c0f5983d1f6d352e61291328c9b14ec10c869110e64f8c18a864d1f7207ac33d8c912c26352c37b84cf2f2e3e82326d1af138e246426489bb11e222347d781eb0cf619327b3c6df1c1b1d04382953b27891e2649a8f97210a0d6c2a885532a164a24b518c550da61b7c7b38f8d1fae1ebc3c48fcb32ba51744a947898aa238341ad8687205a167ca3487310f12517c4f48f7512ce070cb0391369f1b1ccc18d87a90f1227a44b396b51f6d3d9e1ad85511f261ccc3d487891ece27a44b3891d264251bc9768f8ca10b3e5c7c78fb31f561ea418d873306b6015c4f989c70f16132426b888d1f3e3edc4a5c8772fc524d649a8f4e84c30b143d6831b1296000413049358ee663b48428935007e54e481ec5532a164a24ae5903c926b15447d585532a16166cb5d87051f5e17bc33d8934a10b63b43b98fab0aa64a2402f95cb0da642147d88af91f2e1eb4848cfb321223daa7b3cf931ece4246399945ea10b3ec47cb8f8f30623ecc4a5c2c506b61eb418d894aa0e317bc6e241b18d0e06c249acf5b1f5e24d47b54901809a4e240a580350586))) (q (ReplayFast.packedGroup 6 0x3d60d280f48fa71f4c3b548d78f5e235a60cc55118310ba61749642961b1d3458685231d26418c01b894a961b39ec73b8e4120b927e634785c492ef07eccb0448389064e24294891512124b4c586448392ee3d0c79c8f4709063cf24bbc35b0aa2021c29187ad1e6e3cd479d89f90bb6285c69280070df625da604caa925392a7638d8880825304a4035429985324ecc14e4a27a9fa45720d3c551034e13dc5138c8b18f2435c85e8a9d1d9243646f580d10b8a1a6494486df2a16491cc68859b0aa63154a7e86730bb6431c81f94070e822a2401f89073292432c4bd857915ca191414085a705da16044468535181229da6f5d0d51bd6431a764ca9d18f2069c27b8a27191642f401c90d706f2346c86c80cd20fa154c62a85c50d323c0c026850b21021d0419999490bee0a0254ecc7909ee42f401c8a9d034e13dc5138c7921ae154485e90d90ce6176c01c80cd21ba0c9c77f8f03009a0a342e9850b06aa3b248654eff864e60fc81f4a2fb09e150451748eb857a23aa4e8c74127ae0ccc4e84eef8896436a764d7e12101289e27b81a7191631e476490bd1dde1554b628e551ca2431c870835b0f5e1d0438b8a2707b2150c865924b067a52aa777c3791a3639546d54ec9a17a435c86e80390aaa41bcabc90e09cbb09d4c2c96d09b5715549eb87410e2e0f649254c8b89ee3f4427b8c79217a033486d98f7218d31e67bf84f7834e033c6fe8eef1d9236ac1ad8551019613dc01c8319280e0a3448389f71e5637cc6f791ab302e49d47798f2718f21714790869719163cca27bc5511e1a440c72f8e5b009a00c4146850b09ee62b463c908892a71b4c4a94daba2020c640658e5d1e521a5c1618dab22b53b267c780cb092215447628faf27123f5c2ed8673123216fc82c89bb0aa615a432286971d913bbe0d380cf1bfa346c7cb9119019643c401c8f191cd2446c026850b2116149488b85531dde447c2b48c790d2e444c64591229ddf00e483791231db71a5c2b44ed9a2aa63dc8804ec9911e3eda66accd5212a3312763d24b0ed539762e282029bfb1a3cc944103920e040c8a54df5965e3c62656cf2b0a4a4522655c52520b908fe11f93d694bf440ca7e904892af255c4d4c52922a9255e79e85231e69100e02680730b96174430840fb90b2296c2f08cd281ab052404681ef120e242c8d58903124a4ac403980fb06ba0d7c20180d5247d10aea1d842a834f069c4d48a5f195a255c03680d092af069c4d48cad14be255c85e8f03218e00e401f8319153a599c6fa8915195651ba6fad0bd007224240498185184a368c2f780e3254e519460782152e1e4fba656ca5f12ae15446fa90bd1bfa241c40790dd184a32b48654dfda3564b840ef92a71bef599c5ff4df5819a3c0c52fc957038e1a4c0678df51bee17146fe86930b8a396418c82c32bda14943d78e7914be454272cc6930b8a380629291169bfb149487f4df792ae033c6fa8693038e37dc4ab85511bfa224429285c5229937f668d911f101e241c8d592e103be4a9c81795409bef00c427b4df581961a4c78685c51e323c9c6f5d91124e9307601c89f693f33c6c79d8df71bea38a24fbcf191bda37c47148f2e9353069c4ab89f7183a436c29489f913522cb401f87730a46229c86a49a993f21dcc77f89a91bd300fc81e49f9b29627e401c8a9c983b436c2948bcb819a3c0a4fbc9570d26033c4fb85c502592cbe294911c93ef2cbc4fb80cb165b3c6459685531e5a0c641ad8551058a1eb4a448fc50e0a3cac2f781f11de52cb65968f2c965f27dc01c80cb1e322cbc7008dfd1c523d1a597c2611e5d2cb62918f26959b3dc488e49f781963c32220c9f72cee04720d3c441034e3b84292903f20ba21e634985c4834f255c0d3887902922b347eb90c7165a447c7e287412236469c292908b32be445a596c1491fae1544193880f121e241c29289db2356445c970855303be5a8c89181692886444c42681c9251e48d4aa04acda17a1a4c29285690aa643fa43cc957034e1104068982f1e1a1a4c78c88791e5e2b342e28f26959b0c6493a89151212366c0498acd1e4121e6ac3890f120e279c8d5855124b61904a37888d1d8e21e23bdc77b0a25069e22080cf02ba40fc4ab8f03029242f40d390cb184a0cc486e832716d241f43d385532d4643820d3c1490646366c487890b12a224940d3907d0d56154c9eb96a321ba05a48704a198f4e1e264478788834f28640d34ad7909a510a220c441019640fa220c9570882033406590bd15ce599c8638ad721aa49d448a89091b3630948654ae7806e2a7686390dd1ca6393c71449f9a176285c86144f79cba39648788e29220d110627b8b2d088244148318f2d02923f5c88e4441965a13dc4ab84410a523b6cc7b8edc888314a44ab84f7165a2a742208f0305ee1a4c4fc81c92f2e307478c82c506320cf45e549f98a4617145738f1b1e460d6c3d682c523b6366a220cf091dfe0d6c3d6869308825a64bcb8f11183a27e477744418d263c2c69984c909a23c5c4398440953b14a401b8551165e1fcc78f835b0f5a0b1418c9489071e077c4af8a9d27792cbe7848f131bd637a47144b2d965a13dc29480cf1e052cb606790da961b14948bb41a78072069a27bc0cd09ee032c86d89570aa2431c1ad87ad0a460b144ac826121aa522486e85531f8a) (q (ReplayFast.packedGroup 6 0x2a94ac447178ee65a8cb3390e11432436227bc06d20f913ce294832b80d62f2a034c0c700d10b762fb85f92b4652aa034c32b05ba0274248855102961a044168f6b00d20b547038e0500da1d049eb86b90d7e5b54ca4905888af1a040a5804d0b12067cb8b8611099226ac4d791ab1206028cbfc827a85bb031c16e4069818e3ecc034809d09220cac2a88e0505ba052c340882d1c0e3dac27b82e508ae134404e84910d02052c03585fd00da0574c6f82d90b222e345c594730f4e1c5a22bd05706550b760358f7e82ab14a47b9412982522ad2034cfb30aa20cac04e8491034e052c340882d02aa01b403590591ed6154c071806903760cc4a7984332b8205ec1b2828b2326019c28d40698656027424881a700da41642a9855102961a044168f6b1c0e381427b81550bfa01ac7cf81a528e63ebc2fa990308ae1a3441881df0cce168c16e806907fa13cc41497a904a920c6a1592e088af115c7cf8fb7110e1e9c2698ba72ab6363a416c18d1eb91d66266829f8b0e160c356829e82ab0cac04e8491034e1a040a585fd00da01ac0ae8fb31f1e637c16c8f5b0b220554a398b8b0e2f3edc3468fae89ef0b5419544d1808e0cbc131926f156a498cbd344bbb20e44ea250c1bb0829120e2aa8eae88bf155438b432b819a031c76242778d1a3caa0aac19f0e661e9c428946d136626bc4ed89252f921d6413b80fc82470334794406b819e086404e8155011613dc09185fd00d615443b993a7065600c49588915121202340b9808b013a1dcc622849700f50cae065832b043202740aa808b019e13dc091806b0ee653f40b98ee0865737f40658f2a856b4eb49c74173808e564c4f28263097631841bb9727056a2ad4257415582aa01ac19c8741018a05cc2948d750ed505ce06280cb1d89055610c809d018a31e2091c219013a328c04584f700d6032c091832b019e055436081731d0a3a047948525228e154c4bb41738432027404584f700d61b049d38693038e2a542e2949902e6117c9ec891b12ca14948979151063a411a22fcf211e4e3ccc18e84d107ff1ebc4e341558432027465180cb0656048c7e9809d00d6086404584f7274e071c1ff85250a523a4474a914b1a5e05548b4903321390ffe0e3809d00d6086404584f7274e37bc6f98f2d1a5e148c7998f2720663d7a091c0cb04320274651808b09ee01ac19580cf274e048c36083ff1e52446482f804d00624f640a485251236245c8a389e7120617140398697057a456c4a9872887ff086404e808b09ee01ac36093a70d262a542e2817307fe4f6448a89090a4a36ec897831d31610ffe7708f271e4200dc93a831d145105ce7008f1882471dcc04e806b0432328c04584f71bfa032c0678fd30d261d0419c94ff2b2627941319413097612841bb8a9107ee0fe41f2817302461b14418935332926382195c0cb1bfa454c79586930a4a17148a441f78e820ce4ac989e504c6504c25d8d5880d7031403541b7a0922244826406b819637f410c8551013a13dc0358fb31e5e457c0268031019e447c1ad8525229a154c06a915729fa142c1469065213e39bcb0440d58d2615a2035c219013a13dc0658dfd0aa201ac37980cf065606dc15c804d006213c42ed86730a16174c0fb884104da120c06a41f79812444c7368e7100a506de19580cf00d6086404e84f7019637f42a8845f03ee00c4278882d07fe06dc420c35b06420a320dbc219013a13dc7349123036e19e463b908a905b39fc7418e2922310ffe1ff96a289e33a2c7438e29223507de6f78f291be61aec0fb445f8656033c06585511552117c146835b1cb2446222fcaa90aa237c46f68f211e3227dc029835b0002024422f80a28657033c3998219013a032c6fe8551010e328c7d78ec51f2e176c339804d27121ea476589150d2e0caa035c219013a13dc065806b019e40d415c8deb1be9120e737908a85ab14a47d842b99d923c62035c219013a032c6fe8ca3161a033c241869300d60ae4c7582d51e6637ac89142d58ee620b215cc219013a13dc065887709e20ae2035c0cb0432027465180cf09061a4c58682b905aa3174035902b2d724974a5444839e5237ac88c42d58196086404e8ca3019e2aa415c8b0d09ee0b546f58e692226364c71f42d59be63c8478c815506b63bcc7c485c0857307dc6f58b2e83ef27dc01b8ee080d7033c586809d0432328c27b80cb1bfa2b3462e804705aa01ac241911880d7086404e8acd036613dc02386970bde40acb5c94a903ee2104437858b04c62ad403583f905721f84a0286ab142e04b478c4b0d813a086465180cb1bfa3cac6f580cf22352b365868acc98bb369c2f38c5c9b4f02745668dd31b4d24a62c4832d125218423aec35b0e661ea492d875d2c160e44a6892672c653c2636087412781329e3a087170ede329a77fc7332d613b261bc8f2f13ee1ccc3d48d25006e13d415e98631dc137ae018852912973a4c4a540d5806201347318e670bfa154482698e30352035235dcf6f0d7607ea3d1c54f0f4520de2aa88368c8315443204415867a105224bd5a5092d03fe0dc80fe9b57395c6d54d7b807241ba53fc54f1af507f672b8a7e836f06dc0fe48d78a8e5152220c67d11ad0d8e665844080d301a41b14ca78672466a556c3791f4d04ee2a08aac81d303a409d4c6b8bee31aa645c557194d) (ReplayFast.packedGroup 6 0x451c268830f011a241c48691ab12824ac41aa897721250a7e034805501160cac035855128e6263cbde82d882a7528406f8907099246acbd040df82961a0497c405582a6037c02a80690656154414f835f2dd23a5c84f81891dda51cc832915f086f073c817435f813a01a402a815301be0cac03585511bee00c402692e1283a24540c48909101e422214fc06900aa054c06f832b00d615446d88031009a02746fb941c82a7037c035809d02a662143e1415380d2015406f85ef0656054c14f87410e0a65241af85251b7e51ca1afc0550a4a1ada14fd137034251cc11fd66722bd054e034805501be0cac0189835011e243c483852513b646acb4186b72cce5a8c89997cd22c5037e195805500d2154406f823f053e0cc41af95bd0e824f5c3b6880102a60d5495889150a522424a50915486bf01a402a8031009a0cac035855109e60d94a0e81e121390a7e11f80df00aa0a7cade874106664f5c3b6869510024f9a11fc0df065601540a5806900d6154404e8437047e0d94a39844706be2a246d5916317fe1a144184447806201342a8941d011a0784483890b211242648d589031af64ac403990a306aa23aa1b2c08b03460a0a11fc5510656015406f8069086e01ac4c7823f06ca36ac1af443782963a143008e4886cb0274899909b22a6440c5ff8ebc86bf052c8ab8601213d08fe034806b1eca0cac02a814b006201342a89835283a023414681e103d20794486835d211242647218e47211e26c434092f90ba618f43ac984881bf015406f836506be08fcade435f86ca0d7c02a832b00d201ac2a8830f08d10d9606f806b06be0cac02a80690aa2127c21b829f28e656f43a083332d16133206fc35f0b2201ac066815d02ce0cac02a814b00d21544187947306ca0cc42198469099a15542fa80df220e455c83286810b124be422b8b7b171a07bc46487f1088d1336830915f22a6440c22b8741296d11a6018804d099a50741aa81df145d0d9602a832b00d201ac1af830f28e61644066815d0296022c0ee8b3b1666149435b836508d217d406f960e88d30d7c034805500d60c3c066815d0656052c04581dd16760d94a39895722bd0d96034806b061e03340ae832b00aa052c2c8808b03ba2ccc2a88773099a1df42e185c90b622d0459b8b3d166a237c32a82fa86bf0cac02a806900d6154404e831108d20a7cade874106664f5c3b696cd2462263c29496c522b90a7e1958055029601a4018804d0aa260d4298808f06ba0d7c483890b121a14a48d58903136245547478e93220a44d455195cf053e01ca188c331086653cc0dd854128fe0c4400e836488d301a402a832b0aa211a44c789570aaa17d406f498f960e51cc0d0913092af4f5c35c86bf1cae015474685252daa1adc06f446988d201a402a832b029600c4026806b0aa2441c8ab913721a25284583852506465074485890d22be1adc8a6828d03be240c4a096d106aa01cc15e898e88d301a402a80e30656052c018804d0aa260d4047828d121e241c485890d0a4a0d541ae835f131a46ac48189412d064b84ae780730d6e077c15e89572da24a842128185131e43fc8a3912f0d02216431e827508d1263e0a58977ad1615a418386711a75255e0189835011e24344d8915322063a2c8998e8703460a7e34082c70ba618f414f98488f87070cb01813101d60b6a098c1312b8510de034832b00aa0334292852912ae41ac89e8b0322090d9619880e329e65f8421b81bb086615042fb83652baa598c18883fb29191806340882c8a630a341938b10899b4ac4c8592b1051a2454193890924ee412a1eec1a10652214c93f43a9834248a41ee425d83c2516477241238652263cc3840558c020ea4034832b00aa033479481a31e5a3c3401c949f121a26c47978ecd109a59fc7958df31b55037e9eb885d1d9901563008069065601ac2a880870e66033409181a30d024964786803929860c9c6bd8907121a37c46f68ef31e6646ac75489411362573c79585f50d1a224407794f31e4221642e9984912e214c42ef85dd0b0e1ab43e180df0b9608c411c81e9099a25f412e805511ed2246340859102ba3b840a3992c82471804091471781a66062300c0690ee61c5c44880cd0c02154cb3396a318aa22840fe80391e5e3ccc7958733064e1e9c44792831a72214c1988f208c0301a419589770ee63f147a983330c0230940668f331be63cac7908685111e07f419185671a5925de06680690656599c7938f2f1e56015ccb194c291230ea40668f2c8e2f033478643a991221c5c1d4806906561d0406699491d9a17644268f0d1e5200e40d186812af9254eb5e8e0e91230ea438b87410aa63b3441185688e2f148c0668f26875301a406683a889e71ccc3f9910124b242221d4cf0d0fe63cba195c069011601ac04e81a709e6436c195967d21b90cae03584f3013a01a419590db0116069c1728e5500da1c5c1bc8d1b0aa21ccc19782632f7a224486587a70652438414683a906aa424cbba907d09a24caa448c0472e4e4da486586ab0652524a420c5530e822944cb0471780d2022c04e81a700d61c5c19584f321b613dc172989f2a3e28542e2471780d2022c04e81a706f2346c035832b00da057427990dd207e395486d814905ca13dc2a987170b22435c187858929fa07bc59990d9077607740ea957b26c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35bc8c38101205d0ca6732809d1e32447c8789119007e00e4a61890f120e276c170908b03125084938911b0d6e40bcb5181cf224661c488942e1adba4a9c81580e3037a10e481783a2814701547cb8055036e015409186810146021c0718f19223e39bc8c39113222e3ad4b8587a722365b1489140a380aa028c0dbd11f21161ccc92c40a38d0201540918e651e3239a488f90f10e661fcca61911d120e028c7548057223639ac88b40a3a1e2530c483899d235635ec89187f3223a00e473481a31cca1544058941d09e2077c2aa85f51cd61a34bf891170146199c889859b0ef63ad2098c263205606f495c8a80824701b402a806b013a048c0988ca3218e3dfc72a8e512712245449181b705c240fc83e8149065a154c7eb90810e0a42f419b82dc85c306dc035813100aa048c7bf8773013a59ac0b982e0861f155439f42e1836e01ac0988055218e4e2448d896502463dfc1ad8e511caa01b43b9809d217a3e441618955071a41f486d8bed0aa60cfc782870521c23e2c28d41b780d604c402a90c72712245449189d702463dfc04e8ca300da437484398bf21962fd4b95903f065a4202098c14b00aa15442928131036e4e2448c894105c20c3c022940f069e0614a3986b706520cac1e2905f06be3bb43519098878b503cb5185690ce23de21afd7db1f490caeb358b13039a44c47c6909886530b84098830f281e0614a39834f008a06dc9c489191282052c026806d00d61544340882d149e5e1c195815d06521a8c84d835dad8a428a195d66b1626423a187c2e1036e4e2448c894102963f5c098812300da01ac2a881af22021a044168a4f211243dc0df966b02ba41242c8819f30850b860db938912362594098855105c20c3c1ae832b2c0a5784b95905f030a3bb484c432b829604c40db938912362594170830f06ba0d6c2a8832b2e260cbc7c68fa120a50d761ad8bf52e2a0caa197d08f317a427a195d157317a44c2187c2e1036e4e2448c8941029604c4026806d00d615442fe8681105a293c187815d0b220ca4af0972b030a40c4a3997870b12426cc2390a2865317f42c8868120a6067ca1685892f0e12ec5c5430f97ea64d484742e1836e052c7eb81310246154488381af22021a044ee882d145506de09885290a4a052c02680550aa2445c88e8553036e15a433882e1281e0d3c9d381852b02028ca398f5d0c46246488d908b22322504b62972b146a46e2170c0551cd239940a58123009a15440d79119105a422c501904d285a1bf488d41b780aa149488b85530262052c036806b223e06dc17091192c0a5a8c8918a3509fa1e9cb8a815d17010b8602a911f036e052c036806b0aa217f4340882d21165cac88981a510b251cc418911b03be528c0ae859131c62e445c5868d110d06de0a5812300aa154487881af22321a04416908b258e444c0d286c728e620c40db990d22350a7e02a806b04cb027406841af813a17f40884131813a01b402a806b01a1048e0368055013a01ac04580d080d3135c06f405580d6033402a815d02461bcc14f813100d20cac2918f271dc2154c0a396a31e6620843d58ba52cee590ca2082d680ab048c379829f0262015406680690ee6148c79385532d46572c79988210f5637cc6f7832f1082166479781af1e420ca469b41af865e154c023969d039e09941e68df9205e0b8468781ae824701a419580cd02620a7c091966705af3b8479582a3833649dc0f5890d12825762091c29f019a04c402a806906563cb4197804705ca5ef4b3e926f26d252f43558f211e5e06841dd87330652048c048890f13b61d7c42681170d223cca14fc2a3053e03340988def00d20cac02a87730a463c9c6f98f291e5e154c0d186f313ca2744cb08f7b0e820e7438883c310550a8e14f80690656033402a81310e661e94794925909ea3bcc7908e6f0a460b5c793429f853e033402a81311e5a59f4797429f8e660a7c06681311e5204c4066806906564964779429f80aa0cbc399809d00d601a419580cd02620a7c79482a3061e0b5cb81890706aa46ac8d78f2685af01ac034832b019a0154098855304c60cbc9318def0aa21dcc151830f2e065624219890706aa15043a491ab01460b5c02582e52c010c3e4908ee085af0d5405180a50096077c28e97090306331c1e28bd685475f9c2c8815d01160774c3d8b2b0b962faa14fc04706225f9414f994105ca4da43558f210652024448789db0ebe2164794429f84c6011c55a832f24c6154c62a806702a60b946ff82d682a7011c19797ed09a104c6294813100d200c4026832b0aa2054ca0f909c82a7054c098809d00d23a44195806b0f8644d40d094732cce45720a9c52902620cac0a580690062013402a826d0aa23a3c749915503461a04a5080df1062241c48581e903ca46ac48192b100e60d74151413186560154034806b0aa2054c09882e506f202746fb8031009a022ca0e85931b6233a4bf786ba826301540a993d300d2098c195808b00d604c4b33809d1502457c05c94728263054cb338153013a01a402a8263065601ac5408131061e149414f430f829600c4026867b03d634841d49052853f418489986b702d25a8c8b1415380d201541728031009a0cac035855102a60a7c84c8365134d0a7e03485510656015417281531d0a0a7c8a985551d02052c018806b0a4a) (q (ReplayFast.packedGroup 6 0x446c2ec8fc2836f000c04e81b704c217f424882b9028e066c7b3823f033600dc1ad85510f520c846da8c230746242c004878d124a03e41d58e40857338bc8328e33142e014c71483211a4a1aac017982f01220af40d0928520a509860db800300d6027416c82610922417c7418e7f1c82455a130c1b706b6000c09180550aa21dcc34082b9065a051c7b3858906be3ecc197953904c24a2402f80410da61b2c77f802d13c227a40698923123a357497b435f806e2484483890b2356249453491c2865f0d6c2a8809d0e661ea41af89dd1f5e3e7c19798cf23861e2c48a8919111a4aec4a0946d0c2208e47db884d09920ffe34688f0865f3814944950b0b46167c36986e30dbe3bfc4f089e325762504a3682391f6e132434688f2865b41941af8f5a85730ae419641b7800601547cb904d006e066c046890d128264ac88d81b72cce44620dbc055000641340cd8037223e023448689413256446c4d8890b124a051c34081b725ee3e8c11885f501a6606488941af8b12067c0a3942d020700040a396968203051c9139786814760741bb83f307c6057a001c06b013a028c08080032cd6040c50181af120244c484c998b19b506be08080031406028cb35835b024601ac2fe86813316030c7908ef3099e027a081c00301160404091809d0206030c0d78f288207040400180a30246040c2aa80c31bde37cc37e4103acd6030c7908d171e55000e08080550ee602740b983ff007e028c080800302060274248806b1db2115c2238fc5065d115e1ff803f02061dcc45343ff8202000c081809d0922048c02a87731e522cb40b98f0c8207027408080550ee605cc080809d00061244051835b00d60a7c01f8103088e0cbcb3396c52202451c8ad831909ae0ffa223c09d00061244051806b32ba245448c89091376501c8808e5b21fe0b841a39088865f02748a4915322063a2493a803906322454484809303120b8484d410386b6154c944950b0b8a1b7c62a859b0ce20cbc08186872d8a3a048ad8e6b09ae4264141809e82076344081432f8aa207accae89191376191c2ec939c8207315470691528007040402a8773013a05cc05181010d020d6c3b9829f007e0cbc00198ed1f564a24a8587410d96145cb4596c508ad000e34080a303460ec4223800309c663dc0818dce8007068c01f835b0ee6154c02f95cb156a5b1400190891092442a001c551063263dc001909c888f4574c7b9102865f0a7c05181010d020d6c035809d065e11a4c678fab238624644dd8741093e3ebc2aa96c50a863edc2fa8446893f07acb4a446980d6015405181010d020a7c19781a3076211a42aa874107b2150c2fa849f120e5844a038315312a13ec72f87d2893f15448d591a924ea450c84b43b183461a040f5995d28c60ec448c89410b5d11a68819149277e373a197c35b0aa6542c62a859b065e38141d88faf2d8a39ac22bcfb7088f3dac26b9638876315440f58cf732b90cbea85859b0b8a017c2a9803f0bfa0d6ca38832f07620f16327939c87631a645449132865f068c267831d1c125844487890d12ca250453a41af92260442080c1230202587c0808123065e06bc06197151e5106be19781010116048c0d780c31e510cbe08080a30246277406180431e42072caf241018146048c02a806b0ee6027408084910762011c1e291571e5e0cbc45395c4865f2a84a37891b12ca3a64175966722be0d6c04e9727026258241978db10b810f161d8809d09220d6c2a887a90642285c69283a30d560af43c68eff0da61bec39491551d1e3a54098972700a636ca1d8c09d09220cb401f83b11d2e455c8838aa100720c64a37891512120b84afa809287630274248835b0aa21ea46cb8a171a4a0e8c77f83b10df6441401c894a876302742488d250aa20d6c3d48d9707463bfc36982bd142e1aac39443a393c227a44f3890912ce53e4a4580908203028c09180550ee6040415c83a31f661ea41d895390aa64a2402f95cb0da62be484843b193ba1fa47cf43a380aa048c05181010572011c340877306be098c1d183352e4e37e417592892b890e8e1ad9609226e584426789072c7246ac84f91c300962ad21afc32106bd0ae615c8ec48203028c0918055065a04041308fb3220e63dc8b242619b2e0d7c7c782611f61040602a812301460cb4035855107463a5c7d98e99220e501c4838101235646a48af927522864534735909e874700fc2fe835b013a1ea46cb89dd06be3e7c1d189d512ba46dcbe4838f0d563edc15e872f0e522094369909101c606eca7984330656383c2fa966307624b521d1ce051c0e15448d591a9133e190493a91431f5e3eac7358f6a86bf1ea41ad85512c22243c48389e723561e3477f927500a61b4c9448e76865b3b1460e8f0c8657038c0dd843328fe2ff41fd83f52ba9028e051812300aa0bbe0618f18814701543b9809d014605cc02a812301460cac04e84911e32446403590f1007200fc732809d2cce446c1708c25211613ec6d882ee865701547cb80a300aa1dcc04e817300aa15448788039293e241c3a091ab2352450c845810122360ca62aa876e820324344a0890712f6068c34081eb15de518a051c055024601ac3b9809d0146124419480471e3239a488f91190262422c080911d0a46229c88b41019cd2399435d8aa922260a6c6c991172236) (ReplayFast.packedGroup 6 0x417cb339060800f0b9cc17815d0bfa1644003904d076e3b82003c147000d0edec17949f121a250448589030bfa16440d18681009a052c2928073046214a415e9217000e38d41db9062800f527c4868941121624940d186810116048c2c4951525ee0c9c5b28b330bb2001a1dbd04920ba0c9c9c397a50d560edc83442e782ba000c83381a7033649dc151890d22c226c4b33859122b21a042c48b8b28da0b1e346916e84ff051c7788edc84ef530c8d6968283d348a404841a79f2a051c77540b1813a02c40d381e9019a39a413b8131223109de0668e690aae00fc22880e30d02068c73791131552174cb08852b0bb2176c4878907121a446c4c691ab128203d4891868d11324e7c335813703be081c11880a105ce04f4025808283d3069c058803f08a2027406681e905c244620f4d0f11a6200fc0718681034607a40b2911d0d5e18f488981bb29ce2b7c38541e983461a04a61890d13622504483897b2356243c4c68e631cce038c00186f329c6445c24f94772236077c2fa97f12226174c75a863d01ea61242ef87bf0d5a2a3c4f641e58b36542c8a341a78162054e00180cd224102c6045809d01a202c4a7080031e62054c294916682a70b940018e9d0a4a054c8a740b1834e155c05881e503d2291479441e9813a111c294827f22a907960588681034605940f28f2d1e1a299419394c30c7a25c4483890d1e4221444d881bb1e66314c623874f04ed07960d1868101c6000c026814b00625284a39890f12162434294915d131a240c4a08e8f220a3a4c2fa807304620c9c16382bf03be07a40f289752fe227ac89a8eb501ea1efa058c1a72f3e02c42238f291e1a3c9c953840f2985111e20494c3253a4404b6e98348813013448391ab284614948a49667228d02c6379855701c617f40d184091e1a3c9c01c83272986152c02b8dcb121e241c48680b103be26348d589411e564a84b6891af0bea06ec21283551e42216407a84671e661324346889913fe4b42204c1a30d02000c026814b00621494a5080df28e639dc87f8e7b121624348a48903128217d4039823108120afc0ef81e903ca25d4bf889eb225e3ad426987be834f000c0d383b19e620d7e292914e853f459c2948f30834f000c04e827f034e530c78a94a1221d069e04e827f00060c4454b81a722b109fe2a996673261069e001881d121a26c44a0890b1206243c4c689070aa61a04b3781a70b9650c40ef91091e6244e48b08035009a01cc42c8e5d0c79069ec2491388247068c340814724ee16240f7890d128226c411c82311f4651b430884010efe07a4932406b83c2362449f8ee480ab4754b084053834646a401c81e12b1605b411a89c504fd001e06985fd0d020774118847b2d59000e0298003013a001c651808b034e0a7c020806b0ee6435cb4990db0a4640f486a405380a6027400180071946022c1d84053800602740038ca30116069c02a877302e6000c04e80071946022c0d3812300d61dcc781835f21ae014c7778047114d014e4ac808b013a437472a8e4f1ca63944029809102621aec6d141f7ab262794131847703ed001e14f80c3000d0a7e001812300d63c0a003c003013a069c003805500d61dcc13184470e820ce44f298dd2826622c051837707f20f9414f80412a310ec602a806b0761111e0358003000e01541d8d03f15ce3dfa003c0070006048c03583a381863c0a043c55300be3e72003c003013a069c02a877302e601ac001835f000e42047bf85e112b2065c048890718324372003c06b00060d7c04e81a704c6011c7378ab500963dfc2fe8551010e25648e18915123624244eb896513ce024404781ad21a2001c3ae873326e10d7e035800300aa431a1adc33d31261d04944805f2a16147c9ce85790fa61b2c196d67131ba586215cc3c52a1506de2fa8555036e1b62130c0e332060ddc1fb8a3284bb051c5c641b7860e150a088c5d92d6d000e091809d000606dc04582b904ba09840a3832d0bfa0444a079605018607047748f20865b01ac0918003036e0974130832d018616440a3815d1e5222442c4868d171a1ebc79942b9836e030c0918003036e097415c85fd01160274088960504c2051c7978f2113e606747c68f271ece3bcc2a98f2b03825a8c41b42b984ba06dc001812300d60ae406181470b223cbc0ae8f290f520cbe2c48b8c865b06dc09180c305df3ca40d78f2a857306dc001812304c3030c770425d80aa06dc09182ee836f06dc12e8fc5013a01ac09181b704c2124415c835b04ba0cb40a3819b1ece0cbc2a8835f22ba1eb429191492a16491c04e939d230e17bc8818bff063238aa1afcc252d2644cc8818f8d1b36426c48385ef23561c1493a86b6865f3f14795432d84ba06dc001832d1f8a4182196c00304ba0ae404e8261092206dc33d81eb32ba24644a08af1184a414a12ec2b9013a098424881b70006015403582d920be051c7b391530aaa417c1ad85510ee602742b496c50ce2456c12e84d70f5e4264699849722610ae613081b700aa446415c8fc522350ae604e826109220154001904d0336051c88c81b70cf63134a17908b00ae17bc9ce911684c306dc34082610572051c0d7835f09ba3ebc2418f6a857309840db80031eb60ec483087410aaa150c2fa903103c251bc6c4891484c31a040db800300aa3e5c82694fd2a2a))) (q (ReplayFast.packedGroup 6 0x83c3358d511ed62ef42df972f1f5d1a8e17783d10022073c2ab8a3f0c830bbc01f8557000e0274107866b2d4619043008f6a8cd71694be8978a8c8307845de8bc30b7e1ed4188972f22e9186e5de85bf03d1180604e8bff1b96425a1e8c03f0aae4a24a85881b0dca599c0e78d0f31a20f4443e45df8a962c022e0ca5b135a33822d9c03f029e5cdc9fb96ea8b270c0cb794447969a31fc1138bbe85df164c22382ef0b66417c34080c31dc2052c2e0905d0a9620b439c90308b83155c2948747102a418a2d9ca3d0b27111c00382ef09e7418433d81eb01863b84026814b2d0651cc48b8919030a240c4a08237099e414caf09049058609ea223c44705de001c8328f5b064228f416c905f01224e3448390690d1a226427985c520b9111e177800720ca3d6c8308321088e004416c905f04e20242223cf5b19d22c2481843ff84e25842177c4470d02051c26e83ff05de1ce484f444787fe111c8ab4561a14e149477e4531966a16f459e97410da22cc41c58b28893f489cac243ff85de111c0a380070b22127c061815d07fe1a040cf8589166602645c68b6507121d54b8b43ff9e5240ec79485610a520ffc8aa449f888e0b642c882ef028e001c24f86810b12137439c81d51ed630dc9c6868d2145127e0a38fad1b6a241c48689412b0a456c3468899093e451c279c74711b9127e34685c485df111c1779157035e457a177c447000e13cc0ae8147013a164424f82ef0a62083c5ff8b490b12454c84c818728e514c60a3853122a61a040cf8589074e15ee59981bf226514c6019804d028e06bcb419473122e0674481913100e65cac161910089e7030c2238007093f051c16c849f22a63ebc34085892a2a01ac01b8921064207a41d385d92136242c89989250e2e4bda24fc1af05463eb2223c4470aae13cc51f809d1e5e457c2929473229a06140c38529213e127c8b244f38aae111c0ae84f3147e14c22a8d341324e06c2298c007028e0274008820f17fe147c593819d030e3bcc84d908f009a00ccb419605122e422448195ee8a3f0de40e8809909a233745a244fb83c207ac85885291ded13ce22384f1800e13b61bc8264888f030c2ab8a3f088e457c1518fb2888f030c2ab8a3f088d138e34385e925ea57c2223c14709c6155c04e84472a2e19c43a985ef19d22ffc18844e3af3a155c62a950b248e634494486e529c6155c0038379013a0044674820f17fe1d4c8c385eb26a605946cb82ed0b4e2d1459383e706a6124c246861b1019115e8a48de5212d111e7d582a32291103e4a09584874f133cbac4277aa16222c92394671d9d001e001800704ee44821b4c6870e8909de22b836904ee0e9c04e84e7000e111caf491131e32446c7ac908a874f001c223840f1e32446c1d3947289a307ac2668691146a13f45a344cd8cf607ac5a644bd9e32446c7c9904c893f155c5c79393111615ec25e8ece888f030c1b4c369000f031c223800708ef000c7da446998e2155c4714457947a09da223c0c7088d11465a88b490b662d2a223c0cd04ee001c2238ec520b240d42ab8a3d0dc2266c9c98faf31e60064a6091e6888f001c20482772cce103c7628faf19d2515a207c01104ed10260a3814b1d850ede327875284ef09dc88c83b701860edc34082771e32052c204911b0a9e51cc41681a51b85102678c8b2f000644842ab8525222e0ffea9f8dd8876f09dc1b4c0071f2d09de0668276862350aca3b4277818e09dc0038fb284ef001c13b80c71f5909de063827685cf162483042778d02001c04e8e051d8a052c13b83111f5e153ca39882d034a0b9c7b5431180063ed47039059206a0ac64cd801900424e4c2d186e12a7e3e043cd8369073a0ac4413872c85cf0c447cf42779d8a052c0018fb50d02057416c859131be51cc5c58b8d1f5e1a347db9059206a2144a9f9717117a2e4a029c85910a212ea003c007223e033413b8007004a001cbcf805284ef001cade8f2e80a7000c8b540118aae2912003c09d000e09dc029845105ce06240668e6900220edc6988aa90e8e1ec461c87192a390ede0c48091120e49c4b33911a802309dc029845105ce033473481e122321a041d285e100d613b488b85d3027a413402f94e3222600fc041911d057a00443d890f080231abc00842e780a6001c066908a80a7022c04e80d104ee538413b800707fe06242ab8053076e3c34a61890724e228fc795405383c20b9cbcf840900a613b479442e785ce3c9c1d28f2885cf00c417394210d02451a029c1e1031210247868f291e5a00e419394c30d0217846c4957d14ca243c483893f00a51026173868113510ffe8458ef30a4a425c294979f21390edebed82e78312052c01897d71dc9014e428885712a2014a13bc007000642848908153019a3cc20a9c1e10312000c0a58031261a02342a2890d12823b94342868122de5a8c8ac40b18a56284c833400782a6155c52280070162048e0669118816302c40a9812303461a042fe80b102a660bca4f890d04e225044d88277209a638c88d81470c2251b411c884d2246132416bc89907fd09de066800682a7054c003c0b1000e0b9c2ab8a450246538488c412384da048ca70904c800f02c4045809d05ce001c068855704ee0b5c2fa875284ef09dc15184090a524574b33915484ef412413b83b6881349dcbcf8408876f) (q (ReplayFast.packedGroup 6 0x17c556835306f262dc49984fd054f1ce40ec934b17d10a6e60a8f3283971a143408f4080bf28f41bc80d10aae0de4a85805f29c64a44c5b8833126613f439c875303b24d2c3278c310b9e30b2094c00701a60a9c89984cf0536072c0a5806d0aae0bbc04e84f1066e04a43a98c3d0bb207840c5822f0bbe4522094c0430aae038c0dc809b0ea6383caab991b2d7a164c094433783960a9c8af800701a644cc267829b029601b42ab82ef066e1a2c3a9836d08d246cc04c86c886db01b41bc836c866f010c03683790372026c234833706db0bdc0b2991719c60db2278c00701a60a9c89984cf0536072c0a5806d05de0de404e81cd09ce083c2788c3d03c21a8e0c58bb925fe2c9a278c29b05de073400380d3054e44cc26781cb029601b41bc84691e0e0bdc0b2991706da338c8af436d99724bfc5ad42a785de072c0a5806d01a6001c33d81eb2d0651cc48c81851282149411b84cf0a5244bc23491348537072c03684f08397072c0618f2b0396030c79781eb0cf6072c06180d305de001c04e8f211a5635b479484e71de5072e14d800709da001c1bc80d306a62ab415381cb22be034c003809d0d46455c008820f0d95072e06982a7226e001c1bc8353155a155c0e591570d022bfc8af42a7800e0de40698353155a1adc1b69133099e3ebc0d08091121e24344c6894122a61a0442c82a70ba656dc23385d903be61921b6c67b03d61b441ff836d22611b467d68d2b1f3d1ade35b800706f2034c1a98aad013a004410786cb1f5e1abe357909a8d970de433d81eb18e61a444998af28d6f001c1bc80d306a62ab42ab950b29c6072c35b913322a61a040d28faf19c618f235bc59b0cf607ac35b8d2b0d8751c47cf46b7a2623eb41b6c1a10122489c578429b81a60bbc2ab868b05363cbc0698007074a0db48ab915f0d4700a470e83ff1f750db61d282ef008e098c5648747000e034c89b84cf0aae0de404e80110ea6083c67297290d46545cb51836d1046185c27e98968d4731641ae915e85370bbc069855705361a2e19b826325821d4c0dc86c886bb07846b9429b800e13b4177804701a6001c04e829b0bfa1a041d2960906ba1a2c0c2826310be4a942179611121e2434138898d136244cc50484cf10b21764c3284668d170a6c1d2835d0bfa1a2c177435d800e0d74217468b8aae038c3354431ac2209c4899429b8862061406982ef000e0e94b04868b05363eb40488263120e2be48d5804b2846454a345c5570c83545c30b87528397034c0e5800688630bbc02380d3000e027421898d128fe6284a8586a32c1219047168f6b0316380a218c2ef008e034c003809d074a5824218829b01c6410ca91915505d65fbc1318af910be4a949ad84392cc519ae02387531c1e01d494a443185de0274008820f008e19acb9486a301a6155c00383790c8210c41b6c7430ea617ac2f6952b1ba21f841b8836d104e1b0c34544319b6254e21d2d6f52a15072e00881ca854f0de42678859034a2fa45fc82a717dd072e04e820f06f25e7449984fd17fe31ba069c2ef01a605b60e595e681a7001c1bc809d01a205b400380d308621adc365835d83460c849c6809104e218041ae83a52d8a4542300c1a30c020e948a446cba29a0e9484f46c78e8e4c6c1da87b08d6f0bbcc0182ef02da027401f86b68863034c0b68007086210bc7b58fb303c21b2cc5b8fb68d6f17f42ab85ff837610cc363966288630bbcc0180d302da10be7d780291f55034e0b686810bfa155c1778007013a4a24a85805f29c6315414286e507a210bc0d184310b3e034c84f81e11b1224fc5628235099245b444c868d11e23a5c43240d3834600fc34085fd06f20c84048890d13621adc0f0806b19f65c4409e80d30b02020c2ff8aeb023d1ade9c698b7214510c62ab950b0b3605b421794710346027417785fd07a21a04003909b0bc201ac2e595710642457a217c09d05de05b42fe83d1000e10bc7b58e051f66078404e85fd07a2538ca85868108623ec435b87b319211b2e0c6932d135a2b1235bc557076d10c604e92690d96155c3a38b1a885f0274177816d0bfa0f44a85859b0d0235447b585e11f5e153cae38647001226e4496980487a30a142ab8c552a16038c0dd947f29ce16cc35b83fd040e4a820b6c00706f20274068816d22ae0bbc0e7801107a2453474b909f26ee24644dd8347205e457a0b6c007086210bc0b6829b9f5a0c8484c829b228d05b6217843105de001c94494e310363eb4740909922aa541c483816d19be1ec4880442f88620bbcc01842e8d974a2440d8a9a885f06ec07194e7013a51fc01f85570d96598cbf8842f0a8254ac707935b029e2be48e983fc8d97027401f86c78376038c3a394f31636254a35bc03f2512542c40d86e92b3e169c1fe85f728c910c62ab82ef00220f442188a3f0d4719ec003909b0d461abe190829b22911a8e342867b2f3a3f3a218ca3d000e0bbc1e8809d0022073c01f820f0cd65ca4351831506420c6ca9c8f8f079a0bac3a199151a165fbc14b97ed0d8610c2351c2ef007e073c00383d10cd60274008820f0d46155cb5186af03c206247db87b5191e16fc2d885bd169e321c3bb8c988d5f02741078f6b2146135c3da8bff2a12320464783550b7a1eec9f98c988d470bbc00881cf0aae001c1e886a3064228fc177803f013a) (ReplayFast.packedGroup 6 0x1d40ee8caf069641ca03ad667000e0de40358b17027a014c001809d19f201d414d82cf8cf6458214dc06b00a6001c71e807980062a640f4809103d6243483b9133128228da03ac0031faa3ea47e684cf03d60b3a035c07502da0a6c03c8053000e000c8ac868109e2164c035832b064245aa195c5e10b962af2163c2c7031a068c7bb42c7b0563f1a14dc0750376038c029800706f2027414d94f308661504b3182c725aa0c4c195801d27ed0b1e260919307ee0dda14dc0753006027414d955700ea06ecb5e96a4853701d403c80530536600c0018cb52a1608948ac429b80ea600c03a81bb00f2014c04e8d6b0bee0bb4a85823d8326089600191610052453a0c9c00322b1039e6148bd3071630ea03ac0530006419c001800700a601e40738075028e064c0948379013a1644177810301322d941128b6d0dee0a6c5a44225847a001a0c9c07901ce01d4061815c8253067c0c390ac80eb014c001906700a6000c0c981d5000e02740a38075013e040e2c882ef1665027e1bc819303aa034434d80a306f216441a582ef3046367c097868d0cd223846cc4075813a001c1bc80530006064c0ea814701a2083c13b8337164e2efc18880750102028c2b381290a3652bc04f40e7a58e014c001906701ce01e4029800700060274112810284bb45fc1908fc6844b08940a3859105de2ccc2438b65047a2db41cd8b57070e097211ec37d1719040e029807901ce001c0a3843f06f2000c04e859105de2df426b810316da10cc5bd87a11726130cbff8b5707162e32081c3831719039e08185f500f2014c00383790006027409e80a301ce08f471b90731c7241e47b0868103464e3419081e920f6077c21992d50d1a060cb8480eb02be219421188f4847b000c003805300f2040c0ae809d06f2028c073859101020e9c00182ef0686135c163823c874f1a048ac423d9a860dfc66240e7847a608c07386a8869716441778c0118520dfc0408bd282074b1c0814129800645cc0d791708207000c0298079000e04a4112814700060bbc1a58103285d0d2e0019160868732cc6a083811afd0cde33d868122f50bbe2c49158844b2a7c0cf8fc68253000c83990791ec241dc19083fe813f08945e681eb153e3f3203cc0792bd201e40e88053013e02c62aa85e90251027e04f807903a2030c0ae800300a6069cb02800706f202741078277164e0bbc5a3833708522d0c0588b4f0f6a0e0483c902d216d0cde00188770d2218bc266858120ee42cc2978f4485df135c1158b4d0d2202c683d81872171027e963807980a6001c1bc8003013a027c0e780b10686083c13b83370696367c068807908ee45ac190916f0d0a0bbc30d4079807e169c68780792f150d2e04e800706f2014c04f80b10686000c13b820f039e1a440688fb522d60e9c85081890ba22efa1a1c1cf068606c42c58877069617a434385551d4a138c9ef925686971a1c2e243378162027c0e78053000e0de4001809d041e09dc19b84d7069603448b786910bbe0e9c8b545df827a08b422343a7800609dc0e786912a9242840c48b27177e32d433d950b0d5d0d2e0e78fd910ee1a4431585392d450cde1078bb9066e3f540c490b6866f0b3c177c18921410b3e7e6867b18fe1a447ec87b5190102c6b6e809f80a6001c001809f099202c4167834b20f10b3e00180530162034c0a3809f09920bba058c09f00a6001c1bc88830162085644181c30bde0852058cd9f013a0b3c947409f80a6000c8b580530006027c19b9067000e014c0018147074e13c41909277006e241c48591ab124a164c0f080b1141659e405285330b020e0cc3a459380064282278c05308ed0e9e001805306da0a8c8b0436d8006034c0a38f771bca3f3219bc09f00a6001c0018337069740dc7b081e10312541c486894126110cde04f80530006051c06982ef88ee49dc486894105b708bc14dc1e1214109de0f081eb2165034e0cd81871eed027e0298007000617bc0e180d3013e135c4418fd90546460c10ac55503971a1c84140d3838617bcc42809d1c724a3c2199603004e039c07582db042a130496a8d35263e21acc06880b0931027e0e185ef00a6001c1bc809d028e027c0cd80d101a61554094c687036221dc2a88ea481a7014c001809d1f9a19ec0f58237127a46aca3b8fbd0aa609da04fc1c306f22cc4068808101462f3202fc1a50d02051c2c483a680a7001c1bc80d302520a9ca8b800705de034c029809d06f204a4036809f00be1ce419b8671110e24cc0e58c1533164a7c6c7837d0f6a0d2a0e5c00705de034c029809d06f204a4036809f039614948a841cb800e0bbc0698053013a0de4094806d013e155c1b08dd901c314a48b4409f81c20342029c12901a6001c1bc82a700be030c09480d305de1ce400380e112660cdc443892b0396014c14d8d8680a7072c44389330c623ccc7948053253e363c1be87b5013e3be2029c05315250d8632c86550f1e146219bc1cd106d0386021868d06c20734569874480bf04a406982ef000e027402f800706f20274068812901a6001c1bc80e1054f62dc27e40e1866e04a406982ef000e0de41b6893301c22ab41a982a681c30db401f85570e7207649a598a10e8e19ac13184f1004203841b18a4125225fda278cc310cd604cc2de8c2a86db1a341b04337947a04a202fc379147a)))) (q (q (ReplayFast.packedGroup 6 0x1f445018591007a0694061815d00d6418474481470b122ccc0638099097a0b745b28317220501ae0d29473035e3b8201ec00722a619ec0f5803d127a33f482f405b8052001c39d85570a8617dc2ec87d100b601ac03a8f2b0a4a45242948b8f22b901d600387d10e76155c2a185d90052016c03581a50d0201d4066911b099e0c74ab8809100f324344a085cb047101d60038faf00d70694a39800100d63b12000c1eb0d02518c138803d293e24f400085af2b8d01ae3408557019a10bc57f8f9680b700a4003873b0aae150c2f787d100b6454c7d681a128e63ca202dc0070fa21cec2ab85430bb217bc0149153000e19ec0f58fad034200f449e80cd25c6446201ec54f235625ec052864b06aa22346a64029800e00f4501803d000e1cec2ab85430bee17e43e8809d0052016c03c913280b700a4035803d00b601d2060c37901a1020e5fd869880eb153c7cf8b071e41016e003873b0aae150c2fb85f90fa2027403c4029807a001c39d85570a8617bc3e8809d007e01d4035803d0052016c89785572a16166c361406b800e1cec2ab85430bde01ac01e85f70bf21f4404e913100f306eca3f80d10e76155ca9483c306924fc409d94c9100251e203ac5ff226501ae01e80070e76155c2a185ef2262016e01f80070e76155c2a185ef0fa202742ff403d80d601d402d815d000e1cec2ab85430bde1f442c8803d028e067c0d785890af500f6035803d000e1f44279407580d628b4035805b02ba00f41bc80070e76155c2a185ef0bee17e4a9487d1013a19ec8988351311a5cacc5c8075238a3b1c17b82c90d32288c3558da919a901d639d85570a8617bc2fb85f92a521f441a8988d2e5662e476382f705921a645ac406b80b613b401e405b800e1cec2ab85430bde17643e880c300a6016c83086812a2a3eba02dc029035e41742ab950b0b3651c47ad4053a2a6417c16c81470a9e07ac33d992b062224f44bd81e50c8d00f6003803d00a6016c340806b02ba1cec2ab85430bde17dc2fc87d106a2031cc5c94c931c609fc34c8597171501ae063911280b71cec2ab85430bde031c88c4053807a001c39d85570a8617bc3e8806b00a644cc6579473035e3b7a029c0070e76155c2a185ef0fa2001c2ab873b00b6014a035c03d000e1cec2ab85430bde1f440359133195e51cc792406b800e1cec2ab85430bde1f4400385570e76446402dc3c30d3215a201ec0070e76155c2a185ef0fa2016c060803d2225016e09180cd00a7638c88d81af28c63d5a003c003000e014c035807500b6053c0c9916b0d0217042c9405b80b608d402181b9013606dc02d8235008606e404d8083000e03d4267807500a6000c04e8337040203fc2ec82611e9601e48c04261800634ac5048f45136a2514527423580a6000c8338053000645ac07a800700a601d4001805f22b108060018f3f00f245ea03ac05b010601d41008043039a2b4c817420180a6000c833800700d6014c0418201029e000c1038a112141081e0018f3080eb0804041805b00d6014c003837900060274107827701ea133c03a81cd040e052c03c86a32165081e0018efb06ba3d1203ac0f5000e014c035820100ea000c13b809d041e020c02d8379034e057428f84d10dea2c9a100d6670106016c0358053000e0de4001809d09ce069c0ae80f5099e08040ce907700f23baa100c1c1166213f429a93270d223b3c6ab8b37166a591c0abc5b9167903d6001805300d644e2041c0c300b7001c1bc809d00b6034203cc14b0cf607acb419429046d016e02d806b00a6001c23b8e3d029e068426780790ba20684048890d1282000c67090a080f30244486894100060b6a03ac003226e42dc1ae918080bb000c1b68f6080b701ac029800706f2000c02e80750aaa17d403c8083007e038c7da8e3d152e055c8bf8ec11d7e44dc3409611099e243c486898d128203d4971918503be1a34b688667084a640c21d846708ca21341dd811f0ae6016c57c826704c60c0c135911108aa1424c1c853505be50020abc0031f6a38f42fa85550122243c486898d1282053c267815703be081c10082351b9619c4340917125323adc4fe808682af000cb68842508ce21648ac414f800644e2041c0831c7a053c8bf9079226e1a04b089227146d053e65781dd0c620244487890d131a25040a781570d0241cc12ec1470205055e2678caf146e4b8c83981df10b25d24730414fa28a416c340938d028e12ec59b40839faa3f1c7d4805f1ec101e603a809d00f206f414d4079800601ac029800700ea3ed403c86850aaa5a8c8b7407980062a6471e8091121a250489c84cf2ea2419a03ac06b00a6001c001807900ea38f454b808300060cdc048890d12824b8c0f591608107000c218914480eb3f5403a8fc680f30174035809d00f200fc07181bd254e283c8388119181e04d49f68709010501e60298003059e01ac0298007000613c471e8a9900f202440a3890d20b641dc4a08af680bb01ac02980070006017434085fd027a3ed471e8a972c2224344a08239099e44e203acfa91a563f3202ec13d00d6014c00383790006027403a803f01c6053c0ab832b1d6e3f1c75c825d228a2a5c2678091121a250411c822f066e077c13096d108720ff413387f706f60172195c1bd141e0a6ea3f902e80eb01ac029800706f2000c04e80a3162e) (q (ReplayFast.packedGroup 6 0xc04e9067028e097404f80cd22521374846403d8aaa17a401e81ca80bb007c0008007000602741078277012e00f400182770e8201ac02e81350c3e034c23b405d807a000c13b861500ba034e8b780d30d0a2efa09ac6290ace150a035c74100ea000c3b48135100e32f4a85847701a601aa09ac03d000609dcc2f88a100ba45bc0698bc3179222bc5e340d381a625aa04bc1510b222eec1779066807b21cc348862b007a525a000c0070e76155c00085432a52007c04b85e907b2164409a81d706a262e4061815d029e54043e9414fa992030c8e2873b0aae150ca948a23029e1e640db80c7008a2ac44334135800e1cec2ab80010a86025c2f48591003e04d4b6282010e760f6447e85570a8617a411e89a48403031cb6280c302ba503c39d83d911fa155c2a1952929921da41a886bf24964fac1538a3507c22ddc4178e3b029e0ab209ac0c302ba503c39d85570a8617a42c896c5144604d40a78799134a06de400869f0d99053e3288200826b030c063940f05ee057439d85570a8617a4a64876906a24fac1538a3504c22ddc4958ce70daa052c1668b54812f001c000801f012e0a8c04cc73b0aae02642a140978002001c0db809d012e079404e8007000206dc2ab80c302ba025c2c8801f041e1cec2a198b9029e04d420885fb0af208d45938bbd0b6a2eea11ac01f032702745ff4135813a001c00081b70aae025cc5c814f0e7604d4a8b88df17b1053e00f998a826b02740038001036e030c0ae80970b22007c1078234812f1cec2ab814f041a064c061873b29921da404b8134836f001c000801f053606dc151c1d7317207920dbc29b0b22027400f820f000e1cec2ab80010a86503c06180c71572057417b91c50ed20d4438d85fb2486662c0db88e52c8e048a14dc0070e76155c00085430536026630e809929910a6e003800104ff007c533426185ee05745988bd1028e3dd4773827e840319742dd412384462c9c2ef8bb881ff155c39d94c90ed21c743ce807787320342000c09d000e048c00f81d502a20004b62820100ee034400382010e7600042ab95291b5501f65d9913a80ef1cec03b807d0ed246fc3fc83e105e21ca436e893080fb1ae435f882f07c2286a03bc557019a545c39d95290a8623f41ec86590c9e1e6436e80ff047a471439786cf00fa01dc17595dd17c61c8c58a8a34847b1cec2ab95292462624c92540ff8aae0334a8b873b2a521da492583ef07c20fac07f815f09f228d45f14201aa2e08041308007013a007c00096c5024607542ab873b01a208f438d8659238a35343cc880124620e7c34f97b312610806a8b800702460004b628201238a09842ab873b0a8619643278cb10f32542c377833d181509c6605865932650986003809d00021ceca64876904020344a8b823d8e760e6432c8d4c84031ceca8b85570a86196432787992a160ada000c1230002079634c9516836f11241ea90b0800300040ae8201013a007c10781230b2205440ea951711ca08d2029c5570e76171437088db0f310006003820110c206dc0f2809d003e083c091859102a20754a8b80cd11ca23a446d8d4d274a0004029872f05d6577411acbff0891014e360876727d6113a000c123226600042ed91308003007c0918151000e44cc02980011f3d0806003809d04023b340684201800e06dca6483150246155ca7181b90ea6176402941b7803e048c2c880070aae1cec0db82010a86089643085570e76327c2fd85792a1664cc46d95168403027400f820f02a207540ae84fb08922c9c5dd88e52c8e171c22341b7800e1cec3b48c63036d07aea858517251107965fd80068373007c21783ff0c0106de00f8123000e155c39d8ab90a8506be41f8aaf298d04d639d85572a52150c6b3953a8247048c04e80d1000e04d42ab873b0327208ca8b41359506001a091c0070dfe03342fe80070e76155ca94801f00060274107812303a604d40a784fd146a150c2f585ed0276064ca8b88230c261da43bc871d076a0fbc1f083eb07a6057c4528c7d0892321464182ad08a61e820c9c5ed0aae1cec01487690c2a545a014c029107d053e52188730d2200f209ac1d30e76155ca9494e32a164a242e298d12f3a1b9451184fd146a150c4118f7d278a17ac632935327d60bb4a668b77055a41a2091cc25000d03fe1d983b507c20fac2748498807b18ac31795330aea1652014c8a502760fc48ff401f803e001c5018029000e00f4001802901fe030c00fc029000e007c0918483000611dc8ac91611ab63cc2091c0030052007c07fc0071496154c1d840f58a4a3cc203ac00308ee4584798966920cd007e014801f00ea154c2aa823c80eb001c2418074814b5b148b74075803e00a4001807508ee45648b083ff019a0c74890407580ea007c01480070006456489c8e9b044a143c0438c69094101d60038029003e00f6241800322b245840d79066803f00a404e85ef003e10fc01e807501c606f4953803f28ca15541958c0f2d7a0fec09893ee80eb000c2a9855508ee0684035d06700b7000c04e814722c23e6ca17401f8bde00a40038003013a00f429d805b01c606f481592a7007e51942aa8dc5141e303cb5e858b07f604d408c801f227211d4bfe405b8006155423b916100060a8c833403d8bde1c14003402980b600a4003873b0aae150c2f785d92a52) (ReplayFast.packedGroup 6 0x20045fd86c701061af443395a3041e49bc2be81af0c0a03a204fcbf50d15020e68c824480ef5e94a8b82b10d3101ae16e885c80a7162481f40078006000400390de807b0734021836901862b4a003ca3d000e000401e90db0a4a014c86a403d8a52001e00380010745001e001800121be28f4003800120fa00f4029d5170d22361201ec00121b6001c0009040803f17bc2a140078002027400890810aae001c2b48a3d29c619c486c8bff21aa153c2f3859d159e51da003c0070002033486390db2f3a288c8708c2510421edc5f684fd1b19001e00885570002027400380cd147a538cb519517041e431c86e90d917fe435487087470ea616743da88230c2e18b464740078aae28fc00380cd003e00040089081218e395486e90db21b2364c86586c7217a530c66f8907001646ac53f401f8022155c0668007147e00048638001013a2564840903f21b22ffc97340079efe000601e8007000600040298555003e01ac74e8e9b0df901ae001829e803f007c01e80530b26000c7da81531e61014e0618001003e00f400180cd00a60b1c8508fb5224245640f08d89127e2b140524053800e3f14000c03d0002007c00380532cd6031c0018277214244848b08d732271014e0358539003e000401e800300a615a4338808308ee42848b0807722b23134a3185b528e1020e2f586130c2e5cdc2d3950b00ed014e029826480d700f400f806b00ef000c13b90a1229e4584a3b9617068d01ae9ce800680a7007c01e8003019a11dc10382cf0006052c8508c4d22c100f6a8b8053000e00f42ab873b0002027403580770086150c47e83d90cb24ea44d2873b0aae54a4925898880ef001c029803d013a020c8e280970ca201dc6a64083800e014c343803d0aae1cec04186b90d7e025c2f8864f0ca61944498858f0f320fbc1f0871d02c637bc0a5921708a1025e2ab8752810701ac0298097000d01ae02980070d1a1a1c338803d0aae1cec000801f00d659ac063854311fa1964153864f0f321b844d28a231a9a0d5451a923129920ab41a793492246425428082c9322e58e477e406b80a6001c01e809d00d619446a6808300ee4712041c0070aae1cec029806b0ca21e643708d4d0c9e17cc3468687007a000404e80d12aaa0e641ce8023299248c4ada81b680d74d7c0034053aa2e001c02989a5000e155c39d80530a86000401e806b0d32027400f8083319223a4a9480431ace239464f88db14ee15e42ba8671041e1d9c04d8185032601d409e809e8107001c2ab873b0a86020c5c785792725020e0038053134a007c00385570e76014c2a18001007a01acb35868b157101d622885cb0baa3222035c5570e76150c0219529039a1a4441185eb0bda184ca078ad323ce04ec3b4924b0d3e00a4366927b1012351a029d517007a027406880530d32001c035873b0aae034a035c0530d32001c39d85571046014c035800729920e646a6873b0aae54a42a182e307d654ea029d517007a027406880070d221cec1e1801f03b24d2c33885572fd601ac029809d003e083c01e8007299203fc18a81b91f5a42640f08bc50baa07a2029c03d000e1cec04e806b041a014c94980d107325322035d51700d6027401e800700ea020c06840d390461da2041c6990aae1cec4118ecc80eb027400f820f007a001c001869109f64d2c0ec80d10aae1cec2a18bc30d2222ac3a683790f7a27bc4fa8a05133201d455c8769178223a44728bb908e22f1203ac3790aae1cec2a188ab1a020d142d088e911ca2ec45db8bb9178a103422184a280d7545c003806b184a1a62035c09d007a001c39d83c301a100f6061806b007a000401f80070e76155ca94801f2d8a01d4a8b80cd01064d2c0ec82a7146a628447e83d90a86492c327876918564e8c2d88c288107020c02e86b90d7e1cecc498930810700fc39d8083238a1da443d848f18425a34040872e810700fcc5086b90d7e286a03ad517000e00f403596c501a601d42ab873b04e2020c3b440d3aa2e001c0698109867a4712069c00700d601d404bc5570e76020e32c883e80eb155ca8583b70b8901ae003803d003e01ac0ec81e5000200fc39d80752a2e538c0668671010647143b488e510da1cbc29080811841020e00f81d92696027410780070aae1cec00086c10d7e020c0f08543012e027e1888456812f04f42e58c211c1e04245dd4083803e3dac84c98ad037101d639d855700ea00fcc5095290a86327cc998897113617ec072857530fa0484112935b050e1da203ad50b248e16cc55d85a680d700f400380832a2d017639d91c509261da202dc5570e7606bc571834d299100f6003873b0e32155c3208007013a007c10780cd0aae3094b5184fd146a016c0f0803d1771016e00f8f6b1b62027400f820f17fe2ee201ec18b05a5000600f800100ba00f4001859320ce000c1778af50a5e3cfa01ec0071f8a00f402d81d1003e000402e8003034e057404e820f018e13447a290b320ee44cc508912a80bb030c02dc00100b6007c01e81d52cce01d202dc007003e00f40ea8fc50002000c8338001000e007c01e81d3013a061402d80cd06b500f6000801f000600f4061815d00ba025c094906680bb001c13f803d8002001c001805d007a0e9c00f80070002017401e8151000601ac0ae809784ba419a035c0070002007c02e803d02a2))) (q (ReplayFast.packedGroup 6 0x531c92086e507e6000406583e302c2053452b83eb0cbe2c3c41d884d2426288c06985fd2a520964338951b03d606ac43d87e118d601ea035c14f0002001c065814d02a6288c06985fd0e76155ca9481932992213441d94c7161e197c40083f307d60f8c9208a5702c21b940db87e1051e01ac0648715052a008c63391ce819317f412c867100f603220c9c14f0002001c06581531446034c2fe85910aae1cec0c981a703b6150c17185f707e60f8c2d38161049a16ea0d3c00701a617f40a9814f0002064c1a681b515724d7a0c9d2130aae1cec19c96cd114a1d4c26284c304e62ae20a7c0010326054c0a780d30bfa07c492180071a9a00040a68a230b22069c25a84f907ce106c12b845a834f054c0a780d30bfa07c400381e5238a213439d85570f32353400080cb029a288c2c8833900920bdc3a982fd0a2e176410086712a3606ac0d3420185ee11746619123077e645c1ea8f4883e3001c0f2810883d729740d341e5829e001c39d85570f320004065814d2a521d9c0db828f156265840a78801000e1d9c0a680d3000202740f581e508e65b1a0f5c007029e1d9c56141e58e76155ca948799036e1d9c065828f156201ac4268cb11a9a17f4ac982630ea60dc410b94d30bb20a548f882590ce201ec0d3c1a72069032606485431aea17640d3d57d2a2a00c4770414f800e1cec2ab87991a9a0004065814d02a6288c06985fd0b2253243b48c63029e01249f5837105fe0bf428b819300fa13e420d82570b7501f615683bf00f9064e1269516829f2fdc00340d381a6054c003873b029e083400080cb0405053e0a9814f01a6001c511814d03c20bdc8aa82c92232456c41087b719d5058e353850c82a763e4000414f800e058c0698007029e318c8aa819302a6155c2314193800e034c2c88001029e07845118c630aae1cec1a691c5051e54a40678ab100d6545c129824d00f6173488c87b722b5062e2ab873b0f324904b6441638d82054e19c91c4829f1cec2ab952918c621d419c94ff32c104d61d59744800f001c0628000814306a42c4986726f1020e3e597c680cf065c2f08cd32dd9015e1459662804b155c51f8f28800f001c09a8000800f001c033814f029a0784656855701a600942a780010142015c2ce85251be6054c7948def02c6176c3a385d31e42020c78694c3120e26749ba87a28143153c0008f27222e451c026803106424b4c2ed86730a160a3448385d3212e0d543a391ab225e3434050414f80ce57140a68067000e04b40f0814f0315019e00385570002079406a81b9039600042ab80d529c6033c0dc816300622e3c3eb87cb272663442cd899b00ce012c00c91b30dc20a140c981a702921624a7e892103de446c487890b07760c844ed8903134201cc15e82c3270e1cb452f86ab103e0a543b085d7066a1d1c8b186711112490461341e5800207948b285292c390796069814d000207840c5804d0a5200c48ae9155223a561c2ed867329fa142c48385d320c642748d59135036610cccb29662831700040b18f291e5a3c643d981531d6a3c840e2832103161a5c79983631042214462d8d371bba1274121847d2cc50786065800083930354000414f839214a40a7911c839300042ab979d0d263c647958f2d1e660c8433c882100221d4c7798d93280607c47908ee103920d8c649828b04762e620e5d15f1ac2455a0dcd51713360064370855704a609341ef41a7a09a418496985db0ce6241c3a387a2832744648a983210a9e4bac146418b9e323ca40a983210f663ad46948f21066a05945328dc082c73cac79494fd1dc1054e79586731e51053e796915d009a4b4c48391ab2786004484e4007800e41d400040078002001c09ac68f2a2d001e0a68001000e40e4a718134800f0a140698e071c0a155c00083a5206a266c3708b8f0e8e083400c80672482001a0a6c0cf000104d60748129971e03fe3e5939481d30a143709387237a1c92069c0010d26545a003c7cb0fae1a5c61380071111020e023814d000f098c19a95f304890006001800121be000400387470aae020c86d875320fa02962ab86e10a321e64a9293b481070004820800780021d1c2ab8083019a431c0618f7f000e436c2b494e32d26435485e854b00ae501c48391ab133a46bc1aa8d4d0f3a1964369927921b1001e000809d0aae020c72886f3014a03343a9800721ae112c2ec8e511caa542c14285c50af219c432782ed2a2a169c81f83e707e600fc17a9518810701b400380010e8e155c86e80cd218e020c86d83a329c63dfc86a854b00ae034c85e9407121e241c4d191ab133a46bc1aa879d0f3e1b4c44685130b7a16742db90d914da4384a6a87b511a9034e000808321b6538c86a80570a960334863806d07463dfc4ac800721ae43743a3855701a6243c483898d235626748d78355187221c43ce90cb084a1b4c0d6885908ce144c1c185b71c95020e061800121ba033486387b3000e435c3a3809d1efe256404190bd328e501ca48928719be243c483852d06aa002c12d89db23560c4c18680a10ec20d4c870843313f62ffa041c001019a431c7bf90dd000e435c4ac80d30082098c3d98e511caa112ca8581eb0b46020c86581ad1c96170c72240d39caa2484048903f035a1b1c86540a58ea61d1ca94833904c6318c02099612b26471416e84130e36) (q (ReplayFast.packedGroup 6 0xcaa0b0cc4b0cf6090a051c001042e08043d787a92cce032c11285690b8a030c29c80a30c5618a41228ffb205240948108f5110ee44dc0d096650cf60582122c0010f5e0912051c201042e000411285690a72171406596670f521ebc3b98235047a090c05196650c4e0916439901c848700047fb423d80024052051c5c504761674051423b80024042051c67b014606f41078bf31919028e00080a3172a051c7f040a3814602046a4838119a108d60009018844b1ebc00086912039085e05d820d80024022103c2c50f810806000901301763ca20fec001202507de1fe83c11a0507c6414872e83d717dc2fc924b2dbe213443684672daa109496a41e58a86111433281e18be6210c2a141db83ee503a0e4c7af2df5071604891a52a2506d6a509227158906060da976d2e0610cc19a9589090231ac2a092ef03020f3c5eb419983464e741998198837331540fe41b380e233ba0d7c001204d06ae0d687dc834f164459941998bb2139489f41938d024c0a0b9c6d33209058e18e94fa82c3167462041538f520e44b199358829f646c310414d867e075c56386c881f706b407d413b8e661ea427a4129b17e2164267810913b20af44c5846b256504263d498bf099e549a081c33106cd03d66fe81b881cf538c06840778aba315403b407b8e8e540419f9529317601ea072c08b05060d9438040d3864a0b42064c2c300090286ad198fe813b1b74b6a407ba38a48c4a64406b90a21ed46c7405d83ba32bc27e8c2e809b133c42c8466800f3c647868f2f02ca3cb417b8d3e800703a4b338128800301740038001000601ac02680a100f6053489080c920ce02748848319280e0b0c292890b121a453c48189b10b8a09ec9ce86710d1e172c2ec95710c1245845728197109a44e43f290a0813b001c00180c920ce053402e809d02e50326035807b0142001c00080030a4a53f48a789f922c10286035800700060d7c0038003000221e48ac407b800e000400180c51f6901ae003800303c23cc2033c8510141017600080c5000e0004001805d109a01ac03d81e122d63cc48ac814d22424b4c48689b101a6419c064916123f2019c85040c9a5a6241c8d58031009a001c00080030ce6176c285966d27b203242e990a103be0d542a082892271034e969890d1362242c48183210062001c00181a905de100c307852b0a660a341c0928280f7001c00181e11e6201ec1af407585de41ca02ec003000e000403a805d0b8903268d580070002000cc0b966d14e2428203dc5530391017602e80070002000c03ad14f019603d2035c00708ed017633880030002001c34786970d263ed42a9805d04ae09341299949114217648ac916f2a2a0ab483393cf00e901760018001000e1a3c34b853b00ba4f3c34980cb049a094c7da806b00ea419c8ac81a90292040a03ac11d0ffa5cf43f78c2080d7001c103405d8a76001c00080030d2e228412b82ad22dd001e00080c500d6017400385570e7600042a1807b0e36545c3fc86930d1e1a5cb4697d51a0e01d408e407b8e76155c2a187692a2e1cec347869710561c7409d406b800237f4a8b80070aae01ac38d873b0a86000402e86930d2e01f4072807504a6047408d9221003a104a03ac1b3038a14da035c0070e76155c2a1806b014a2a34a8b806b000e1cec3b486bf0d72155ca94854300021a5c09d824d0d26341c02e8253023a0eccb6a82570e3e532403a833d27b60f8c99f82ad0332039c2e58531172d01d603580070e761da435f86b90aae54a4000824d0d26341c02e8253023a0eccb6a8243019e0274aa0807480d700046fe951700ba001c2ab873b00021a4c34b806b0366071403d8ab30ed101ee000806b00ba06cc00386970d26155c39d807b15c62ae49ce407b800e0174000806b03660714257406b800e000434b869300ba155c39d806b238a1da4129824300f604742a1807d9006341a03dc48f130e145492188c50ea501ae34b86930aae1cec129806b15c6425408e8d7d10121b94366406b8aae011c3628c21079a0a4403e405d800237f4003873b01a617f40a9805d00d601ec0648acb0ed1032639d820d0aae48646be407b8aae1cec645871d238a1da43fc871b067a2212035c001000e017406581530e76083406985fd0aae02740359517019e095c338824d04a6090c06491c50ed21cbc18a884d298e64e41a6814f00f50326a8b92130e7608342ab95290d821afc35c8049019204243b394c7156e0f8c1ed84948213484c2a1933f27520f8cb6a849b12e503262c89529151611242a18d670f2a1c7cb6a8bcd2a8101ae0a980070e760174106806b0ed2034c2fe8001021221348e283150196545c33880c9029f41640d681a914c2149482a40c9800e155c39d807b8a861764ad4905880d701740038d4d02a6034c2fe855700021b04a8b8257049a01ac03d807d88c6532203dd3eb0ece0bfc03e406b800e01740009517049a095c39d855701a617f4a94833d2f66105403d805d000e0004a8b873b0aae0cf436085430bb2532442686710196054c10680d320b260bcabe405d82a6001c2ab873b00ba01ac3b4814f2426531c92084c302c501ae2ab873b15c606bc631405d800e054c51180d30bfa164439d80010196053c0358769298e0fcc1f1816101920174921824d08b50326003873b0aae053c0a9806b0ed2) (ReplayFast.packedGroup 6 0x3bc14689df025102660ed80350aae1cec2a1807b01de026438c80c5029902660ed80c300f603bc1be821901322694a0780c70d564fac05b82c905be098416d82cf028a28e205bc219041e03bc07b819d077a2ed40eb955f016d075e10c815c81ef0864107911305a60bc489982c3028a061c0f1824f01ee0e245e1409983b600d403d80ef0132075a0edc0c50486076c01a8351299221ec8e280c50aae1cec2a195290e1a6234b6a869f0315076e01a873b15a207f401a807b033e0e641a894c9109a62e414a82ef0d0624a203dc21d006a155c39d854303b61c6439f807b0621076e10e81db060664dc13b421d83b608f401a85570e7e17f439d854300f60a8a050c68d052901eeb35807a812b155c39d9529012a028201ac0350521076e01a8291054618c450180c3051a59ac12b873b0aae150ca9499370a4a08eccb089a5014a2ae204dd917070a32941c48cb6806b031c01a4045998222c465f403581860a343a0833f008a010c04d8185162659ac06280ef041a090c1cd84cf03b609cc1eb876b0eda1a5416886ab109a096c01a82c3062e09f44a7894d131625842338a630719076e37981db0a4e08ea0edc33f0ee6154c78287412b960cb428e4045808a083419f87730e82031415182430ed61db4355884d02522a2424b887f052a0bbc0fe867f030e24a2094c2d105860a8c14f834b062e0d740024045867e1dcc02281da82130dec1be8129063e0c6c1cc82c3021208721cdc29f02da0a8a10ec29f02da4b1c10e82a28733030c146403b80760b0c0a2947b2601087610e82ee825304a418fc0c7041904a618f837d06f60b44094829e863f0b44061828d17ea1ea41be821906f6030c1518145063d0cbe0008272863f0a8c2fe859102ba0cba094c31f034a04a21bec0c504850dee061828d0116328c06381fd06f60df4168437b8186052c1bd820d2c0a1ea410c80c32e2a05747b443878a5208021bec0c70186022c65181fd051a08343d482c3063600d4061837d0296086412b82950d0a135c1ca896112c6240c4a080731ef208dc1bb804b0aa6146c1c1902f0aa10e0e0ef985717fd0df6061837bafba0dde1b1828c86e31a04100436da3d25cf4284872e86d31c6c23043678c52122c313401383760472007c013001e5d6a03bc07706cb14a413943638a4a08ea1afc19b03d10c8e1918c9486bb05144a78951124e2414c1b800904f50d3e32b95548003000478e434b80023e621a4c0011ce90d160008e268687000470c43398002387a19bc0011c410cce0008e2283eb00040fa433180024032195c0011ff50c960008e16862300047f1430380023f9217fc0011fb50bd60008fdc85e300047f542ef80023fb2175c0011fd10b7e0008fe685bb00047f742db80023ffa169c0011da50b460009002859f000480042c980023b42163c0011ff90ac60008ff2854f00047a742a380023f8214fc001201d0a6e0008ff4852b000480e42918002406a146c0011da90a26000901e850f0004805428580023fe213fc0011dad09de000902284e7000480b42718002401a132c0011fe10986000900484bb000470842598002389212bc0011c29094e0008e12844f0c74113424db16a373a113c67b1a8908869398846843b1a040a3803b0437162475842078f5a081a0c9d4a1121a25040c941198042006408c41f3810a024c2a3859d0ce6176c483890d12f659cc4d888d70c8a1cd439b938f0cea18342588ae129ad04965cb821f24ae04dc0f996650436355409282268437173c2e88ba483e732642ea8b4e824b000410f8b972cca195410e88111016200c40387c90fc618c492b83f707e60f9c09284b10442635412285d51ad237546ee83ab080a20d410d88950ee61bc439286f91bae1e0c6a7824d03e624e44a386d70d1e438a126c21902b5086e0008405143e289490a893b2b7e07cc69b82190436280462d4245974e22b45d24221896208845bc8ba7174a2e8cb1d84070e1e11b2110c001096217546b48dd51bba1014b1d8a1f144a485449d95bf03e634dc10c821b0442316c5008d8c844f15cc25442258b565f442d2966507ce1f2c417821fb1e217242e58ba4843b377c2ea8ba8842f22846de41618002599c2fe806d019a085c051817502c2087480e4161800203340ba85fd00da028c2b485390b8a599c0b088730c4e599433d8db70b3a404210ec77309ae223c33e8c9a82c317f403680a3042e1a440b041758002599c80a41618ad214e406180cb2cce058410e821f092200042b485390c4e599c06580c30a8a05840c285c50ee6021411a873306420244487890713b6279c8db97990fda08942f185e70bca05d4b328db70c7e4d646e4878506b24ec434e85111af2386c21541758c6605d2112c0012ea640420bac7330ad21514bcc85390c4e171406596670bc6179c2f286370c6a4d643c283590d3a05d4b328c8e82eb083c0ba81c3037a4c9c47a86b10cc6358c6bb83ab0855087e00085690a72599c06580c302c208740c28dc70922071433d8ffa838b0c840e2421d8186213443b84910002061471e81c520310586315862910c621dc2e2877302c2090c10e8225043e08a41139327297636445c08639257e3602113cc81169e09bc95f8c9d0c72323a112cd8304de4c9c29a85ad0c85087600084cf045608741138f4d19222e6c7ef820f0256))))) (q (q (q (ReplayFast.packedGroup 6 0x2f409dc0cb0519001e018800682330b0c09341038832648c1d740f38ff22202022c045119622fc67a40798ab215043c981e10cdd00be0f18220800b0a3409d8005000e00bc798828d0fce37cc6f780f30bee01e2079c02f1e620a3400380bf1e32001403d8ec501e63ca43f3873b004a3cac77981e31b1224fc4dc970d1e665e6c43a9497069a2ae405283471e4d03ce0028c25000f0a3405a828d02763cbc7628103004a3cac0798ef3000a00bc798828d0ab237cc6f7821903c6062497380071dc2073c13f8f192a0e241c486897b12825c3479988770d225524315884b0a8219ec1a38a07177e3c9c108828b2315040e0178f3106420c9c0ca40079e523b140128f2b0cee03cc779818903c6179c002802f1e620a344e092af111a3c3401c8093120e46a44bd816f0c9610942a381031e4e482c00340f39e5e00140128f2b005e3cc4146874706e62704b5492c7255e0044219888d1e323b147868f2917120c4c2ed81df03f2096c0118f030cee501c66f89071e5a25ec4cd86490b3a3c9a002c02f1e6200147948011051a02d405f80f3005e36e479840f3800a3ca414680b51d8a3c8405f8f19063a02f478180251e5600bc79885591bde2b643f3853f1de617640f18a0b1dc22b641b993c7138229ec591919d098a0844521850d025605aa002c28d017a3c0c79080b51d8a068405f8f19099e0c740128f2b005e3cc46f98def0bb619dc09496110ba62134487890d1e5e25444a087e7292e4b8c11c97250d56077c09e8ef30bee17e492595a31e5a3c3416280f3000a2e249978ee1077605dc08c41959ec63c6209dc0bd1e0500960178f31004a0a3405f8f1901223cbc05a8ec5017a3c0c0178f31271a5c6c79940fd938217d43308a7a812300bc798828d0fa21f9c0488a7b0cc22702048c28d005e3cc439d83d91be637bc03cc73b0ab20dcc9e3833d0f3a4714a6487d3036d00be146809101fa00bc100827f1e320a34045831d02763cbc05e8f032c2224344a081951e5662cc03c8ef2832b04ec797828d04fe3c640ca87af1e6602f4346821c832b04ec797827f1e3203f418e802f040206b4045843f051a15646f98def044a3c0c26787c11c1258441aa890f13ca26343a08f0d040e3cb40ca8f2b0e7e085c19483d9109a0764925955318a5065609d8f2f044a3c0c13f8f19005e080407e84cf035a38241aa89e51e1a081c796828d0ab21d042a1831d2c2224344d88941121e26346f98def14de19dc799972503d63bca09dc02f040203f413f813b1e3103f6017820104fe3c646f88ded051a37cc6f78f21017a02d47818ec5034603f40ca8f2f0f5207149c6832110ae213c7999611121e276c8db824f1a520cd47868a650d5a0934796424f851a02f478180b51d8a00bc100827f1e32065479783212c22241c9c68f330f5202140d18f210d1a09dc795975b307e09f4529424d866a21346258487091a11ec6c188f51aca35e4414882504ea109c66b898305e60e5c15489790ad64c7a0cacf21032a2a247994195851a02f478180b51d8a00bc10081952c2224344a0890f12ca03f40d18f2104fe3c642ac87af157e008c0548c5e832b0a3405a8ec5017a3c0c790802f040209fc78c83191e1a1d0454495a52636318c799827708e61ebc56040fd851a02f47818371005f0a340178091816a3b12017c28d01223bcc05e802e812303f4790827f1e320244797808b051a15646f98def02ce06541268f2b017a1a1c2f481c5109a18aca208f8503a509360488f2f0e6609fc78c82251e06541ca1b8906844b02f414640fd851a02f40488f2f0e6609fc78c8f03005e3bcca83890701fa50dc79540fd9e060244797827f1e3200bc7799507121624940c481c5109a51040d88581039e33647704091851a156438285ef1de602f4781827f1e32062414685590f2e3cac6128f211e020934786402f84fe3c6414685590bde00bc19087051e5d00be1468559003e3c0c6f9824f1e5e03f448797f30122023ca618ee1034200bc78692a71e425b941e681ff1b2a27c433686a1286503f61278f2f04fe3c643d4828d0ab23c0c3b989db12ca46dca8982890d5621341aa80fd1e6661c479097212dba3cac770815d044903f62f7828d0d22220c313862b1e4216040c281bd0f82024477082bd028e242c11389251e5629f407e8a5915b63c32144c27f1e321ea499096b51e42220c799427d83763b8213bc27d1d8a09fc13b8f1884ff02fc146427d816a0a3213bcef30ce23c0c13b82010d0e1a447958f330a9a5c344478cce84ef3bcc781818906f219c414685590bc209dc795868d1e661ebc26b938d1e5e1d042a1864f04fa16fcbc39225127e21344848c631b9e3c3213ecd81188613f4243848b227d09de0c486710a9a078c6c4893f13725bfc2d7938b056901e67628f03049e08040d18f2b043a093c1008ec51e0619c434c8a891e42133c18e961100f2344a127c28d0ab2292a112c88f126908761bc81da842f0f646d241dbb23a00d4068409d8fa221ec04e818a83af18c4287859d044a085a0a6c559114104a6b0891d52cfd016ebcd805b238903de33985590aaa03dc2a982890196149413f40f78ab215543398681050902de3d7989a813309145d4409599de33ac4568cec80f702d401ac0c7006a155c39d8543013217dc2fc8095041a0df40ed80c300f6) (q (ReplayFast.packedGroup 6 0x4417741418d02086a080c101124104fe17182ac824f07f42c482a281bb1f6c3e4859481b70a549c6823481b301b4100966704760a4411e829501460652050c2431bfa08f2039c55303720cba037c0092cce07f200ac1fd001301cc0f48015001201ba00bd6c50529002600480150332001414582a700620a4442887a72b2e005c8998261050e0d040678285293e068c341890f2afa276c2ec85e101b25eea00bc2910332001414582a700621e9cacb88510012028418a8017293e068c341890f2afa276c2ec85e12f76083406cc6ab0062527c486894104e60b44172829f05de573483f843303063aac15140a1852206643d388510e66001414582a1054d01ce148819905160a9c6bd801500df01bc050823c80df64a411e40179bfa090a004c01505220664399828b054e001401892d306421ea427a9283121e242c42b884f10a2276c4b28951120624943ad804b001249f4afd82c30d5a0e3c1ac8325002e09e4005807302964b4c48789650f5257ec161890b120600c4039840b06420e3c1ac873312a249f4025928310a213d426d89970286251a00bc0310802005c0d1814112ea07b44b489b72cb2161406c9300802f100426d8997132625b4b2c8017066637f412e4017928e013c09f400983320a443d4828b054e0c84399800525a6243c4ed875b0d56241c8d489e712ca00c4941885109ea0de400a801700121a74168826300de084c19a81fb01b60d54b81830b084a03742f0819726620bd46fe830281bb060484040db8f521cccb058391024e1e1c4c994ce80df0de46f3401786f206ac199400985220a2c00a8379054e00140cc83210e661ea427a92d3121e241c0f3896513b61d6c35580312506215c04282bf0a0a002499d839507220b2c1aa835901be084c132801700de23dc02789c30d6901be002828b054e066414887a900620c84399928325a6243c4ed875b12ca012c004933b10ae097c4e486b4802f037406c82d280130a2c1538199000a4b4c48382910e660afc2ee801506f20c843d484f5121e46a40f389650096242c48180312506005c0d184cb09aa01bc1bf829b11f205044a3893901b600240a98981240605c40fa41538346064a06dc5dd0a0a00c4042807311ee08b42b7957280df141419087a925a6243c4b2804b0e66276c3ad89e700624a0c4838085071e01bc12c8153139a274c47c80db12f909662828a1f144223e44a380db81b623da093c9cb143a054a00bc28b054e02140cc800525a6241c14882bf0bba5d4c19087a9121e2594025873313b61d6c4f380312506215c00b84a5094e4774093878680970d5c160838e802f066414887a9000a0a2c153803106421ccc94182bf05be00541bc92d3121e079c4ed875b1216240c4f3896511f20b6c4cb8993139e28740a9837f002e002406d80730816251a00bc29103320a2c153800500621ccc96989070a0a02142ee89490a8a5d4c4858911002e012c16741819bfa096419b818105b90b6e14881990e661ea414582a7000a13d496989070a0a02142ee89490a8a5d4c190890b120600c494188511222136c20582cb05b50b7e00a829103321ccc3d4828b054e001427a92d3120e141404285dd12921514ba98321121e276c3ad890b1206279c4b28031250621444888a1f139a26540a984db06fe102c16dc0730096002416742d3ae0607ec17f42cf8bba160c2b8859b0a3608ea15fc291051600541bc82a7000a066419087330f524b4c48781e713b61d6c0189283109e215c47f89c30a521ad214dc37f03d909961308dfd04c9084e8998dfd053507b626a891f02830504afc41538f521ccc0a98391071e1524bc841e7867206ae6fe80d0802b066414881ab0f520a2c15383210e660014969890f13b61d6c3558085120e51442828507002a15344f3979912a225940189283109e215c27a8253053e23fca7e8969054607ec16895fb0586084c13c41ab8522066414582a7000a0834167890d1362079c2ed80310ce606ac14f8631019e090ca7e81a303265b9c151987317fd079e0428733059e241ca288505001a141c48689b11216240c129832500620b4419380cf0486068c0a581932dce04a403981ed03ce161c42782bf27050b3ea5080cf048506660cc832e851b083418c82d081ef19c407b856883330a34339800505220a2c15382350a4a176c31880310476154c0cc820d01a23b6c14a8f09111e30343d788a105a20a7c18c8ca8833319cc01880cf0332090a146c235051a0b262928004851b0cbc11e823b0516156c6fe80d118aa36aa145c291051300d4084823483d314a400241918f6a0642007d38d0cee078ca838d131b1233ec0f48907137246a400796e30f4216d4324427f90a6071213ed32908fa4dca13bc6912a9109d63da944484b70814535424f84c64abc21e9372849b060c010929684731ed49414225a87e216a110c855063a1a0c02ac1a300aa183210ed8a30dbe557405e99490af2169c103871d151214d453b420788222bea0fcc5590a8507ae3a083d883af0cf4b424195911e075a0bbc9c106e62fec19e963d04964ca4011932e82d71bcc3468d710e0d02462fe86810812637c5c540258a5200940668090804b14a46fe8025048608ec01a85fd1bfa542cb62859f0b460a543408741273a0d6c381864f09fa0a7c0ec84d905dd04ee294813a827b) (ReplayFast.packedGroup 6 0x243c483884d0e8225944bd96730eea1db4322833d0f02581c14f4041800e3c24001403d819a0052012c84d00a9005600285250001000e139852300030004139823b000e000c39d80a526bd000e11d80250006032c00a4003804a000413985c5007a001cb62855318aa000c3a681fd04ae066401f950b25121b7c3a0939d0af20bb41528206807b00940038699057201ba012c007006a08ec2a982911496171434986910d0e2ffc020820f052a08f410680d10f5e223ca8582fb1939000601282910aae001c01e873b003e1bccbce80d52cce288c14a820f17fe0004066882119321edc106403d804a0a440fe823b0002001c06580cd2a164a242e282430dca19c401e83c5074900f60038035054e068c106873b0aae1bcc00182d1051a00e4a0382c5121e24344b289b131ea0a54c5b8a5d2afa182c42685810ed21b343e588092b5a169a012c03d070e08ec2a987730de6001c3a680030332009401f864c807b08ec2948003000e1dcc3798de9000900261908268800f0024039831f041a03341538007019e033400281750486000c31885250476154cc9882ef001f0624046922726090026039800f000609cc00482a7018a0a240e680c30522001401e846906c500260078273068608d412b80730012000c04580770086001494e890f13b6030434981c70a4a08ec07a82912a2646dc42686ab2f125ee4bdf858d26a5010e1a182570006032c121808700860a4401b829502621aec14f8db104fd010e0658243002228f4177823d2a0e050c021408784860b44a61890d1282021c1488011147a5e74177823d2e1a0a52043c37905a2530c48380390486000c01f806d04ae00dc0518733052a0f7414f82e1086e0bbca1b823c80ef0de40018315064238f4080988b068a1aec0d74073801207f2007c00f0276090a007c009000207f411a80cd0de60004291823b00e60bbc06182a7041a003ca83407380060044043400f841a0004291823b2a16166c10c80c3054e154c001890f001e08f4c98804305dd003e4b289db041a0c843d980030bd2003c38987c131ea0a7c14a804d839e5212021c90d1282241c4bd867b2e1a5cb414a979d0521003e8db8753052100260048001001e03e2004c235001e0a9c0628243001e0a9c18f800904e6003c153831b00e609b40018043018e030c0268005272646cc07482c302721aac07f85a72e32005a039c1090521013606183768013003c153800905a2155c04f80028013030c004400f801e033c00785fd04ae013400280090a4a01dc11d404d819a003e0078243001e013400480050006149411d80f506c901360658242801f083410c808b01ce01340d18085000608d406d82d1051a4e3401c8dcf121e241c48689db1362048c0398017047a176cb3f958d001e049c3a8829f05de5d6c0dd8a5280e71a040d1863d12e201cc14f884d0522049c11e88990d1a23c46938487188d049e148829f04a60c940d182190bfa000c2ed800f03e60bbc1e8823a82470b446e7890f13b600e411a8253064a1aac0b280ff00e6005c1488b8f047a07cc11d404d8d02083409181a30432022c2fe823506425844487890d13b626344a089b1024e0a7cac6804d2b6e296c11e842503be3984177412784ae0d0c00181fb0f621aac03982908247086404580e7800a002429285290476039c139410186620c64138405f8246088c223822904562d1a001c05f000607f202fc05f002e05140b8805f1bfa090c0ac82a7028a0a8c093810082e30334106415981860516151805f1bfa000c002815d028a16440ac8242828b000c2c882a3000a017c6fe815d02e205f40a2868d0ce200d401980030b122e340c08295046a067c599803510a21ed47588b9105d606fc4434181818e05c20bec05f0d1a00d46fe82c7065616240a48b8d0f6a031c158417180be37f40ae806f000a0a8c153817100be1a342aa863100061644050814b052a162406f8525171a22f411d8361172505c602f8dfd02ba00141518631000616440508159829664ba02fc00300be07f2093c1a901f3030c153405f8006049c151805f052208f433985db051203e20a1c59b0b3a542c11d405f847a0a8c0a18171054e031415180030b22049c1218147033e05644d591a9108e0bbc0b882a702fa0a7c063805f041905f606181bf02ba2cca0b8d83f06420c9c1a4820c828708f433985db0546000c0938235006a03e6a8782a680e70c848db402f830e00ba020c0cd00e5000e00182430d26171411d80cb059100de34881608007000c11a8035054e599c1518037000a066c11e8525005e08ecb5f82ee806f08d411e80cd006a0a9c0cd820d044e00bc14f8a4705dd000e1519667047a051c00180cd041a030c153819b006e561c113802f121a0a7c17789411106561414a40038546051cb33823d0cf60104139874d043200140ae803302860a9c084829101f2067414f80c72c0a000c1b140f981f207040638b371676083434887b50529050e019823d0432066c292802f011a08ec177890d0aa617bc4a096a32bb24b2c14a81df09a60a7c0e1817d07065f12020c041054e030c00040f9847a0864177820f17fe035c4238b27169a24bc8d481d10c46249449e829f16a603e422c823280830a8cb33819b02860a4450682d10002010437985230476154c32641438546599c11e819b005e))) (q (ReplayFast.packedGroup 6 0x12028c05101d301b4074405180a20b0c01c83191cf203d409696a322a2053426b914d04a6292c8a790970f5e0624576405180da451c02880e9817a41f2028c2c300720c64a50890f121603a44a8890304f6002c02882790fea0c6416194a1121e2544b50890d1282242c481803901de037c5278e7b0996135447d81ec84eb07740ec804714f101160228b0a806b00c418c803482ef05dc04b414da5a6476413a403581d2373a001c035000500060a68000829f00d40a7421d800200d410e41db806a076a0fcc1f90001093e127800084b7096c0004287806a4a2a07ec0fd00010a16518800082ef05dc000427d84fa00020fbc1f700010a06c2a800084ff00d4922405d806a0172139ca49000109c652c800084db204c000426987960002132cd53000109869b9800084bf315c000425d86ea000212ccbdf0001095e01a8ae884a714fc000424d94f60002122c0351469090e9578000847b00d4310423b806a14d211ac03517d908ce9a78000845b304c000422ba65e0002114cc110001089e01a8d22844700d46cf421b95fa000210bcd030001084e01a8ccc841f0eb4000420d806a0cea105c0351cc9082601a9112840b00d48914203806a63aa100d91d000107fe01a98e283fb614c00041f5841200020f9cea7000107a6875800083cf10d400041e5a62600020e6d28d0001071e94b80008383482c00041bfabfa00020dcd4ad000106be95180008357270400041a997120002057c0af000102a6054800080c7018c000406180c200020d3c5650001067e01a911e833b00d47cb4199806a431a0cbc0351cd1065601a911a832700d488c4187806a41320c0c035224105f601a908a82eb0dac000417186e600020b0c03509f9056601a84fe828b00d488e4143806a0d4a0a0c36f000104ee01a9116827300d417c4131806a0bca02cc059000104a601a82f6824f00d48784123840a0002084c20b0001029e0538000815702ac00040ad815a0002080c563000103e62af800081eb1564000406580ca0002074c90f2cea242a021c04301d22ebc4658b8681d322c445f8b8481cf4ccc0004015806a005206dc03507ca0fc427f40d987f60fd410840d596722cec3a88b3e81a7471439d84890ed10156c588055121903469948000819f00040559564819b00d486389591efd032e4578244818f1a14c6540c58002156434385e903c902f605e800081871534447867d2e9903061f39438817f22a44218a84817700042fa8205097e093490040b5b1460002051cbdd17c2028c46588c31b19028e5f08d8f11a23772050cbcf17c9027eaae800081274ec4b318b210f8e52ea048c00107ce0fcc0ff8d0280270f1c00940878062024ca50863a80eb19cc2ed807480f31a1433c90e480ef06b403ac0311b5d010e5d08b9f11662dfa01bc001016a00046fe804303aa054401b80bb000a0574029806680df000432889c080cf1644c6f8b3280a7052c0a48f54808700dc003803c806f000401b8001008602ec00240439bfa010c3448dfd0086435c6fe804300a637f4149808b03aa01b40ae81a68087000404585631bfa019c34081a300860754039800502ba052c0c980df00de2cdc01a81df00ca4a34346851b1676193c32a81f9168222f4891838906022caa039c0bb000101be0d186811bfa01b4018814b01be5284292815d006a243459b894113621a3459d806f209e5e1c836406f8d0216240a0861111921582021c001006f022c6fe82050bea1ce4020803701160004102928d0bea010c0fc40678002022c03382050bea02ec0fc8203251a010ec8e868d0612010a033c0352232000405d800120be051c6fe808b03aa0a4c002815d0a5214942c8914722aa2ccc90580750b862cdc346915b0f5e2cea021c0010e72010432a8671007a17d40fc80bb1bfa057400282051cc210fc3a0804280ab052c20740438002081496b8185006a059c6fe86310086437486390d721c240fc1908066808716440a5804316922e345c98b7b096220e4a6e8981143e224c44a87af0f4e447a021c14b31c6010c8ab915b093e4b4a021c0df0b12135c8344041800217d40fc82050ac6525433780790d1a12fc98a403d8002637c01a87390b2202ec6fe815d000a3ed47bf814b1f2e3eb401e8b8d0d1a352a01ec15d01223dfa01bc13314e6615201ac0bf0001009627084ea802f00042b185e90d0e4a6443b886b0b3e079200ad0ef01a5001e05a8000800736e4000c0150196090c0008007004a000c3e8823c8007000c000802503fa28f411e40038002001c00a8003004a545c33880cd0e7600d41538257041a08f417780170bc2088414f8aab051a015442687690d721afc49840018c62001c00a80cb000200d4153803d048600dc1778bff068e36244dc4037800e000c01e8035054e005401286310196090c12b81a32a2e00dc34c85570e7654a42a185f70bf20a049258315292e2134094403d83fa00de0038015004a032c0668001006a0a9cbce8011041a090c14a82ef068e61acb8640258006001c01a82a70686095c01e8037047a02842aa9667325207f433887411e12117c2a1828d042e17640124037802a032c00a803d052201b4000850f04860104100803702c2159c06c4041800e090c33d803d006a0a9c00a8143041a000414885490a0602142ed81a300820b441468dcf0252) (q (ReplayFast.packedGroup 6 0x1ee400240e387c20fac0ac40dd8e3603ca06bc12f019f108c3dc4091a1ba1ea486f406f8e420abc210813080cf2e140388cbe80a72dfc0388cb68027037410c806f01ae03fc03781850432003c2678f9f09ae3edc264805303da052c0338e0701c638140f680f50a52027c05a8fb10dbe1b8c3708093019e024412f93af0b4e004c41496d70f96347c47788752f4503fe7d6821900a6003c0f6814b00ce14a47d7806f01ba3ec40c281a501ae07047cf80e31f6a033c2a681cd04ca077c4df8945046d037682b81ec80df07b416a8faf1f5a07b40378f6b20ae03740e0854d1f6901be7d78fad03da052c82b81c11f6a01bc2a681cd013e077c2cd824881bb052c82b81e30492166c04f406f86aa08647d78fb50a9a3eb42ed8e0500a6003c0f6814b00ce381c0378943127a279c4bd85251f560a4c05a81731f6501be05581ed149e5ccc7cf406783da1644c6f8139171a2e2c34c82d90a5214940338fb11f5607740e08fb50f522a247d940538d0219ec7e0401583da01bc2fa8123024e083c39c81671bfa03fc0a781fd030605a4af8813900a6006c0108027028a071c4518285008209c400a886f25dd00567e288ab050a57c40a286872882301c06e8cbd0a120c043f18299002a2d8c5a28b6116d612ac2268b6724d503fe03780ff06120ca207fc06f041e17d40918127020210e410b8289044a107c2119667006e06bc08680af00320f940e6873903f24bc402083070de2556493780fe844b01bc21c9667006e08941838328844b01bc0918101015e008c00c820f0bea049c10b83e5012207340718739061a1d2402086f10b52495c08f9923082e0f2407fc0ff0e4e04b20bec5e90d0e05f468e82850bd21a1c0be8843012e21cc222406facce37f49a581d9044a01bc11d816103da08a4346823302962cdc34098b71f8d08ce6fe98b71f0d08c60a58b3080df3eb4112800f1bfa07649a58f7f04623ed4037809684631a0461684cf1f3d08a620d87b8844b37f47bf8dfd269607640078f9f099e5b147db81610f5e30ba0a7c123029d085607a81ed00a604e450c403db0061ce410a803c826f098c19a80ab026e0c2cb818269085a167c108415d816a0704036c33504c637e2024c06d009104e6036815c826301b409c412980da04c201fc06d0251001601f800480b3016400242098c0e5e520ffd94f06d900a629c8028827f22ac09f41e1ad1e063a049c8190125027604e809683b709440e640cb909a032a0a7cdfd1cc10206040814e80e701cc0ed40a58a82029207cc0f91bf506ee0808ca68373365c007419fac12003a0cec0f9111502461f780908333236412040bb817648ea03ec61900f9065e03d8d74832b069c658419381ea5a8a0c3c063057506060d3879c82fb040433241698bea096a0a2c10103c104ee0b89318824f040494d411783d23ab208ac2cd001d041e0f48e7c8207036c11181be81a30344237826081af3dac7bf818d0505015e25c841902b1013621981bb00ae53ca016c74118e9003e0398005027605140c980f5005a06540398007000a067401880bd03320134525800e809b02f40cc8007033a01cc0028031005a0654026800f801e05f2026c19f017a06640a28193009a001c0ce8073000a00c40168195254e077c33d814b07525b74104404d828a064c06b804d000e06742f78187041205140c980f5012e1c140c0819f02d25a8c10240d7830e00b406b8194809b061c0168195009a035e0be80d7000e02f4039819d033200140189574809b00b40a281930db6027a016c065028a064c07a8dfd0d0e0a142f480730332001401681cd2be206e411480070eae071c0f088a30b460674018804d030e066c081820910ee220ca20817d0b02502cb3d4103828a064c07a95f103c217a43ab88a3033a01340cb820b10b6061c0a2819301ea57c40f085e90d0e06e46fe8199050a065c1059441180e160406e83230a12049c1198309060205d40818296809b05140c985e901ea065c105804d1f065102026c145032617a407a81970416216a016cdfd033205140c98073000a052c2f4806501ea065c10581df024605f4003819d00620624046890d128208c41178685099208140ff8187009a0824726902f087a00b43128224805b17a414286872882045c1d78107022a0c1401641ff8312052c018808d121a2504118890b124a170c66c414580e600140a2813b8a4a04ea0a2c28d028a1ccc003819d017a06640398005294224344d8828b12f617f404f8295032a19dcac6854d2dce50dc104826502fa491c0ff829b8376033a14ad6c50bfa00dc05e8199000e06740d18073000a5284486894123720a344d88205048a659cc01817c828b06040a28291038204ea148c073059105160398005028a0a44293813a852301940c08007033a02f40cc8073000a054c0ef822a851b001c0ce80bd033201cc002852502a604ec0ef8065051a08ac0c0428d817a066403980050a4a04ec340819f051625ec2fe819704160a440ca85db0a9a0a34149c5c5013e1a642cd8645111a1d0410e4291817a0664003819d00e60014292813b0346528448689412372067c0cb820b061e0a44b6280b5013e091436f859f067a1f84925887b0ee10a460398005051b14a40a2428b800e067448380bd033252840f642898e8207e2028c073000e416402881ed80e6) (ReplayFast.packedGroup 6 0x7b47d780811ed617bc04485251f56027c0ce93af011a1a44314408d800e3ebc05e80291f663ed410a8fb6811303d400080071f5e02047b585ef25e2007c0018fb51c0e02f47bf800f000a5b7451d80931f3e1e4426786911f6e05840e44081800e000405e81ed1efe000c7da814b001e078c2928fab2fba3edcbc1986b0185004616a81ec800702f40f6800700023dfc0a580291f6605c43a3809700220a142f685251f5602940e68fb11e1e0304127811501c204a46ce816516b50006000808d0e8e004414280030312022484d4003811a00440038029000602f405488ab011a00443a38285017205c4007800109ae07b45e68081046102e60b0822301a242a4011822a811b02a44558005011a40bc2a880c4811b000405481ed0062003c014808922be4584190929d0f6a0534399890d07ba0af416189412266440caa6972703364182044c001015207b4018800f000e02f4014808901d64b4c0b1808d0172328484f40eb800202a400781ed0052243c4868965128203ac0cd81a102961494bc181df020a427c84b83212d6a0d540e64105a54e4a3c82940eb801e55340f6408983125f5cb864001815222ac00380f5017a07b401480cd21ba4a74487890713b603ac8408001020a437c3999443109a06c486c88a10cf2223c5828088820b02f40f680970a4a43540528fc8800300a405e90dd115607b4343852521aa00040b8874703b5000686c800f0f6a22ac86f80010e66223c58e808881d7001c05e80cd03da00a486e929d121e276c00780a90f6a22ac01880f50bde007c008873121be4a0cbe6884d219606c4a7990d9027205cc3c440a98152049a05fd0e10a4a5f7486a40a9800e02f40f680a9027205cc05f80eb19d2041459b86870d22458a082c6712a2e02f405480eb017e07b40b98031001e00a408285e920c2457c6da890b0b860522082c67101d602fc054862b020a21dc0589162820b07b405e8173000e33a409c86710c5218ac4018cbd166a1604014819f3162242c486894102be05f40ab40eb83da02f405481730272001c00280f5005217bc00f8011022e4bc408286710c52532ca3480eb0aee580c183819f165502fe0f680bd015205cc09c80bf0022045c33d8104822f066c0d090691106414a082c00f00522cdc348916d22de1ea459d40bf83da02f405481730272001c67480bf03c605a205fc007017a02a4674867b03da02f40b98139000e00a40b38116815300a4054819322d902a6002902f03da003c07a80bd06424a74483890d235225040d7812f01520364348887704ee212c3158a3b017e09ac2ec81df0156029c78780c1020a0c4cad98129084a050c84d814b0cf6046a0a1c18902dd046e5ac974716dd0366851930722c502fe05481ed001e0c8494e812f121a25040d78005205e03d42c68a3b0a86184c88a8525029602fc08881710486073406c4111a1424c1c8b040bf801e0c8494e890f12ca03d400487a90d5607ec05f806501b3014487f40bf815e04141aa92c900bd02a60f6800f06424a74097890d128206bc06c80a9001e0c840f6929d121a250448789db000a40bc07a80bd023608ac05780bf02860444a89411b80420064030987d0f72046a0a1c00f064207b494e890d1282243c4b28907010a0d540b880bf0f525d4c1c89321048a5f7489740bf801e44e485098b322c102a6002902f000e03d405e80290b1a28ec2a186190c2644549a986c9028605e40a08171015205d405f81f7020a017c0b0841d11d905e607a85430bda001c05e81ed005202bc14387d500c2536c1f187b900bd0366002902f000e03d405e802903be02ac0d280d902f228eca5341798a8605e414341af800a003c07a81ed0bde5b7495392f103be06943c8812f10950696338869115e244ea0b9c14b0d1105a633d90a302cf1a4459b415f924a07b401880bd028e052c0f68031001e55340a49031260a41820a4c9252cf2064c8514147a1021a24a12903e825f1494083412b8a4a44ba08bc20522da41a47db814706420d7a086c4c7042d038609587b8805330947e28149025e064c10c8161021a045c419802901c207b20a4c12f0326043407a811707c60b8c0f6821902c25b7c8f182ad01c104360868817000a03d408b8a4d2dbd04be0979667027f02f486c412f822e0014097810d102e1d0461f81f8825f049c1008631025d00a607a813f055a13142618001113e073439d8097005252c2097c0bd0d22058407a81170e8220ac00f813f055a13141268000824f080434880bd21c1045e10086150511043605e82010326599c0b08741000a094c00081ed01ea208c0fc82ad0ed254ec292811681ff04ac06740038486000a01ec03d0029001610081ed000a02f434883eb0d0e1f6445283e107de1ee41f581590f9a20bc1058e511d42052c26b8b87170222d45c14005841600140c280bd000e07b407f810d1c0a3a047288031056a037c74484d70d1a3a82086c0ff03da02f41f083ef0f72306c7408e51029612b207fc201017a001c0f684ef07c20fb407f83ef0f720ee460d83b3023e011c0948019000a1f343ef83b501ea027c05a98d1126e193c34680af2de207e441786a531265e8a002c0bd000903fe74085891c6100161dc83b307de0f8460d8005000e07b471883e107de0ee41d98c1b000a057c74082d90292610a002c11d0242)))) (q (q (ReplayFast.packedGroup 6 0xb8c02f80a280ff22840e380a880df01bc05a404583da003c00b82bd000e01c403f8089008902361f883e302610226016804080ff0c840a6407180023eb2029c00121ad01160009156808301140008041000e02f49a581d9046a30b461988c7185d011605e8045046a00040208007017a4d2c0ec8017115630cc61788c1115e30c461a8421314e195461485b1185501160008044808300040208201008b22ac05e869880870fc41f181288083000400b88ab1bfa07b4003814f0e7212fc02082ad084201bcb9e80d7279e20bc05a87cb026616a414083f704ea04a200bc0bd03da000400b8043055a22ac022869901ea194402f80d9012e0fc40444045802e028c021c04303da22ac11180170452014c022809480a7005c029807100fe23044578cf280ff005c678405380a62ebc45a8baa80a723044578bac8087010c45584b901ea014c0b04079800200da02fc655013d014e054822b00460342022c0710131010e0f68043008a22ac13f841b002e014c02f8b5f01962d7202fc001008622ac02f869880cf068c0da405f814e0d3c0a584f680a7010c00b8071008a22ac13f841b015602640298381001d014e5b88b73115a2dd2022c0ad1156196c5914043915609fc20d8017008601c40228b9f173a23045cd4045808a2eac4668ba6808b231c4618ba48087005c04988ab096e09fc20d82230086048ca8b974e808701fc1084017800222ac07a81ed017a001c03393cf008a01e4021805300be005c06d8223083a02940ad8229096620bcc5380af039a4b543e587e30ff6008400c80230b4a1bc408f8313061602cc2a0802f180a31446208c4917aa313c60b8c47186e20d42b687830269005e45580450086014c033801680bf22ac02280430356014e90981a929dd010e05e804500f2019c0f688ab01fe017c02191e1013e13dc061805280bf107413f4043808607b2022c067017a07b445580bf00be03fc0468043808a01c4021408d8246042400380bd03da22ac1258289011a003c26b868500a5017e45580bd00ce07b407a80c10172017c05440c389ae003a02fc8ab017a02fc00381ed0e8e05c439c81a9045608b48ce802308460c3423d833d00be023205cc8ab017a019c05f80b8818303d41f18141314e02bc0108019018902fe111841d041a029413f882f0cd209cc3ff40b980ce02f40f68045018619a2050c263066a06fa00bc0a1002d019e00088ab0172332c05e81ed01ea20cc8f5869907c6036403340b98002001c05e81ed01ea22ac05f96df0d32039405280d90172108c033c0c100ce232445e95d68173000445580f5017a1a6400380bf2dbe039406c81ab0e52001405c882f198e05d40f080eb8b46027a072d3cf07e20f8c0a0810904e620bc05781e1004650cc11340bf801e000445587fb2d1a02f407a882f2e821a641f180d9018202fc03340d981521d1c32c40cf84ba092c05740c183da019c06088b303662ea2063c00f0f6e1ebc8b340c580020fcc9e780cf023e00da061c07101ae010a050c8bb014103065d3807119d902fe464838b117a33d2033c06703d902e645580bd014a07b400280f5102e085c053834f01fe02f40f6800f09ee135c033cc7b00ce22bc058cb8100e232ea054c2e3028a228a052c41d02b1024e5f38b2480f319fc0008078811b00047bf86032102435ca6a80e512fd00ce00087c50f9e2202017c001030a03b2014cd111171007e1f483f502b1005e00b80a1119622fc6f04017814236444588d8e8003005c04681ed001e000401481d1039e070c7ad8f6b005e3ebc2f486870066007c7db403383da00cc05e8001039e04e4046814b030a1a1426b954d16fe24fc1b389230b0259ea014c08d03da005c00081850052064c0038fb30296003c00a8f9f1f6e3ebc29480c710a63ec44a189a3088214947da81c11f55007ebee9056802f02340f6800f00020614014808b002e007c0cf98b1121a2504292954d229a5f748b6401f811a00a400b8001039e070c832909f005e08fa00bc1ed017a000400f81cf02e6070c00792d3121a25044858907235200c40468185000a1494aa68529012645a4834915101b205240e080810b02005ca20409383da02f400081cf02e6070c0468877012605242c094412fba425c423914881275f7482e401f801e07b4969890d128202340008185003e1494aa6809281230c84078401f8002007c0de800f03da4b4c4868941121e2594190808d030a052caa68529012245a489a909d099e62cc136822f22ba1ea40ef8990812300040c2800f011a07b4aa6814b03825f74122916f0f5209b200fc00f03da4b4c4868941011a00040c2801f0a4a553482e97dd20d1007e000808b017a074c0f68091025603d400f8731001e06440f685250127064c8a84091800207b400792d3121a2504046818501225534bee913a8123003c0f692d3121a25040468cc90ce20802046c00101ea02f40f68029001e43740038f7f011a070c00f81bd21961cc481f8191017d023605e81ed09ee02f400380cd03da3dfc01490dd001e4a744858925121e279c4ed86030002061405a86d3011a436c0e097dd0122437c8708733038a5f3442690cb039e051c2c094412ad24362046c52903d902260c7812c81031b7c05a400383562c8c90981a88003001c00280010006020481780b10029020600380010006) (q (ReplayFast.packedGroup 6 0x7405188ab002e00cc0418019090a122407a8005017a036c111801f004209a46d04021a9ca0a5c68280ae803f005c2398489003202ac966401d8032005c5f88019069a005c43d88691156007455586c1017a1dac39e801f05d2342200fc1e90089007600e8019069a01ec00b88ab051200841478ad50002005c2ec801f03da003c05e8005109a00a422e86710046065c4ac8cff09ae3acc8be8867039245e2011c00108ba19c400b884d00465a9c29380b5019a3eac67f914680471edc08a8c6c80430a242a08019069a1daa00fc1ed000a03d400b88ab103248ec900807f011a382c988401d800200641a680171156025c39d91c5000a02f4a95886700b6166434c82591bb5006600c81ab003d006600f800f02e2000401188190032001c05e8005003e07b40d380171156009c04b80cf00420184031802f2d920f8c00e849300d20752017c0010e76060443d80970092206400287d10be2044c32e95770d3e1b74a5c80d3007e0162013c0010046006400380bd003e07b400b88ab21ea0664017802700ae010ca63806b11a619643c7872480d7000423f81e503a9009e000801f005e005c0cc88ab21ea006439580270f1e1224bf4402f8032007c0f68017007e009c24484730275008e0078001002e22ac0378083000a028c58c883b1102201401781990032007c0d380270046005c469811d234208f403180ae805f005c455848b0972084c08e4027979a008e249847f0275007640c83fd025212e45e64019803e005c04b807d0002007c00e806b002e1d9c43d873b08fa123c05e8007000a00640118d4d032a02ac16c8001030a001c05e80171156598c08e823d24da1cbca8d82468047000404b8185034e005c45580cf2b561e543e8811302a25ed49d040198002061400380bd00420064053817b0a790076000801700d611f42478185000e02f4002801f034e22ac04180a304fa05c40d580270046007458c80cf024200ba035c001000e02f4002801f002e22ac0378083014604ec21981ab08f22c64035406f82ee007a014c0291a2a34f44678d3880d700040c281512f6a09f2034d1c5013a06dc0c5401f803e07b2020ccff0bb20a2200fc001115602f400f8699040100b60008007017a07540a8895a803f000401680171156040403490f5003e0374397401f80d2028c01680411bfa007c03583e50dda02d40964069805a01046fe801f000a040400b886910f6075c42e85f10fc21a7c05a801703ae1d9c01680411bfa007c43480050ec6040442e85f11d8e22ac8f18068808b001402285c4803f22ac40d8817003e003c3969917018e31b2035c017115646fc00b806b08fa22ac6fe86cf000a0404020802d00de0cf404980e7021a07d40c380a701460222037c06b000a0404011826703ea0bf4057406b80020014020802d002e22ac0358023013243d404980a10146029439580951bfa0404455806e814b00740138aa7056609cc1fe40a38002005c4558ee281430e8400b409980d6005c434887b000a07ac8e5406b800a00b400b88ab00d6024c14487410be21f4c90880eb00d1024e00b88ab237e0404000801711565ea454e87c901f204b2035c0051bfa22ac0818001012601ac00b88ab01324d740794099802e01ac020802d2f5202566fe8101002e22ac22e83690f72080c10f4093800201ac0028dfd0202010401680171156150441e80f3037e040c07392f100c6061c057808981121bac1a7845c81135ea400b406b8e82005c43d8869000a22ac1ec87d30fc24844035806880df09fc0ad80ae80d7001405a86e7037d01a6020802d001e031cc8b80010652001c6fe80170ed633ac15b8cef18da22dc2458cd717b605ac1234041802e22ac41d84bf221a4b5402040598002123c2498bcd02a201f409040418002206400b88ab247637f490083eb038e001c0078019004220ec886826f017600b4020848f092601640418b19024205445e6405990f61d941ec87e0808322ac00b920107e248ec0e3881907e60fac1f18023037d00b600b88ab005a48ec90081c707e20f8c0948058805b02f4020841f084207b401f802d001e22ac1f483e1002e21a443d8201008a01a43d7812480d30a448a740458002020404f89850fc100b60008007057a00b41aa800f008a300c02f87af071e257c4eb915715ae005a02fc00122b1011600381ed008a017c3da80691efe477c8624069800e4e347da405f83da43b47ea911109ae528418c8dcc808b001c3d7804500be135c1c9895f121252847d9405f800e3dfc05b90c2808b001c00b884d0e6601147bf89590c0608e2022c0070f5e005c42684d70726257c4eb81b9288500b600080171156020c0168041084203d41f281ed007e011422e8a9d0f921bc404f89370399011600088ab002e43d4392404183da00fc09482a9055600041fc83f107da0fdc00b88ab00820cf423e808321ea4c7c3fc88e68083000400b83f107da0fdc455821b2eea43d407988e6805b22ac20c802d01b604a40f6402d802e11cc2448419027a04a415482ab0615005e05e88ab005a007c06d8161002e106411180e303da0284094402d808a0104016805e808b003c03784d700d6011202fc06903da017c003905080d301140f6806f00d2003a037c1ed00be03a2022c001017a011486b405f83da03d400b88ab00ca01bc156807f04ba) (ReplayFast.packedGroup 6 0x660018fb6802f00040068525002e07cc8a389a900060014000915b01025b1404f82890e8200642bc821d108a17ea00cc00505121d04b6a85f70d7e081a00bc00d0a4a002c05e800f01be256486a929d121e259400b81df039a0d541c681150586436c78490bc802f000c005800f01be256494e890712f6438429490db03825b1407b809f21be43642cd943c802300142d180250041003600680bd21b90036000800b001a037c8ab400d800e3eca005c001004610fc00b81ed0296001c00f801d01de003c26a80110032454c2929147004e2a240008003001e44041618fad063200c404291572986307c48789071216325c4ed89511206070413d915900160034a898279021e00aa013c001002207b4292914700460074294815d22a90066000801103da26a40008011004607b4742801f0992008481d40118002008c00381ed003e005c26480190026381c008802120ad004600c80070021006601181ed003a005c0a981df0a520064013915d03c65ccc84e4027802e07b4a5085290032132400f8681121a26c400e802330064274b76884d293a1a340a981df0a4a452c0e680651282041c007814b041258acbaf8027322e00fc04d810b16b1009e16b9167000a03d40138a8922c9009e02381cd001e002435582732e8605d40fb4019802e07b4a508529121a26c44a0890f13ce25940a981df0a4a041c0188681001e008c0a5801f003a001407a84c9004e014487f8a55229a0c8401491490d1a600c84b96ed15ba213442b820911e220a44468899113a085c8a783550f520064004402983460ad40f185812dae425a013c01f002e07b4a50890d1282243c4f3896502a6077c29281070d02008c00e80050432132401081cd03820d5405a809f0da6491c544802700520a6c08840298002003c19087a9001264141c786ab057a0b0c0ff872f2206035caa740278b365284483897b22be45acb96804d213d008e000800703da007c00280170432005400784cf226239cc34085252942054c897890f120e077c4f3897b039a14a41aa9135038244e405a86d32d8a44cc2ed99050a9a0a4c89b401580020052010c0b50dc6027c04080050b3e2194010401f8006005c00e824502da3edc0008003002e007400f82050996133c26a80ef22b63a8c74f910b03460c64a038039121e242c4a8890303da052c161827b006a002c0278ef504f1007e00f80030522454200fc0b5003a005c122806d002e090c122401d8002005c00e800f099e008c00f8079004e00a4544913080530004001802303da00c400b949f121a26c448589251206007c10c801d000e003c2678079004e0804338814b05b200a42c4951503de00ec0bf861080532a2482940278002072a00fc01703da007c01180270052070405a86d3005a000400783210062023c48789e7043200dc0a9813903be07341aa802f20ce53f48b0402f8002164400787a9320a0b9c5c6402d800200a400f809f038202040f4800f00460c8400b81ed0062023c48680271282133c10c800705b20074002913122b21ea42c88139171a2cec5b4821f006e50c40ea847b104a491c543402983da32ac00081ed2076008c0f68525000200dca7e9148804f07b40a580168047005c0038001006e004a00fc1ed0a52001c7d8800122aa418c01b8a26803b000c00e80071f6d00760008003003a00dc8b1401d800641a400080030afd005e05e80168033012c39993590f0e0e3c2a48118802f005c0f6800f003213244ac929d121e241c4ed89e712f6007c27b80010006438486b809f016a1b4c0e086e321be007486e9513109a008486c86730a9a64141aa82648043001434685a304a9007e7e481ec803b000c54490e08033003c00380030002435c00c90e10d1a43642ed867103da432c7bf80cd0ba601dc04390dd109a116448789512dbe318c35580c92179006e00190e0803307b403980071efe2564865929d121e24344ed89b100a64374c5f90df21ba21640038f7f035a01d407d90d90e72420200bc0071efd000e00c801f0002006c04580171156006444380f503da02f40b0871b24420074001800f0046243c4c68021226606b418e95b9084a009c033822103be17640fc96f11d75009e00e813f0043000c011890d1362006c00b8019017a2134bc68a6f2195000e000801d002e006445580f5017a07b400d884d001e435c898915302c6243c4d184410006456200ec0bd003a014c0078001003a18c40f6801b0032079c010825700a900760008017003222ac44381ed00362134007801d0f5e009c3418040804f006405e90df01fa025a011c01b03da00c405e808b253a527c066401d803607b4007801d1bc657ea00ec001002e006445580f5110e1c6c44287f9244248c405e8161003a006c045874d00ba362c6af8d8d01de1fac4b789bd0d6500860008017115600640dd8886803b007400c801f817a08d200ec001002e006445580f50e3622143fc9231001e1edc05e8161163d006e0008019017a001c7bf8015802a004a00cc0bd00320cd4000801d0032005c455801b100a008200dc0010046007c00e8019002e22aca7281fb0e96098c12180f3053a006c0138029005a5624b8184330a8202ac0c140298002137c0008019004607ec01b4027802e22ac91d81c72401008e000801d0032005c455880100431d2c440401f8002))) (q (ReplayFast.packedGroup 3 0x4b4c004890f0d5625940108023057a0d540f881cd01c200b425b800a8007001c292801f0006003c017800d00e2004c9698321004a243c0e0808113b6259405e80b5013e017c02986e30f52544c004802b0042008c42686ab003a0af41aa81f10e5e073401880d7000a00cc013814b01a90036006801700f6006401c8a89002900e603d8037817a3dfa005c00b0161004e0058090800300040094005800a04da01ac00b01bd00ce0008dac8063001412f402f800207ca016c0052d9500ae00595fa8053002c8dc402780020762012c00122a9000e000800322b5008e00583908043002c1ca401f8002451a00ec0012201) (q (ReplayFast.packedGroup 2 0x6a004c009000202f486d4009800200340098007006d00060068001127e24249698009000e0b52004c00d000224fc48492d3001100060008003006a002600381e900120062000c00b000e000c014818d0001002e01a80028003000401e8154801302d4371809f0002004400a4005801a1ea405a86e3013e) (ReplayFast.packedGroup 1 0x7b40038001000602f427b803520ae0006007800d000200240e08007017a3dfc19090df000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40463 : (runProg 6 (evenMask 217) (s40463,get4 s40463 0) p40463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h98 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2977 121),Z7084,(R u1 Z3 1)⟩,⟨Z763,Z3858,Z763,Z763⟩,⟨(R u27 Z1395 27),Z5106,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,Z6015,Z2341,Z2341⟩⟩,⟨⟨(R u72 Z184 72),Z3205,(R (R Z7297 u34 34) u98 98),(R u72 Z184 72)⟩,⟨Z909,Z4304,Z909,Z909⟩,⟨Z1537,(R Z5264 u120 120),Z1537,Z1537⟩,⟨(R u44 Z2448 44),(R (R Z6546 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨Z486,Z3351,(R (R Z7525 u34 34) u98 98),Z486⟩,⟨(R u85 Z1072 85),Z4664,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1658,Z5443,Z1658,Z1658⟩,⟨Z2654,Z6782,Z2654,Z2654⟩⟩,⟨⟨(R Z669 u69 69),Z3591,Z7846,(R Z669 u69 69)⟩,⟨Z1208,(R Z5008 u120 120),Z1208,Z1208⟩,⟨Z2117,(R Z5728 u120 120),Z2117,Z2117⟩,⟨Z2821,Z6940,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u44 Z3069 44),Z7142,(R u65 Z25 65)⟩,⟨Z783,Z3883,Z783,Z783⟩,⟨(R u91 Z1429 91),Z5132,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,Z6150,Z2368,Z2368⟩⟩,⟨⟨(R Z322 u8 8),Z3258,(R (R Z7360 u34 34) u98 98),(R Z322 u8 8)⟩,⟨Z936,Z4400,Z936,Z936⟩,⟨Z1553,Z5315,Z1553,Z1553⟩,⟨(R u121 Z2519 121),(R (R Z6566 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z510,Z3412,(R (R Z7650 u34 34) u98 98),Z510⟩,⟨Z1111,Z4724,Z1111,Z1111⟩,⟨Z1817,Z5480,Z1817,Z1817⟩,⟨Z2682,(R (R Z6829 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z685,Z3663,Z685,Z685⟩,⟨Z1238,Z5041,Z1238,Z1238⟩,⟨Z2211,Z5799,Z2211,Z2211⟩,⟨(R Z2857 u120 120),Z6983,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z3138 121),Z7196,(R u65 Z64 65)⟩,⟨(R u72 Z811 72),Z4128,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1501,Z5165,Z1501,Z1501⟩,⟨Z2398,Z6250,Z2398,Z2398⟩⟩,⟨⟨(R u72 Z391 72),Z3275,Z7405,(R u72 Z391 72)⟩,⟨Z995,Z4496,Z995,Z995⟩,⟨(R u91 Z1596 91),Z5372,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2580,Z6704,Z2580,Z2580⟩⟩,⟨⟨Z570,Z3472,Z7719,Z570⟩,⟨Z1132,Z4920,Z1132,Z1132⟩,⟨(R u101 Z1901 101),Z5533,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6873,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z706,Z3763,Z706,Z706⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R u44 Z2233 44),(R Z5839 u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2916 57),Z7022,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3186,(R (R Z7252 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u65 Z859 65),Z4204,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1517,Z5190,Z1517,Z1517⟩,⟨Z2424,Z6380,Z2424,Z2424⟩⟩,⟨⟨(R u65 Z434 65),Z3297,(R (R Z7452 u34 34) u98 98),(R u65 Z434 65)⟩,⟨Z1026,Z4600,Z1026,Z1026⟩,⟨Z1636,(R Z5404 u120 120),Z1636,Z1636⟩,⟨Z2626,(R (R Z6754 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨(R Z615 u108 108),Z3547,(R (R Z7761 u34 34) u98 98),(R Z615 u108 108)⟩,⟨(R Z1170 u21 21),Z4953,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1998 101),Z5606,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2779 u38 38),Z6915,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z726,Z3820,Z726,Z726⟩,⟨(R u91 Z1378 91),Z5087,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),(R Z5871 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),(R (R Z7043 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2981 121),(R (R Z7108 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z768,Z3862,Z768,Z768⟩,⟨(R u27 Z1399 27),Z5110,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6086,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3209,(R (R Z7310 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z920,Z4320,Z920,Z920⟩,⟨Z1541,Z5282,Z1541,Z1541⟩,⟨Z2464,(R (R Z6550 u34 34) u98 98),Z2464,Z2464⟩⟩,⟨⟨Z495,Z3373,(R (R Z7529 u34 34) u98 98),Z495⟩,⟨(R u85 Z1083 85),Z4676,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5452,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2658,Z6794,Z2658,Z2658⟩⟩,⟨⟨Z673,Z3596,Z673,Z673⟩,⟨Z1216,Z5021,Z1216,Z1216⟩,⟨(R u44 Z2130 44),Z5737,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2829,Z6945,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3096,Z7171,(R u65 Z32 65)⟩,⟨Z790,Z3891,Z790,Z790⟩,⟨Z1470,Z5139,Z1470,Z1470⟩,⟨(R Z2377 u102 102),Z6176,(R Z2377 u102 102),(R Z2377 u102 102)⟩⟩,⟨⟨(R u72 Z332 72),Z3263,Z7384,(R u72 Z332 72)⟩,⟨(R u91 Z964 91),Z4424,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1564 27),Z5325,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,Z6586,Z2537,Z2537⟩⟩,⟨⟨(R u91 Z541 91),Z3420,Z7676,(R u91 Z541 91)⟩,⟨Z1115,Z4905,Z1115,Z1115⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5490 u120 120),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6842 u34 34) u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z689,Z3727,Z689,Z689⟩,⟨(R Z1249 u120 120),(R Z5053 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2220 u108 108),Z5809,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2863,Z6990,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u121 Z3150 121),(R (R Z7205 u34 34) u98 98),(R Z87 u98 98)⟩,⟨Z816,Z4148,Z816,Z816⟩,⟨Z1505,Z5173,Z1505,Z1505⟩,⟨Z2405,(R (R Z6256 u34 34) u98 98),Z2405,Z2405⟩⟩,⟨⟨(R u72 Z396 72),Z3279,Z7431,(R u72 Z396 72)⟩,⟨Z1005,Z4512,Z1005,Z1005⟩,⟨Z1606,(R Z5386 u120 120),Z1606,Z1606⟩,⟨Z2589,Z6727,Z2589,Z2589⟩⟩,⟨⟨(R u44 Z580 44),Z3486,(R (R Z7736 u34 34) u98 98),(R u44 Z580 44)⟩,⟨Z1136,Z4928,Z1136,Z1136⟩,⟨(R u37 Z1970 37),Z5559,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6880,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z713,Z3783,Z713,Z713⟩,⟨Z1347,Z5072,Z1347,Z1347⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z5849 u120 120),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2932 121),Z7026,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3193,(R (R Z7256 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R u65 Z872 65),Z4244,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1525,Z5194,Z1525,Z1525⟩,⟨Z2431,(R (R Z6456 u34 34) u98 98),Z2431,Z2431⟩⟩,⟨⟨(R u65 Z447 65),Z3306,Z7476,(R u65 Z447 65)⟩,⟨Z1030,Z4616,Z1030,Z1030⟩,⟨Z1644,Z5410,Z1644,Z1644⟩,⟨Z2639,Z6761,Z2639,Z2639⟩⟩,⟨⟨Z621,Z3563,(R (R Z7765 u34 34) u98 98),Z621⟩,⟨Z1183,(R Z4962 u120 120),Z1183,Z1183⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),(R Z5647 u120 120),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6921,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z732,Z3825,Z732,Z732⟩,⟨(R u91 Z1382 91),Z5091,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z5973,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),Z7056,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u27 Z3012 27) 57),(R (R Z7128 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z773,Z3874,Z773,Z773⟩,⟨(R u91 Z1421 91),Z5114,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),Z6111,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3233,Z7347,(R (R Z271 u8 8) u38 38)⟩,⟨Z927,(R Z4356 u120 120),Z927,Z927⟩,⟨Z1545,(R Z5294 u120 120),Z1545,Z1545⟩,⟨(R u104 Z2475 104),(R (R Z6554 u34 34) u98 98),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z500,Z3380,Z7564,Z500⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4692,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u36 Z1773 36),Z5461,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2662,Z6801,Z2662,Z2662⟩⟩,⟨⟨Z677,Z3613,Z677,Z677⟩,⟨(R Z1225 u8 8),Z5027,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5749 u120 120),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2845,Z6953,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3102 u108 108),(R (R Z7178 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z799 u8 8),Z4072,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1477,Z5145,Z1477,Z1477⟩,⟨Z2382,(R (R Z6194 u34 34) u98 98),Z2382,Z2382⟩⟩,⟨⟨(R u72 Z380 72),Z3267,Z7388,(R u72 Z380 72)⟩,⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1572 27),Z5354,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2563,Z6658,Z2563,Z2563⟩⟩,⟨⟨(R u91 Z550 91),Z3446,(R (R Z7691 u34 34) u98 98),(R u91 Z550 91)⟩,⟨(R u85 Z1123 85),Z4910,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1882 37),Z5496,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2700,(R (R Z6846 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z695,Z3746,Z695,Z695⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5058,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5814,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2870,(R (R Z6997 u34 34) u98 98),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3172,Z7232,(R u1 Z91 1)⟩,⟨(R u72 Z820 72),Z4168,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1509,Z5177,Z1509,Z1509⟩,⟨Z2411,(R (R Z6310 u34 34) u98 98),Z2411,Z2411⟩⟩,⟨⟨(R u72 Z400 72),Z3283,Z7441,(R u72 Z400 72)⟩,⟨Z1012,Z4532,Z1012,Z1012⟩,⟨Z1621,Z5390,Z1621,Z1621⟩,⟨(R Z2593 u98 98),Z6734,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z596,Z3495,(R (R Z7740 u34 34) u98 98),Z596⟩,⟨Z1141,Z4934,Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R Z5582 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2764,Z6898,Z2764,Z2764⟩⟩,⟨⟨Z717,Z3789,Z717,Z717⟩,⟨Z1352,Z5077,Z1352,Z1352⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z5853 u120 120),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2936 121),Z7031,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3197,Z7280,(R u36 Z161 36)⟩,⟨Z895,Z4268,Z895,Z895⟩,⟨Z1529,Z5213,Z1529,Z1529⟩,⟨Z2435,(R (R Z6495 u34 34) u98 98),Z2435,Z2435⟩⟩,⟨⟨Z471,(R Z3314 u120 120),(R (R Z7502 u34 34) u98 98),Z471⟩,⟨Z1035,Z4632,Z1035,Z1035⟩,⟨Z1648,Z5415,Z1648,Z1648⟩,⟨Z2646,Z6768,Z2646,Z2646⟩⟩,⟨⟨Z643,Z3569,Z7785,Z643⟩,⟨(R u85 Z1189 85),Z4976,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2086,(R Z5676 u120 120),Z2086,Z2086⟩,⟨(R (R Z2805 u102 102) u120 120),Z6927,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z739,Z3829,Z739,Z739⟩,⟨(R u91 Z1387 91),Z5096,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),(R (R Z5991 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),Z7068,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u91 Z3038 91) 121),(R (R Z7134 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z777,Z3879,Z777,Z777⟩,⟨(R u91 Z1425 91),Z5125,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2361,(R (R Z6132 u34 34) u98 98),Z2361,Z2361⟩⟩,⟨⟨(R u72 Z287 72),Z3245,(R (R Z7356 u34 34) u98 98),(R u72 Z287 72)⟩,⟨Z932,Z4372,Z932,Z932⟩,⟨Z1549,(R Z5307 u120 120),Z1549,Z1549⟩,⟨(R Z2484 u108 108),(R (R Z6560 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z506,Z3386,(R (R Z7646 u34 34) u98 98),Z506⟩,⟨Z1107,(R Z4712 u120 120),Z1107,Z1107⟩,⟨(R Z1812 u100 100),Z5474,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2666 36),(R (R Z6819 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z681,Z3619,Z681,Z681⟩,⟨(R u72 Z1230 72),Z5033,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5789,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2853 u120 120),Z6973,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 Z3118 57),Z7188,(R u1 Z41 1)⟩,⟨(R Z803 u8 8),Z4092,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1487 85),Z5159,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2388,Z6228,Z2388,Z2388⟩⟩,⟨⟨(R u72 Z385 72),Z3271,Z7397,(R u72 Z385 72)⟩,⟨(R u91 Z982 91),Z4468,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1586 91),Z5367,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,Z6668,Z2568,Z2568⟩⟩,⟨⟨(R u91 Z558 91),Z3463,(R (R Z7695 u34 34) u98 98),(R u91 Z558 91)⟩,⟨(R u85 Z1128 85),Z4915,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1895 101),(R Z5505 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2714 37),Z6852,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z702,Z3752,Z702,Z702⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5062,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2229 44),Z5820,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2880 u40 40),Z7004,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3178,Z7244,(R u65 Z115 65)⟩,⟨Z826,Z4179,Z826,Z826⟩,⟨Z1513,Z5184,Z1513,Z1513⟩,⟨Z2416,(R (R Z6361 u34 34) u98 98),Z2416,Z2416⟩⟩,⟨⟨(R u1 Z415 1),Z3291,(R (R Z7448 u34 34) u98 98),(R u1 Z415 1)⟩,⟨Z1018,Z4548,Z1018,Z1018⟩,⟨Z1628,Z5400,Z1628,Z1628⟩,⟨Z2616,Z6748,Z2616,Z2616⟩⟩,⟨⟨Z608,Z3531,(R (R Z7757 u34 34) u98 98),Z608⟩,⟨Z1157,Z4945,Z1157,Z1157⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5596,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2774 u38 38),Z6906,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z721,Z3814,Z721,Z721⟩,⟨Z1356,Z5083,Z1356,Z1356⟩,⟨Z2276,(R Z5864 u120 120),Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z7036,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z175,Z3201,Z7290,Z175⟩,⟨Z904,Z4288,Z904,Z904⟩,⟨Z1533,(R Z5231 u120 120),Z1533,Z1533⟩,⟨(R u44 Z2441 44),(R (R Z6534 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨Z480,Z3321,Z7516,Z480⟩,⟨Z1040,Z4648,Z1040,Z1040⟩,⟨Z1654,Z5431,Z1654,Z1654⟩,⟨(R u36 Z2650 36),Z6776,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z660,Z3575,Z7833,Z660⟩,⟨Z1201,(R Z4987 u120 120),Z1201,Z1201⟩,⟨(R u121 Z2102 121),(R Z5689 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2811,Z6931,Z2811,Z2811⟩⟩,⟨⟨Z752,Z3835,Z752,Z752⟩,⟨(R u91 Z1391 91),Z5100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z6009,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z7077,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2978 121),(R (R Z7085 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z764,Z3859,Z764,Z764⟩,⟨(R u27 Z1396 27),Z5107,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,Z6058,Z2342,Z2342⟩⟩,⟨⟨(R Z191 u100 100),Z3206,Z7301,(R Z191 u100 100)⟩,⟨Z911,Z4308,Z911,Z911⟩,⟨Z1538,Z5266,Z1538,Z1538⟩,⟨Z2451,(R (R Z6547 u34 34) u98 98),Z2451,Z2451⟩⟩,⟨⟨Z488,Z3353,(R (R Z7526 u34 34) u98 98),Z488⟩,⟨(R u85 Z1073 85),Z4668,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5445,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2655 36),(R (R Z6783 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z670 u69 69),Z3593,Z7848,(R Z670 u69 69)⟩,⟨Z1210,Z5009,Z1210,Z1210⟩,⟨(R u44 Z2118 44),(R Z5734 u120 120),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2824,Z6942,Z2824,Z2824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3074,Z7158,(R u65 Z26 65)⟩,⟨Z784,Z3884,Z784,Z784⟩,⟨(R u91 Z1430 91),(R Z5134 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,Z6151,Z2371,Z2371⟩⟩,⟨⟨(R Z323 u8 8),Z3259,(R (R Z7361 u34 34) u98 98),(R Z323 u8 8)⟩,⟨(R u27 Z941 27),(R Z4408 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1554 27),Z5318,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),(R (R Z6567 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z511,Z3413,(R (R Z7651 u34 34) u98 98),Z511⟩,⟨Z1112,Z4728,Z1112,Z1112⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5485,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2688,Z6830,Z2688,Z2688⟩⟩,⟨⟨Z686,Z3668,Z686,Z686⟩,⟨(R u72 Z1239 72),(R Z5043 u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2214,Z5805,Z2214,Z2214⟩,⟨Z2858,Z6986,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z3142 121),Z7198,(R u65 Z66 65)⟩,⟨(R u72 Z812 72),Z4132,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1502,(R Z5168 u120 120),Z1502,Z1502⟩,⟨Z2401,(R (R Z6253 u34 34) u98 98),Z2401,Z2401⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3276,Z7408,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1001,(R Z4500 u120 120),Z1001,Z1001⟩,⟨(R u91 Z1597 91),Z5382,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,Z6714,Z2582,Z2582⟩⟩,⟨⟨(R u44 Z574 44),Z3473,Z7720,(R u44 Z574 44)⟩,⟨Z1133,Z4921,Z1133,Z1133⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5552,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u101 Z2738 101),Z6874,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z707,Z3775,Z707,Z707⟩,⟨Z1331,(R Z5069 u120 120),Z1331,Z1331⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5841,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2929 57),Z7023,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3187,(R (R Z7253 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4212,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1518,Z5191,Z1518,Z1518⟩,⟨Z2427,(R (R Z6453 u34 34) u98 98),Z2427,Z2427⟩⟩,⟨⟨(R u65 Z437 65),Z3300,Z7457,(R u65 Z437 65)⟩,⟨Z1027,Z4604,Z1027,Z1027⟩,⟨Z1641,Z5405,Z1641,Z1641⟩,⟨Z2630,Z6758,Z2630,Z2630⟩⟩,⟨⟨(R Z616 u108 108),Z3548,(R (R Z7762 u34 34) u98 98),(R Z616 u108 108)⟩,⟨(R u85 Z1175 85),Z4954,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1999 101),(R Z5628 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2784,Z6916,Z2784,Z2784⟩⟩,⟨⟨Z728,Z3822,Z728,Z728⟩,⟨(R u91 Z1379 91),Z5088,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2287 37),Z5872,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2946,Z7047,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2982 121),Z7113,(R u1 Z10 1)⟩,⟨Z770,Z3866,Z770,Z770⟩,⟨(R u27 Z1400 27),(R Z5111 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z6088,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z247,Z3210,(R (R Z7333 u34 34) u98 98),Z247⟩,⟨Z922,Z4328,Z922,Z922⟩,⟨Z1542,Z5283,Z1542,Z1542⟩,⟨Z2465,(R (R Z6551 u34 34) u98 98),Z2465,Z2465⟩⟩,⟨⟨Z496,Z3375,(R (R Z7530 u34 34) u98 98),Z496⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4680 u120 120),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5453,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2659 36),Z6795,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z674,Z3602,Z674,Z674⟩,⟨Z1219,Z5022,Z1219,Z1219⟩,⟨Z2150,(R Z5739 u120 120),Z2150,Z2150⟩,⟨Z2830,Z6947,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3099 u108 108),Z7173,(R u65 Z33 65)⟩,⟨Z793,Z4052,Z793,Z793⟩,⟨(R Z1473 u21 21),Z5140,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2379 u102 102),Z6188,(R Z2379 u102 102),(R Z2379 u102 102)⟩⟩,⟨⟨(R u72 Z334 72),Z3264,Z7385,(R u72 Z334 72)⟩,⟨(R u91 Z967 91),Z4428,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1565 27),Z5326,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z6596,Z2541,Z2541⟩⟩,⟨⟨(R u91 Z544 91),Z3441,Z7680,(R u91 Z544 91)⟩,⟨(R Z1117 u21 21),Z4906,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1879 37),Z5492,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2697 u100 100),(R (R Z6843 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z690,Z3742,Z690,Z690⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5054,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),(R Z5811 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2864,(R (R Z6992 u34 34) u98 98),Z2864,Z2864⟩⟩⟩,⟨⟨⟨Z88,Z3155,Z7209,Z88⟩,⟨(R u72 Z817 72),Z4156,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1506,(R Z5174 u120 120),Z1506,Z1506⟩,⟨Z2406,Z6274,Z2406,Z2406⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3280,(R (R Z7434 u34 34) u98 98),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1006,Z4520,Z1006,Z1006⟩,⟨Z1614,Z5387,Z1614,Z1614⟩,⟨(R Z2590 u98 98),Z6730,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u44 Z583 44),Z3489,(R (R Z7737 u34 34) u98 98),(R u44 Z583 44)⟩,⟨Z1138,Z4929,Z1138,Z1138⟩,⟨(R u37 Z1971 37),(R Z5568 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6881,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z714,Z3784,Z714,Z714⟩,⟨Z1348,Z5073,Z1348,Z1348⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5850,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2933 121),Z7028,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨Z139,Z3194,Z7261,Z139⟩,⟨(R u85 (R u65 Z875 65) 85),Z4248,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1526,Z5197,Z1526,Z1526⟩,⟨Z2432,Z6484,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z450 65),Z3309,Z7477,(R u65 Z450 65)⟩,⟨Z1031,Z4620,Z1031,Z1031⟩,⟨Z1645,(R Z5412 u120 120),Z1645,Z1645⟩,⟨Z2641,Z6762,Z2641,Z2641⟩⟩,⟨⟨Z639,Z3564,(R (R Z7766 u34 34) u98 98),Z639⟩,⟨(R u85 Z1186 85),Z4964,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2064,(R Z5648 u120 120),Z2064,Z2064⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6922 u34 34) u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z733,Z3826,Z733,Z733⟩,⟨(R u91 Z1383 91),Z5093,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z5975,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),Z7057,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u27 Z3014 27) 57),(R (R Z7131 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z774,Z3875,Z774,Z774⟩,⟨(R u91 Z1422 91),Z5115,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,(R (R Z6129 u34 34) u98 98),Z2356,Z2356⟩⟩,⟨⟨(R Z272 u38 38),Z3234,Z7349,(R Z272 u38 38)⟩,⟨Z929,Z4360,Z929,Z929⟩,⟨Z1546,Z5295,Z1546,Z1546⟩,⟨(R u104 Z2476 104),(R (R Z6555 u34 34) u98 98),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨Z501,Z3382,(R (R Z7633 u34 34) u98 98),Z501⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4696 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R u36 Z2663 36),Z6803,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z678,Z3614,Z678,Z678⟩,⟨(R Z1226 u8 8),Z5028,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2166 u108 108),Z5750,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2847,Z6956,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3103 u108 108),Z7182,(R u1 Z37 1)⟩,⟨Z800,Z4076,Z800,Z800⟩,⟨(R u85 Z1481 85),Z5146,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2383,(R (R Z6195 u34 34) u98 98),Z2383,Z2383⟩⟩,⟨⟨(R u72 Z382 72),Z3268,Z7390,(R u72 Z382 72)⟩,⟨(R u91 Z977 91),(R Z4456 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1580 91),Z5364,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2564 u34 34),Z6660,(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u91 Z554 91),Z3447,(R (R Z7692 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R u85 Z1125 85),Z4912,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1885 37),Z5497,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),(R (R Z6847 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z698,Z3747,Z698,Z698⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5059,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),Z5815,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2872,(R (R Z6998 u34 34) u98 98),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3173,(R (R Z7238 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R u72 Z821 72),(R Z4175 u120 120),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1510,(R Z5179 u120 120),Z1510,Z1510⟩,⟨Z2412,(R (R Z6311 u34 34) u98 98),Z2412,Z2412⟩⟩,⟨⟨Z406,Z3284,Z7442,Z406⟩,⟨Z1013,Z4536,Z1013,Z1013⟩,⟨Z1622,Z5394,Z1622,Z1622⟩,⟨Z2594,Z6737,Z2594,Z2594⟩⟩,⟨⟨Z602,Z3508,(R (R Z7754 u34 34) u98 98),Z602⟩,⟨Z1147,Z4935,Z1147,Z1147⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5584,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2766,Z6901,Z2766,Z2766⟩⟩,⟨⟨Z718,Z3792,Z718,Z718⟩,⟨Z1353,Z5079,Z1353,Z1353⟩,⟨(R u44 Z2242 44),Z5854,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2937 121),Z7033,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3198,Z7281,(R Z162 u8 8)⟩,⟨Z896,Z4272,Z896,Z896⟩,⟨Z1530,Z5215,Z1530,Z1530⟩,⟨(R u44 Z2436 44),(R (R Z6496 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨Z472,(R Z3315 u120 120),Z7506,Z472⟩,⟨Z1036,(R Z4636 u120 120),Z1036,Z1036⟩,⟨Z1650,Z5416,Z1650,Z1650⟩,⟨Z2647,(R (R Z6769 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z645,Z3570,Z7789,Z645⟩,⟨(R u85 Z1190 85),Z4977,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2093 121),Z5677,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,Z6928,Z2806,Z2806⟩⟩,⟨⟨Z749,Z3830,Z749,Z749⟩,⟨(R u91 Z1388 91),Z5097,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R (R Z5992 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2954 57),Z7070,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z3040 91) 121),(R (R Z7135 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z778,Z3880,Z778,Z778⟩,⟨(R u91 Z1426 91),Z5127,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,Z6133,Z2362,Z2362⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3246,(R (R Z7357 u34 34) u98 98),(R (R Z298 u69 69) u102 102)⟩,⟨Z933,Z4380,Z933,Z933⟩,⟨Z1550,(R Z5308 u120 120),Z1550,Z1550⟩,⟨Z2488,(R (R Z6562 u34 34) u98 98),Z2488,Z2488⟩⟩,⟨⟨Z507,Z3388,(R (R Z7647 u34 34) u98 98),Z507⟩,⟨Z1108,(R Z4716 u120 120),Z1108,Z1108⟩,⟨(R Z1813 u100 100),Z5476,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2667 36),Z6820,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z682,Z3620,Z682,Z682⟩,⟨Z1232,(R Z5038 u120 120),Z1232,Z1232⟩,⟨Z2170,(R Z5792 u120 120),Z2170,Z2170⟩,⟨(R Z2854 u120 120),Z6978,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3132 121),Z7190,(R u1 Z43 1)⟩,⟨(R u72 Z808 72),(R Z4108 u120 120),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u85 Z1493 85),(R Z5161 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,Z6230,Z2389,Z2389⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3272,Z7399,(R u104 (R u72 Z386 72) 104)⟩,⟨Z985,Z4472,Z985,Z985⟩,⟨(R u91 Z1590 91),(R Z5369 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2571,Z6676,Z2571,Z2571⟩⟩,⟨⟨Z560,Z3465,(R (R Z7696 u34 34) u98 98),Z560⟩,⟨(R u85 Z1129 85),(R Z4917 u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1896 101),Z5506,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2729 101),Z6853,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z703,Z3754,Z703,Z703⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨(R u44 Z2230 44),(R Z5832 u120 120),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2881,Z7006,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3180,Z7246,(R u65 Z116 65)⟩,⟨Z830,Z4180,Z830,Z830⟩,⟨Z1514,(R Z5187 u120 120),Z1514,Z1514⟩,⟨Z2418,(R (R Z6362 u34 34) u98 98),Z2418,Z2418⟩⟩,⟨⟨(R u1 Z421 1),Z3293,(R (R Z7449 u34 34) u98 98),(R u1 Z421 1)⟩,⟨Z1019,Z4552,Z1019,Z1019⟩,⟨Z1629,Z5401,Z1629,Z1629⟩,⟨Z2618,Z6750,Z2618,Z2618⟩⟩,⟨⟨Z612,Z3540,(R (R Z7758 u34 34) u98 98),Z612⟩,⟨Z1158,Z4946,Z1158,Z1158⟩,⟨(R u101 Z1995 101),Z5599,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2776 u38 38),(R (R Z6907 u34 34) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z722,Z3816,Z722,Z722⟩,⟨Z1357,(R Z5084 u120 120),Z1357,Z1357⟩,⟨(R u37 Z2278 37),Z5866,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),Z7037,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3202,Z7292,(R u72 Z178 72)⟩,⟨Z905,Z4292,Z905,Z905⟩,⟨Z1534,Z5233,Z1534,Z1534⟩,⟨(R u44 Z2442 44),(R (R Z6535 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨Z481,Z3331,Z7519,Z481⟩,⟨Z1041,Z4652,Z1041,Z1041⟩,⟨Z1655,Z5432,Z1655,Z1655⟩,⟨Z2651,Z6777,Z2651,Z2651⟩⟩,⟨⟨(R Z665 u69 69),Z3577,Z7835,(R Z665 u69 69)⟩,⟨Z1202,Z4993,Z1202,Z1202⟩,⟨(R u121 Z2106 121),(R Z5703 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2813,Z6934,Z2813,Z2813⟩⟩,⟨⟨Z753,Z3837,Z753,Z753⟩,⟨(R u91 Z1392 91),Z5101,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,Z6011,Z2325,Z2325⟩,⟨(R u121 Z2974 121),Z7079,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2979 121),Z7090,(R u1 Z6 1)⟩,⟨Z765,Z3860,Z765,Z765⟩,⟨(R u27 Z1397 27),Z5108,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,(R (R Z6062 u34 34) u98 98),Z2345,Z2345⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3207,Z7303,(R u37 (R u1 Z201 1) 37)⟩,⟨Z914,Z4312,Z914,Z914⟩,⟨Z1539,Z5267,Z1539,Z1539⟩,⟨(R u44 Z2454 44),(R (R Z6548 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨Z489,Z3357,(R (R Z7527 u34 34) u98 98),Z489⟩,⟨(R u85 Z1075 85),Z4671,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5446,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2656,Z6787,Z2656,Z2656⟩⟩,⟨⟨Z671,Z3594,Z7852,Z671⟩,⟨Z1212,Z5010,Z1212,Z1212⟩,⟨Z2124,Z5735,Z2124,Z2124⟩,⟨Z2827,Z6943,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3089,Z7164,(R u65 Z27 65)⟩,⟨Z787,Z3885,Z787,Z787⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨Z2374,Z6152,Z2374,Z2374⟩⟩,⟨⟨(R Z324 u8 8),Z3260,Z7367,(R Z324 u8 8)⟩,⟨(R u27 Z945 27),Z4412,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1558 27),Z5320,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),(R (R Z6568 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z512,Z3415,Z7674,Z512⟩,⟨Z1113,Z4732,Z1113,Z1113⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5486,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6833,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z687,Z3670,Z687,Z687⟩,⟨(R u72 Z1241 72),(R Z5051 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2217 u108 108),(R Z5807 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2860,Z6988,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z3143 121),Z7199,(R u65 Z67 65)⟩,⟨Z813,Z4140,Z813,Z813⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨Z2403,(R (R Z6254 u34 34) u98 98),Z2403,Z2403⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3277,Z7409,(R u104 (R u72 Z394 72) 104)⟩,⟨Z1002,Z4504,Z1002,Z1002⟩,⟨(R u91 Z1598 91),Z5383,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,(R (R Z6721 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨Z576,Z3475,Z7721,Z576⟩,⟨Z1134,Z4922,Z1134,Z1134⟩,⟨Z1958,(R Z5555 u120 120),Z1958,Z1958⟩,⟨(R u101 Z2740 101),Z6876,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z709,Z3776,Z709,Z709⟩,⟨Z1344,Z5070,Z1344,Z1344⟩,⟨(R u44 Z2235 44),(R Z5847 u120 120),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2930 121),Z7024,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3188,(R (R Z7254 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u65 Z866 65),Z4220,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1521,Z5192,Z1521,Z1521⟩,⟨Z2429,(R (R Z6454 u34 34) u98 98),Z2429,Z2429⟩⟩,⟨⟨(R u65 Z441 65),Z3302,Z7474,(R u65 Z441 65)⟩,⟨Z1028,(R Z4608 u120 120),Z1028,Z1028⟩,⟨Z1642,(R Z5408 u120 120),Z1642,Z1642⟩,⟨Z2632,Z6759,Z2632,Z2632⟩⟩,⟨⟨(R Z617 u108 108),Z3550,(R (R Z7763 u34 34) u98 98),(R Z617 u108 108)⟩,⟨(R u85 Z1176 85),Z4957,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2000 101),(R Z5634 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2788,Z6917,Z2788,Z2788⟩⟩,⟨⟨Z729,Z3823,Z729,Z729⟩,⟨(R u91 Z1380 91),Z5089,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),Z5954,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2947 57),Z7048,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2998,Z7115,(R u1 Z11 1)⟩,⟨Z771,Z3868,Z771,Z771⟩,⟨(R u27 Z1401 27),Z5112,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z6090,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3211,Z7341,(R (R Z269 u8 8) u38 38)⟩,⟨Z924,Z4344,Z924,Z924⟩,⟨Z1543,Z5285,Z1543,Z1543⟩,⟨(R u104 Z2469 104),(R (R Z6552 u34 34) u98 98),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z497,Z3376,Z7554,Z497⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4684,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5457,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2660,(R (R Z6796 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z675,Z3603,Z675,Z675⟩,⟨(R Z1222 u8 8),(R Z5025 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2162,(R Z5747 u120 120),Z2162,Z2162⟩,⟨Z2831,Z6948,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3100,Z7176,(R (R u65 Z34 65) u69 69)⟩,⟨Z796,Z4060,Z796,Z796⟩,⟨(R u85 Z1475 85),Z5141,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2380 u102 102),Z6190,(R Z2380 u102 102),(R Z2380 u102 102)⟩⟩,⟨⟨(R u72 Z335 72),Z3265,Z7386,(R u72 Z335 72)⟩,⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1566 27),Z5331,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z6600,Z2548,Z2548⟩⟩,⟨⟨(R u91 Z546 91),Z3443,Z7682,(R u91 Z546 91)⟩,⟨(R Z1119 u21 21),Z4907,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1880 37),Z5493,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6844 u34 34) u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z691,Z3743,Z691,Z691⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5055,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,(R Z5812 u120 120),Z2222,Z2222⟩,⟨Z2866,(R (R Z6995 u34 34) u98 98),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3158,(R (R Z7228 u34 34) u98 98),(R u1 Z89 1)⟩,⟨(R u72 Z818 72),Z4160,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1507,Z5175,Z1507,Z1507⟩,⟨Z2407,Z6304,Z2407,Z2407⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3281,Z7438,(R u104 (R u72 Z398 72) 104)⟩,⟨Z1008,Z4524,Z1008,Z1008⟩,⟨Z1618,Z5388,Z1618,Z1618⟩,⟨(R Z2591 u98 98),Z6732,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z592,Z3491,(R (R Z7738 u34 34) u98 98),Z592⟩,⟨Z1139,Z4930,Z1139,Z1139⟩,⟨(R u37 Z1972 37),Z5579,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,Z6890,Z2753,Z2753⟩⟩,⟨⟨Z715,Z3786,Z715,Z715⟩,⟨Z1350,Z5074,Z1350,Z1350⟩,⟨(R u44 Z2239 44),Z5851,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2934 121),Z7029,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨Z141,Z3195,Z7264,Z141⟩,⟨Z883,Z4252,Z883,Z883⟩,⟨Z1527,(R Z5204 u120 120),Z1527,Z1527⟩,⟨Z2433,(R (R Z6493 u34 34) u98 98),Z2433,Z2433⟩⟩,⟨⟨Z455,(R Z3311 u120 120),Z7486,Z455⟩,⟨Z1033,Z4624,Z1033,Z1033⟩,⟨Z1646,(R Z5413 u120 120),Z1646,Z1646⟩,⟨Z2642,Z6763,Z2642,Z2642⟩⟩,⟨⟨Z640,Z3566,(R (R Z7767 u34 34) u98 98),Z640⟩,⟨(R u85 Z1187 85),Z4970,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2067 57),(R Z5659 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6923,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z734,Z3827,Z734,Z734⟩,⟨(R u91 Z1384 91),Z5094,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R (R Z5989 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),(R (R Z7058 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u27 Z3015 27) 57),(R (R Z7132 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z775,Z3876,Z775,Z775⟩,⟨(R u91 Z1423 91),Z5116,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,(R (R Z6130 u34 34) u98 98),Z2358,Z2358⟩⟩,⟨⟨(R u72 Z284 72),Z3237,Z7350,(R u72 Z284 72)⟩,⟨Z930,Z4364,Z930,Z930⟩,⟨Z1547,(R Z5303 u120 120),Z1547,Z1547⟩,⟨Z2477,(R (R Z6556 u34 34) u98 98),Z2477,Z2477⟩⟩,⟨⟨Z503,Z3384,Z7640,Z503⟩,⟨Z1095,Z4700,Z1095,Z1095⟩,⟨Z1808,Z5463,Z1808,Z1808⟩,⟨(R u36 Z2664 36),Z6804,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z679,Z3615,Z679,Z679⟩,⟨(R Z1227 u8 8),Z5029,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5751,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2850,Z6971,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z3106 57),Z7183,(R u1 Z38 1)⟩,⟨(R Z801 u8 8),Z4080,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1482 85),Z5147,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2385,(R (R Z6196 u34 34) u98 98),Z2385,Z2385⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3269,Z7392,(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z979 91),Z4460,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1584 91),Z5365,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2565 u34 34),Z6664,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u91 Z555 91),Z3449,(R (R Z7693 u34 34) u98 98),(R u91 Z555 91)⟩,⟨(R u85 Z1126 85),Z4913,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5500,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2706 37),Z6850,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z700,Z3749,Z700,Z700⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5060,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),Z5816,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2874,(R (R Z6999 u34 34) u98 98),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3174,Z7239,(R u1 Z100 1)⟩,⟨Z822,(R Z4176 u120 120),Z822,Z822⟩,⟨Z1511,Z5180,Z1511,Z1511⟩,⟨Z2414,(R (R Z6312 u34 34) u98 98),Z2414,Z2414⟩⟩,⟨⟨(R u1 Z408 1),Z3285,(R (R Z7444 u34 34) u98 98),(R u1 Z408 1)⟩,⟨Z1014,(R Z4540 u120 120),Z1014,Z1014⟩,⟨Z1623,Z5397,Z1623,Z1623⟩,⟨Z2600,(R (R Z6738 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨Z603,Z3510,(R (R Z7755 u34 34) u98 98),Z603⟩,⟨Z1148,Z4941,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5587,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2768,Z6902,Z2768,Z2768⟩⟩,⟨⟨Z719,Z3810,Z719,Z719⟩,⟨Z1354,Z5081,Z1354,Z1354⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z5857 u120 120),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2939 121),Z7034,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3199,Z7282,(R u72 Z172 72)⟩,⟨Z898,Z4280,Z898,Z898⟩,⟨Z1531,Z5219,Z1531,Z1531⟩,⟨Z2438,Z6510,Z2438,Z2438⟩⟩,⟨⟨Z475,(R Z3316 u120 120),Z7509,Z475⟩,⟨Z1037,Z4640,Z1037,Z1037⟩,⟨Z1651,Z5417,Z1651,Z1651⟩,⟨Z2648,Z6773,Z2648,Z2648⟩⟩,⟨⟨Z647,Z3572,Z7790,Z647⟩,⟨Z1194,Z4978,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z5678,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2808,Z6929,Z2808,Z2808⟩⟩,⟨⟨Z750,Z3832,Z750,Z750⟩,⟨(R u91 Z1389 91),(R Z5098 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z5993,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),Z7071,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u91 Z3041 91) 121),(R (R Z7136 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z780,Z3881,Z780,Z780⟩,⟨(R u91 Z1427 91),Z5129,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,Z6146,Z2365,Z2365⟩⟩,⟨⟨Z300,Z3247,(R (R Z7358 u34 34) u98 98),Z300⟩,⟨Z934,Z4388,Z934,Z934⟩,⟨Z1551,(R Z5309 u120 120),Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R (R Z6564 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z508,Z3390,(R (R Z7648 u34 34) u98 98),Z508⟩,⟨Z1109,(R Z4719 u120 120),Z1109,Z1109⟩,⟨(R Z1814 u100 100),Z5478,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2675,Z6823,Z2675,Z2675⟩⟩,⟨⟨Z683,Z3642,Z683,Z683⟩,⟨(R u72 Z1233 72),Z5039,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2175 44),Z5793,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2855 u120 120),Z6979,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z3136 121),Z7191,(R u65 Z62 65)⟩,⟨Z809,Z4112,Z809,Z809⟩,⟨Z1496,Z5162,Z1496,Z1496⟩,⟨Z2392,Z6234,Z2392,Z2392⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3273,(R (R Z7401 u34 34) u98 98),(R u104 (R u72 Z388 72) 104)⟩,⟨Z989,Z4480,Z989,Z989⟩,⟨(R u91 Z1591 91),Z5370,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,Z6692,Z2574,Z2574⟩⟩,⟨⟨Z565,Z3469,Z7701,Z565⟩,⟨(R u85 Z1130 85),Z4918,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1898 101),Z5507,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),Z6870,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z704,Z3756,Z704,Z704⟩,⟨Z1324,Z5065,Z1324,Z1324⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z5834 u120 120),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R Z2883 u40 40),Z7007,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3181,(R (R Z7248 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u1 Z833 1),Z4184,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1515,(R Z5188 u120 120),Z1515,Z1515⟩,⟨Z2420,(R (R Z6363 u34 34) u98 98),Z2420,Z2420⟩⟩,⟨⟨(R u1 Z424 1),Z3294,(R (R Z7450 u34 34) u98 98),(R u1 Z424 1)⟩,⟨Z1022,Z4592,Z1022,Z1022⟩,⟨Z1634,Z5402,Z1634,Z1634⟩,⟨Z2621,Z6752,Z2621,Z2621⟩⟩,⟨⟨(R Z613 u108 108),Z3545,(R (R Z7759 u34 34) u98 98),(R Z613 u108 108)⟩,⟨Z1167,Z4950,Z1167,Z1167⟩,⟨(R u101 Z1996 101),Z5601,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2777 u38 38),Z6911,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z723,Z3817,Z723,Z723⟩,⟨Z1358,Z5085,Z1358,Z1358⟩,⟨(R u37 Z2281 37),(R Z5869 u120 120),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2943 121),Z7038,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3203,Z7293,(R u72 Z179 72)⟩,⟨Z906,Z4296,Z906,Z906⟩,⟨Z1535,Z5247,Z1535,Z1535⟩,⟨Z2445,(R (R Z6536 u34 34) u98 98),Z2445,Z2445⟩⟩,⟨⟨Z482,Z3339,Z7520,Z482⟩,⟨(R u85 Z1069 85),(R Z4659 u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1656,Z5436,Z1656,Z1656⟩,⟨Z2652,Z6778,Z2652,Z2652⟩⟩,⟨⟨(R Z666 u69 69),Z3579,Z7838,(R Z666 u69 69)⟩,⟨Z1205,Z5003,Z1205,Z1205⟩,⟨(R u121 Z2109 121),Z5705,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2815,Z6935,Z2815,Z2815⟩⟩,⟨⟨Z754,Z3841,Z754,Z754⟩,⟨(R u91 Z1393 91),Z5103,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z6013,Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z7081,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2980 121),Z7092,(R u1 Z7 1)⟩,⟨Z766,Z3861,Z766,Z766⟩,⟨(R u27 Z1398 27),Z5109,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,(R (R Z6064 u34 34) u98 98),Z2348,Z2348⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3208,Z7304,(R u37 (R u1 Z207 1) 37)⟩,⟨Z918,Z4316,Z918,Z918⟩,⟨Z1540,(R Z5281 u120 120),Z1540,Z1540⟩,⟨(R u104 Z2463 104),(R (R Z6549 u34 34) u98 98),(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨Z492,Z3372,(R (R Z7528 u34 34) u98 98),Z492⟩,⟨(R u85 Z1077 85),Z4672,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5451,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2657 36),Z6788,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z672,Z3595,Z672,Z672⟩,⟨Z1214,Z5011,Z1214,Z1214⟩,⟨(R u44 Z2129 44),Z5736,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2828,Z6944,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3093,Z7167,(R u65 Z31 65)⟩,⟨Z789,Z3886,Z789,Z789⟩,⟨(R Z1469 u21 21),Z5136,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2376 u102 102),Z6160,(R Z2376 u102 102),(R Z2376 u102 102)⟩⟩,⟨⟨(R u72 Z331 72),Z3262,Z7369,(R u72 Z331 72)⟩,⟨(R u27 Z954 27),Z4420,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1560 27),Z5324,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z6580,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3417,Z7675,(R u27 Z531 27)⟩,⟨Z1114,Z4904,Z1114,Z1114⟩,⟨(R u36 Z1828 36),Z5488,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2695 u120 120),(R (R Z6839 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z688,Z3706,Z688,Z688⟩,⟨(R u72 Z1244 72),(R Z5052 u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2219 u108 108),Z5808,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2861,Z6989,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z3144 121),Z7200,(R u65 Z69 65)⟩,⟨Z815,Z4144,Z815,Z815⟩,⟨Z1504,Z5172,Z1504,Z1504⟩,⟨Z2404,(R (R Z6255 u34 34) u98 98),Z2404,Z2404⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3278,(R (R Z7424 u34 34) u98 98),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1003,Z4508,Z1003,Z1003⟩,⟨Z1603,Z5385,Z1603,Z1603⟩,⟨(R Z2588 u98 98),Z6726,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u44 Z578 44),Z3479,(R (R Z7735 u34 34) u98 98),(R u44 Z578 44)⟩,⟨Z1135,Z4926,Z1135,Z1135⟩,⟨(R u37 Z1969 37),Z5556,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6878,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z710,Z3780,Z710,Z710⟩,⟨Z1345,Z5071,Z1345,Z1345⟩,⟨(R u44 Z2236 44),(R Z5848 u120 120),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2931 121),Z7025,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3192,(R (R Z7255 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4240 u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1524,Z5193,Z1524,Z1524⟩,⟨Z2430,(R (R Z6455 u34 34) u98 98),Z2430,Z2430⟩⟩,⟨⟨(R u65 Z443 65),Z3303,Z7475,(R u65 Z443 65)⟩,⟨Z1029,Z4612,Z1029,Z1029⟩,⟨Z1643,Z5409,Z1643,Z1643⟩,⟨Z2636,Z6760,Z2636,Z2636⟩⟩,⟨⟨Z618,Z3551,(R (R Z7764 u34 34) u98 98),Z618⟩,⟨(R u85 Z1178 85),Z4960,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5636,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2797,Z6918,Z2797,Z2797⟩⟩,⟨⟨Z731,Z3824,Z731,Z731⟩,⟨(R u91 Z1381 91),Z5090,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z5956,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),Z7054,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u27 Z3003 27) 57),(R (R Z7118 u34 34) u98 98),(R u1 Z12 1)⟩,⟨Z772,Z3873,Z772,Z772⟩,⟨(R u27 Z1403 27),Z5113,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),Z6106,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3219,(R (R Z7343 u34 34) u98 98),(R (R Z270 u8 8) u38 38)⟩,⟨Z925,Z4348,Z925,Z925⟩,⟨Z1544,(R Z5288 u120 120),Z1544,Z1544⟩,⟨(R u104 Z2470 104),(R (R Z6553 u34 34) u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨Z499,Z3378,Z7555,Z499⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4688,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1765,(R Z5460 u120 120),Z1765,Z1765⟩,⟨(R u36 Z2661 36),Z6800,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z676,Z3604,Z676,Z676⟩,⟨(R Z1224 u8 8),Z5026,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5748 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2843,(R (R Z6949 u34 34) u98 98),Z2843,Z2843⟩⟩⟩,⟨⟨⟨Z35,(R Z3101 u108 108),Z7177,Z35⟩,⟨(R Z798 u8 8),Z4068,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1476,(R Z5144 u120 120),Z1476,Z1476⟩,⟨(R Z2381 u102 102),(R (R Z6193 u34 34) u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R Z352 u69 69),Z3266,Z7387,(R Z352 u69 69)⟩,⟨(R u91 Z971 91),Z4444,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1571 27),Z5338,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,Z6654,Z2554,Z2554⟩⟩,⟨⟨(R u91 Z548 91),Z3445,(R (R Z7688 u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R u85 Z1122 85),Z4908,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1881 37),Z5494,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z6845 u34 34) u98 98),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z694,Z3745,Z694,Z694⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5056,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2224 44),(R Z5813 u120 120),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2868,(R (R Z6996 u34 34) u98 98),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3166,Z7229,(R u1 Z90 1)⟩,⟨Z819,Z4164,Z819,Z819⟩,⟨Z1508,Z5176,Z1508,Z1508⟩,⟨Z2409,(R (R Z6309 u34 34) u98 98),Z2409,Z2409⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z3282,Z7440,(R u104 (R u72 Z399 72) 104)⟩,⟨Z1011,Z4528,Z1011,Z1011⟩,⟨Z1620,Z5389,Z1620,Z1620⟩,⟨(R Z2592 u98 98),Z6733,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z593,Z3493,(R (R Z7739 u34 34) u98 98),Z593⟩,⟨Z1140,(R Z4933 u120 120),Z1140,Z1140⟩,⟨(R u37 Z1973 37),(R Z5581 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2755,(R (R Z6891 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨Z716,Z3787,Z716,Z716⟩,⟨Z1351,Z5076,Z1351,Z1351⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5852,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2935 121),Z7030,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3196,Z7279,(R u36 Z151 36)⟩,⟨Z894,Z4264,Z894,Z894⟩,⟨Z1528,Z5211,Z1528,Z1528⟩,⟨Z2434,(R (R Z6494 u34 34) u98 98),Z2434,Z2434⟩⟩,⟨⟨Z459,(R Z3312 u120 120),Z7501,Z459⟩,⟨Z1034,Z4628,Z1034,Z1034⟩,⟨Z1647,(R Z5414 u120 120),Z1647,Z1647⟩,⟨Z2644,Z6765,Z2644,Z2644⟩⟩,⟨⟨Z642,Z3568,(R (R Z7768 u34 34) u98 98),Z642⟩,⟨(R u85 Z1188 85),Z4972,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u57 Z2074 57),Z5661,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2804 u102 102),Z6926,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z737,Z3828,Z737,Z737⟩,⟨(R u91 Z1385 91),Z5095,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),(R (R Z5990 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2952 57),Z7063,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u91 Z3029 91) 121),(R (R Z7133 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z776,Z3877,Z776,Z776⟩,⟨(R u91 Z1424 91),Z5120,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2359,(R (R Z6131 u34 34) u98 98),Z2359,Z2359⟩⟩,⟨⟨(R u72 Z285 72),Z3239,(R (R Z7353 u34 34) u98 98),(R u72 Z285 72)⟩,⟨Z931,Z4368,Z931,Z931⟩,⟨Z1548,Z5305,Z1548,Z1548⟩,⟨(R u104 Z2481 104),(R (R Z6558 u34 34) u98 98),(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨Z504,Z3385,(R (R Z7643 u34 34) u98 98),Z504⟩,⟨Z1106,Z4704,Z1106,Z1106⟩,⟨Z1811,Z5473,Z1811,Z1811⟩,⟨Z2665,Z6805,Z2665,Z2665⟩⟩,⟨⟨Z680,Z3616,Z680,Z680⟩,⟨Z1228,(R Z5032 u120 120),Z1228,Z1228⟩,⟨(R Z2168 u98 98),Z5752,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2852,(R (R Z6972 u34 34) u98 98),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z3112 57),Z7186,(R u1 Z40 1)⟩,⟨(R Z802 u8 8),Z4088,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1483,Z5158,Z1483,Z1483⟩,⟨Z2386,Z6226,Z2386,Z2386⟩⟩,⟨⟨(R u72 Z384 72),Z3270,Z7395,(R u72 Z384 72)⟩,⟨(R u91 Z980 91),Z4464,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1585 91),Z5366,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2567 u34 34),Z6666,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R u91 Z557 91),Z3456,(R (R Z7694 u34 34) u98 98),(R u91 Z557 91)⟩,⟨(R u85 Z1127 85),Z4914,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1894 101),(R Z5503 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2708 37),Z6851,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z701,Z3750,Z701,Z701⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5061,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z5819 u120 120),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2877,(R (R Z7000 u34 34) u98 98),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3175,Z7242,(R u1 Z101 1)⟩,⟨(R u72 Z823 72),Z4177,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1512,Z5181,Z1512,Z1512⟩,⟨Z2415,Z6326,Z2415,Z2415⟩⟩,⟨⟨(R u1 Z411 1),Z3288,(R (R Z7447 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z1016,Z4544,Z1016,Z1016⟩,⟨Z1626,(R Z5399 u120 120),Z1626,Z1626⟩,⟨Z2613,Z6743,Z2613,Z2613⟩⟩,⟨⟨Z605,Z3512,(R (R Z7756 u34 34) u98 98),Z605⟩,⟨Z1155,Z4943,Z1155,Z1155⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5594 u120 120),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2771,Z6905,Z2771,Z2771⟩⟩,⟨⟨Z720,Z3811,Z720,Z720⟩,⟨Z1355,Z5082,Z1355,Z1355⟩,⟨(R u44 Z2246 44),(R Z5863 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2940 121),Z7035,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3200,Z7285,(R u72 Z173 72)⟩,⟨Z901,Z4284,Z901,Z901⟩,⟨Z1532,Z5224,Z1532,Z1532⟩,⟨Z2439,(R (R Z6533 u34 34) u98 98),Z2439,Z2439⟩⟩,⟨⟨Z478,Z3317,(R (R Z7512 u34 34) u98 98),Z478⟩,⟨Z1038,Z4644,Z1038,Z1038⟩,⟨Z1653,Z5428,Z1653,Z1653⟩,⟨Z2649,Z6774,Z2649,Z2649⟩⟩,⟨⟨Z654,Z3574,Z7791,Z654⟩,⟨Z1199,Z4980,Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R Z5683 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2810,Z6930,Z2810,Z2810⟩⟩,⟨⟨Z751,Z3833,Z751,Z751⟩,⟨(R u91 Z1390 91),Z5099,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z5995,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),(R (R Z7072 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,Z7140,(R u65 Z23 65)⟩,⟨Z781,Z3882,Z781,Z781⟩,⟨(R u91 Z1428 91),Z5131,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,Z6149,Z2367,Z2367⟩⟩,⟨⟨(R Z321 u8 8),Z3252,(R (R Z7359 u34 34) u98 98),(R Z321 u8 8)⟩,⟨Z935,Z4392,Z935,Z935⟩,⟨Z1552,Z5312,Z1552,Z1552⟩,⟨(R u121 Z2516 121),(R (R Z6565 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z509,Z3410,(R (R Z7649 u34 34) u98 98),Z509⟩,⟨Z1110,(R Z4720 u120 120),Z1110,Z1110⟩,⟨(R Z1815 u100 100),Z5479,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2677,Z6826,Z2677,Z2677⟩⟩,⟨⟨Z684,Z3661,Z684,Z684⟩,⟨(R u72 Z1235 72),Z5040,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2207,Z5796,Z2207,Z2207⟩,⟨(R Z2856 u120 120),(R (R Z6982 u34 34) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z3137 121),(R (R Z7192 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z810,Z4116,Z810,Z810⟩,⟨Z1500,Z5163,Z1500,Z1500⟩,⟨Z2394,Z6248,Z2394,Z2394⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3274,Z7402,(R u104 (R u72 Z389 72) 104)⟩,⟨Z992,Z4488,Z992,Z992⟩,⟨(R u91 Z1592 91),Z5371,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2578,Z6702,Z2578,Z2578⟩⟩,⟨⟨Z567,Z3470,Z7718,Z567⟩,⟨(R u85 Z1131 85),Z4919,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1899 101),Z5508,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),Z6872,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z705,Z3757,Z705,Z705⟩,⟨Z1329,Z5066,Z1329,Z1329⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5837,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R Z2884 u40 40),Z7008,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3183,(R (R Z7251 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R Z852 u21 21),Z4188,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1516,(R Z5189 u120 120),Z1516,Z1516⟩,⟨Z2421,(R (R Z6364 u34 34) u98 98),Z2421,Z2421⟩⟩,⟨⟨Z429,Z3296,(R (R Z7451 u34 34) u98 98),Z429⟩,⟨Z1025,Z4596,Z1025,Z1025⟩,⟨Z1635,Z5403,Z1635,Z1635⟩,⟨Z2623,Z6753,Z2623,Z2623⟩⟩,⟨⟨(R Z614 u108 108),Z3546,(R (R Z7760 u34 34) u98 98),(R Z614 u108 108)⟩,⟨Z1168,Z4951,Z1168,Z1168⟩,⟨(R u101 Z1997 101),(R Z5604 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2778 u38 38),Z6913,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z724,Z3818,Z724,Z724⟩,⟨(R u27 Z1377 27),Z5086,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),(R Z5870 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2944 121),Z7042,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨Z181,Z3204,Z7296,Z181⟩,⟨Z908,(R Z4300 u120 120),Z908,Z908⟩,⟨Z1536,Z5261,Z1536,Z1536⟩,⟨(R u44 Z2447 44),(R (R Z6545 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨Z485,Z3341,(R (R Z7522 u34 34) u98 98),Z485⟩,⟨(R u85 Z1070 85),(R Z4660 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1657,Z5441,Z1657,Z1657⟩,⟨(R u36 Z2653 36),Z6779,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R Z668 u69 69),Z3589,Z7840,(R Z668 u69 69)⟩,⟨Z1206,Z5005,Z1206,Z1206⟩,⟨Z2112,(R Z5721 u120 120),Z2112,Z2112⟩,⟨Z2816,(R (R Z6936 u34 34) u98 98),Z2816,Z2816⟩⟩,⟨⟨Z761,Z3854,Z761,Z761⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨Z2335,Z6014,Z2335,Z2335⟩,⟨(R u121 Z2976 121),Z7083,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40463 ok40463)
