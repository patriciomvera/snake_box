import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s31298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 1134992876326191132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 7305541231908302716936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 8707755023276515573828) (lf 15906726115) (lf 15906726115))) (node (node (lf 900812293645844612) (lf 107215269789760) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446957) (lf 900825485033406528) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465167) (lf 8707502790911056789516) (lf 5436465167) (lf 5436465167)) (lf 2007157)) (node (node (lf 1677910035) (lf 107215269134380) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 936847138313863182) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 8117360104038119899150) (lf 122609976631495) (lf 122609976631495)) (lf 2089087)) (node (node (lf 10671579287) (lf 13087211616) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 882808889044140092) (lf 4362592315) (lf 4362592315)) (node (lf 193520556818524) (lf 8117360116132747804708) (lf 193520556818524) (lf 193520556818524)) (lf 3375401))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 837756400163045406) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 6493947543058389352456) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749317144620) (lf 8707863110767084290118) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 112160656171140) (lf 13087014936) (lf 112160656171140) (lf 112160656171140)) (node (lf 1080961229026295952) (lf 639585917299965960) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1513271052884099144) (lf 7305703363693911605260) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16443416757)) (node (node (lf 17044376608787) (lf 1135014320159031342) (lf 17044376608787) (lf 17044376608787)) (node (lf 67624059232283) (lf 990890334647713818) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853147) (lf 8191246159524894654478) (lf 14832853147) (lf 14832853147)) (lf 17047617728)) (node (node (lf 10604478608) (lf 131951059927064) (lf 10604478608) (lf 10604478608)) (node (lf 17114325179) (lf 1112518863486812228) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918501) (lf 8707800041680603316260) (lf 64328745918501) (lf 64328745918501)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350181) (lf 810740299956912168) (lf 33538393350181) (lf 33538393350181)) (node (lf 647235) (lf 7231916385199915925512) (lf 647235) (lf 647235)) (lf 202317723467824)) (node (node (lf 114908697059469) (lf 878297595452440606) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950966136882) (lf 9127223304) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8043744303020015894674) (lf 8117459182130410602508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615675)) (node (node (lf 51129237069837) (lf 1026927929907249210) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 990882084149420068) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 8707601877799440515098) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3178765)) (node (node (lf 55528357404707) (lf 1135039057157390448) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953559225) (lf 13288529990) (lf 12953559225) (lf 12953559225)) (node (lf 15369543845) (lf 8707746005082144538672) (lf 15369543845) (lf 15369543845)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 12819243183) (lf 837768490630152236) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 7674737322161552801800) (lf 1925339) (lf 1925339)) (lf 1007667)) (node (node (lf 1812127763) (lf 864783491727163403) (lf 1812127763) (lf 1812127763)) (node (lf 417815) (lf 693632411363393550) (lf 417815) (lf 417815)) (node (lf 1745093) (lf 7674539167076483022862) (lf 1745093) (lf 1745093)) (lf 14020088509751603462204)) (node (node (lf 12684861581) (lf 1026930679290298440) (lf 12684861581) (lf 12684861581)) (node (lf 95507501207548606221221916) (lf 1112503468981616688) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701855) (lf 7674737332057157451802) (lf 69825498701855) (lf 69825498701855)) (lf 3424537)) (node (node (lf 1026913085091496068) (lf 105561169854488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55531042054213) (lf 14764703795) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128777) (lf 129754184122416) (lf 16175128777) (lf 16175128777)) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 1080949679992864796) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 8707493781512778776584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056427) (lf 8707800059272789360708) (lf 2056427) (lf 2056427))) (node (node (lf 122891) (lf 13087408224) (lf 122891) (lf 122891)) (node (lf 11216124835161333678124) (lf 1080973869248675912) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448519) (lf 7305604284502109274124) (lf 14027448519) (lf 14027448519)) (lf 8121131061)) (node (node (lf 5838725143) (lf 126456924258348) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 999877188910473230) (lf 4362543145) (lf 4362543145)) (node (lf 14363033800) (lf 7231970431693979353102) (lf 14363033800) (lf 14363033800)) (lf 17114816735)) (node (node (lf 10671546511) (lf 1080989267981631588) (lf 10671546511) (lf 10671546511)) (node (lf 4228341807) (lf 1062952878165819452) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 7231970443788607258660) (lf 7181475939) (lf 7181475939)) (lf 3506473))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 900806794946347038) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 8117261021547782684680) (lf 1646791) (lf 1646791)) (node (lf 139104396091627) (lf 8707854109065387671632) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105863866925062) (lf 107212853051420) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466419) (lf 846775145363636232) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 8707655913298387664908) (lf 132505178546321) (lf 132505178546321)) (lf 1040503)) (node (node (lf 85232590831888008332066826) (lf 954870335466537012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 16577151002) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 8191291195521168441358) (lf 14698569883) (lf 14698569883)) (lf 3227907)) (node (node (lf 12886179984) (lf 98965710602284) (lf 12886179984) (lf 12886179984)) (node (lf 9371810785588751483038) (lf 16577495108) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604253569890156580) (lf 120957285662756) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 837761896110571560) (lf 59927477755949) (lf 59927477755949)) (node (lf 876611) (lf 8707655911099364409352) (lf 876611) (lf 876611)) (lf 16175177905)) (node (node (lf 11879456911) (lf 954870333990141982) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 806234502648332300) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 8117504218126684389388) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980599019)) (node (node (lf 1286299) (lf 1144021520219095098) (lf 1286299) (lf 1286299)) (node (lf 33539064438813) (lf 1062939679261089828) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 7674638252865355120666) (lf 139103053717661) (lf 139103053717661)) (lf 3293453)) (node (node (lf 55528894341157) (lf 86864371630104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581245) (lf 1112510068198965328) (lf 1581245) (lf 1581245)) (node (lf 134705543946405) (lf 8191246178216592326704) (lf 134705543946405) (lf 134705543946405)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 105559559241772) (lf 11745419407) (lf 11745419407)) (node (lf 15906513101) (lf 108860778528776) (lf 15906513101) (lf 15906513101)) (lf 111830139851395718072385586)) (node (node (lf 1728659) (lf 107213658783784) (lf 1728659) (lf 1728659)) (node (lf 93696104730989123072213014) (lf 806234502782550030) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443482325) (lf 6493992582353198022670) (lf 16443482325) (lf 16443482325)) (lf 139105067180253)) (node (node (lf 14832345229) (lf 1144024269602144328) (lf 14832345229) (lf 14832345229)) (node (lf 106115557187765) (lf 999895882286219312) (lf 106115557187765) (lf 106115557187765)) (node (lf 105784551419033653416149022) (lf 8117504225823265783834) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162395)) (node (node (lf 3154452519) (lf 7895918118056491204636) (lf 3154452519) (lf 3154452519)) (node (lf 125908377215173) (lf 14899634270) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175112361) (lf 8117459208518689669180) (lf 16175112361) (lf 16175112361)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145828) (lf 756691606870229022) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453701) (lf 6493893499862860808200) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722712109) (lf 122058944790596) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1206980094170578948) (lf 131951059927107) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132503030849705) (lf 135799215906830) (lf 132503030849705) (lf 132503030849705)) (node (lf 13893165199) (lf 6493992581253686394892) (lf 13893165199) (lf 13893165199)) (lf 7852564565)) (node (node (lf 14429708439) (lf 139651063988268) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 12013649934) (lf 8120639529) (lf 8120639529)) (node (lf 1736904) (lf 8707709957593427836942) (lf 1736904) (lf 1736904)) (lf 17114833137)) (node (node (lf 14966841503) (lf 126456924405862) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 891820490371940420) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 7305793448880598712356) (lf 15369789603) (lf 15369789603)) (lf 3522863))) (node (node (node (lf 4630618117) (lf 3260781) (lf 4630618117) (lf 4630618117)) (node (lf 11879653513) (lf 1026907584512950302) (lf 11879653513) (lf 11879653513)) (node (lf 14027399365) (lf 6936714436824497684488) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399416036) (lf 8707863122861712195676) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 783713206245908614) (lf 878307490923020316) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 417811) (lf 1112497968739041288) (lf 417811) (lf 417811)) (node (lf 1080978823360118928) (lf 8707709956493916209164) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023655)) (node (node (lf 102815008792731) (lf 1080971125033140276) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325083) (lf 846775147242684452) (lf 12819325083) (lf 12819325083)) (node (lf 53332555817045) (lf 8707863079980758712334) (lf 53332555817045) (lf 53332555817045)) (lf 3547567)) (node (node (lf 11208532131) (lf 131951059927084) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779568176) (lf 999907980940656710) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 130307497681093) (lf 7231970450385677025328) (lf 130307497681093) (lf 130307497681093)) (lf 3195197))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 864783495485456424) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679555) (lf 8117414143935113560072) (lf 1679555) (lf 1679555)) (lf 1974481)) (node (node (lf 11879456909) (lf 1080971123556745246) (lf 11879456909) (lf 11879456909)) (node (lf 16443154597) (lf 882782500765073420) (lf 16443154597) (lf 16443154597)) (node (lf 1745107) (lf 120955675049996) (lf 1745107) (lf 1745107)) (lf 16846119099)) (node (node (lf 10537361549) (lf 1026927930309902400) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977629) (lf 12013830180) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135028616763637916) (lf 7231970438291049119770) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 1026907583170199576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 1112518864292118608) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 8191291214212866113584) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 13087408152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189365801) (lf 1144024264971190316) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 8191345235418162102280) (lf 13758931085) (lf 13758931085)) (lf 2007219)) (node (node (lf 14295474309) (lf 92367030124555) (lf 14295474309) (lf 14295474309)) (node (lf 1515671) (lf 846754799298174990) (lf 1515671) (lf 1515671)) (node (lf 52232641372183) (lf 8117306060842591354894) (lf 52232641372183) (lf 52232641372183)) (lf 16980549821)) (node (node (lf 17044242358287) (lf 1135023667417153620) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021021) (lf 1062946277069520944) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144036915530088654) (lf 8707854079378573721626) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3375389)) (node (node (lf 11745435815) (lf 6862945485923151052828) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 15839158380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131956832239784) (lf 8707854098070271393852) (lf 131956832239784) (lf 131956832239784)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 86869472018462) (lf 11342766245) (lf 11342766245)) (node (lf 1477224663142137864) (lf 8117206978352254140424) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 62129722662957) (lf 8707800060372300988486) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85771571798148) (lf 139651064135806) (lf 85771571798148) (lf 85771571798148)) (node (lf 132503030800529) (lf 135802302988339) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434569) (lf 8117306059743079727116) (lf 62127843434569) (lf 62127843434569)) (lf 16980549845)) (node (node (lf 153935386189846) (lf 900827139535339566) (lf 153935386189846) (lf 153935386189846)) (node (lf 12953526441) (lf 846761396367941658) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 8707745986390446866446) (lf 6376087579) (lf 6376087579)) (lf 17047716080)) (node (node (lf 12953313437) (lf 138551552344184) (lf 12953313437) (lf 12953313437)) (node (lf 12953575583) (lf 1112510067393658948) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 8707755005684329529380) (lf 1876069) (lf 1876069)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 15704899746) (lf 900812289283031080) (lf 15704899746) (lf 15704899746)) (node (lf 13490495625) (lf 8191093033839028895752) (lf 13490495625) (lf 13490495625)) (lf 1135039063399366860)) (node (node (lf 927837191354310790) (lf 1026927927893983260) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466515) (lf 1112503466297262088) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 8191237151226128269324) (lf 6107603027) (lf 6107603027)) (lf 206716307161144)) (node (node (lf 981886983818403986) (lf 900827140340645946) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 891811143516471332) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 6936714446720102334490) (lf 68725987057749) (lf 68725987057749)) (lf 3178761)) (node (node (lf 1859747) (lf 1080973871396290632) (lf 1859747) (lf 1859747)) (node (lf 1441187618913452080) (lf 1062958371697426502) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 7305793455477668479024) (lf 15906676933) (lf 15906676933)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 1134999473396383784) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794255) (lf 7674728314962298044424) (lf 1794255) (lf 1794255)) (lf 958547)) (node (node (lf 114910844559497) (lf 107213658357800) (lf 114910844559497) (lf 114910844559497)) (node (lf 466983) (lf 9395658764) (lf 466983) (lf 466983)) (node (lf 14832804037) (lf 6493947546356924235790) (lf 14832804037) (lf 14832804037)) (lf 68726792364093)) (node (node (lf 121506572230797) (lf 1135014321366990912) (lf 121506572230797) (lf 121506572230797)) (node (lf 33538661785629) (lf 1112496871911751728) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690034775) (lf 7305793443383040573466) (lf 53332690034775) (lf 53332690034775)) (lf 3391763)) (node (node (lf 125906229436579) (lf 6442811416) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630403) (lf 16577593424) (lf 1630403) (lf 1630403)) (node (lf 1108012517094375590) (lf 8707854091473201627184) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 13087408172) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688745) (lf 8412580087702768582708) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898083468) (lf 122054918258696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056371)) (node (node (lf 116560313417874) (lf 1144021519011135528) (lf 116560313417874) (lf 116560313417874)) (node (lf 1564839) (lf 891790796242968590) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 6936768483318561112078) (lf 14430134471) (lf 14430134471)) (lf 139104664527069)) (node (node (lf 52231030431759) (lf 125357412614240) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697948) (lf 11812134960) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1144036915261587614) (lf 6936768495413189017636) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3522847)) (node (node (lf 15503515811) (lf 810733698323677212) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848834) (lf 5682227753418909384712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 129754989428796) (lf 1925227) (lf 1925227)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 8855392004271011168284) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 7674476113383164837896) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 108864805060676) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812294115631238) (lf 109964250185800) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62126769446953) (lf 1080969471202164800) (lf 62126769446953) (lf 62126769446953)) (node (lf 6375989319) (lf 78074720927756) (lf 6375989319) (lf 6375989319)) (lf 8389599349)) (node (node (lf 2080579607) (lf 109964249595948) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 1112503466699915278) (lf 4362543157) (lf 4362543157)) (node (lf 122609976631447) (lf 8191147080333092323342) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884832141374)) (node (node (lf 10671579279) (lf 138551552344160) (lf 10671579279) (lf 10671579279)) (node (lf 4362592303) (lf 1112496872717058108) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818512) (lf 8191147092427720228900) (lf 193520556818512) (lf 193520556818512)) (lf 3408169))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 864777996316704798) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 6936669400828223897608) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314407980) (lf 122059079008326) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 131954482479128) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880016) (lf 738665109102297096) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1513271053890756686) (lf 7674638245168773726220) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1135041811574325428)) (node (node (lf 32437673631771) (lf 878304193998700596) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091634) (lf 10335182874) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070931) (lf 8707754993589701623822) (lf 14967070931) (lf 14967070931)) (lf 16913400000)) (node (node (lf 12886196380) (lf 85771571003420) (lf 12886196380) (lf 12886196380)) (node (lf 12819226783) (lf 13153894451) (lf 12819226783) (lf 12819226783)) (node (lf 59930162274341) (lf 114360215797796) (lf 59930162274341) (lf 59930162274341)) (lf 3473719))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 9297969753449839362088) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 7305703361494888349704) (lf 745551) (lf 745551)) (lf 1657386792527724592)) (node (node (lf 9731956873) (lf 878300893987373086) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447589) (lf 12013600776) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 8191246158425383026700) (lf 1744981) (lf 1744981)) (lf 8523833403)) (node (node (lf 51131384569883) (lf 1080971125435793466) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 990890335318802468) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 90170288537626) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3195149)) (node (node (lf 29140078370853) (lf 85764859985944) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 16577511494) (lf 12953559225) (lf 12953559225)) (node (lf 134706081079493) (lf 107763951239216) (lf 134706081079493) (lf 134706081079493)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 11879702671) (lf 1135006070465789996) (lf 11879702671) (lf 11879702671)) (node (lf 1053962173398220994) (lf 8117459179931387346952) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 811091)) (node (node (lf 10109185075051814371347) (lf 864783491928686632) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 516135) (lf 806229005224329230) (lf 516135) (lf 516135)) (node (lf 2007253) (lf 8191048001141289992206) (lf 2007253) (lf 2007253)) (lf 16980599021)) (node (node (lf 14832345229) (lf 1080973874818842696) (lf 14832345229) (lf 14832345229)) (node (lf 95509714830349899919622172) (lf 990888681219186736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 52232909938719) (lf 8117459189826991996954) (lf 52232909938719) (lf 52232909938719)) (lf 3473689)) (node (node (lf 8412526037914533249156) (lf 109959216431128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 14765416540) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128745) (lf 7305793462074738245692) (lf 16175128745) (lf 16175128745)) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 1144000075715575836) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 76974940848136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 125357412974692) (lf 221195) (lf 221195)) (node (lf 11216124835161333661736) (lf 109959216627784) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14966989007) (lf 7674539165976971395084) (lf 14966989007) (lf 14966989007)) (lf 8389566565)) (node (node (lf 10671546515) (lf 131954482479148) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 1062947927880466446) (lf 4362543129) (lf 4362543129)) (node (lf 14363033800) (lf 7305757407988951777294) (lf 14363033800) (lf 14363033800)) (lf 17114816703)) (node (node (lf 14966579351) (lf 125357412778084) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 1062952874139287612) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 8117414159328276348964) (lf 7181492323) (lf 7181492323)) (lf 3522857))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 1026907583170740254) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 8707556831907562078216) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639781) (lf 120960238452816) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9961593105864873598986) (lf 878297595318222876) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 434227) (lf 1112492471180820488) (lf 434227) (lf 434227)) (node (lf 1080978823360118984) (lf 96766418878476) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 974951)) (node (node (lf 85232590957989897477251082) (lf 107214464090164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107355) (lf 792723697793630244) (lf 12685107355) (lf 12685107355)) (node (lf 16846119067) (lf 114358739402766) (lf 16846119067) (lf 16846119067)) (lf 3252619)) (node (node (lf 1335331) (lf 109960827043884) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1112503470458011718) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 8707863092075386617892) (lf 15906676963) (lf 15906676963)) (lf 3440955))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 837761897721184296) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 96766150443016) (lf 876635) (lf 876635)) (lf 16175177937)) (node (node (lf 14026940559) (lf 963877533244899358) (lf 14026940559) (lf 14026940559)) (node (lf 12685058213) (lf 806241099718197260) (lf 12685058213) (lf 12685058213)) (node (lf 1531287651155091538) (lf 8707800028486463782924) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980598971)) (node (node (lf 10537361549) (lf 900827140743299136) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860077) (lf 1062947929356861476) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703500) (lf 8117360110635189665818) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3326221)) (node (node (lf 88253503491431971867082756) (lf 810734797835190296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526449) (lf 999913478498795600) (lf 12953526449) (lf 12953526449)) (node (lf 9003074083391570215076) (lf 8707755012281399296048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226767) (lf 963880277192015916) (lf 12819226767) (lf 12819226767)) (node (lf 14027432077) (lf 8117504215927661133832) (lf 14027432077) (lf 14027432077)) (lf 2056437)) (node (node (lf 10403111059) (lf 1026927928699289640) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 1112479277443743758) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 6936714440123032567822) (lf 16443416773) (lf 16443416773)) (lf 139105067049149)) (node (node (lf 14832607389) (lf 116561319559252) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187741) (lf 1112511165563125808) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664121374) (lf 8191291202118238208026) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195163)) (node (node (lf 6912548903) (lf 711654509474201628) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172896167502018) (lf 14899142750) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369576617) (lf 8707755018878469062716) (lf 15369576617) (lf 15369576617)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 9297915704756752678942) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 40136939708425) (lf 6936615357632695353352) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565189677) (lf 129755526299716) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1206988890263601156) (lf 131954482741360) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 106114751783057) (lf 135800021213210) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966972559) (lf 6936714439023520940044) (lf 14966972559) (lf 14966972559)) (lf 7852564533)) (node (node (lf 14429642887) (lf 878300895061114926) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 738675004706947098) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 103363622961166) (lf 1794139) (lf 1794139)) (lf 17114833089)) (node (node (lf 122606218043535) (lf 1135033563021803622) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 1112497972765573188) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 8707745998485074772004) (lf 15772475619) (lf 15772475619)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 12416524425) (lf 810740295393443880) (lf 12416524425) (lf 12416524425)) (node (lf 114912455598217) (lf 7305649318299359805448) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152652) (lf 122060555403356) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 927828394321764486) (lf 900827138327379996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482931) (lf 936823494652878856) (lf 1482931) (lf 1482931)) (node (lf 1080978823360086160) (lf 103363488743436) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2023639)) (node (node (lf 837756402579759250) (lf 107214464286772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845889723) (lf 846766897885577252) (lf 16845889723) (lf 16845889723)) (node (lf 53332555816989) (lf 122055320911886) (lf 53332555816989) (lf 53332555816989)) (lf 3358983)) (node (node (lf 1351843) (lf 9664659500) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 1112511167039520838) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307497681061) (lf 7305757426680649449520) (lf 130307497681061) (lf 130307497681061)) (lf 3277117))) (node (node (node (lf 79187223900077411688054791) (lf 3473785) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 59927477723149) (lf 9298023796645367906344) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 8191201120230085984264) (lf 1794253) (lf 1794253)) (lf 1974449)) (node (node (lf 14026940557) (lf 107212987891742) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 936847138179645452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785989) (lf 122055186694156) (lf 121510330785989) (lf 121510330785989)) (lf 9372081034554964132026)) (node (node (lf 12684861595) (lf 1035935129564659776) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 11006828580) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 7305757414586021543962) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3260687)) (node (node (lf 88255274414894044026257412) (lf 86869471903768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 13959299123) (lf 565315) (lf 565315)) (node (lf 15504007367) (lf 8707800048277673082928) (lf 15504007367) (lf 15504007367)) (lf 3211591))) (node (node (node (lf 79791760605869319544422404) (lf 107212853870620) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737416622125) (lf 1080980466318344236) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906611405) (lf 8707854069482969071624) (lf 15906611405) (lf 15906611405)) (lf 2056439)) (node (node (lf 14295670941) (lf 92367030345768) (lf 14295670941) (lf 14295670941)) (node (lf 1564851) (lf 846775145766289422) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248672278) (lf 8191093037137563779086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980484317)) (node (node (lf 34636696870927) (lf 117660831187030) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472885) (lf 1112518862144634928) (lf 139101174472885) (lf 139101174472885)) (node (lf 1004422578034032798) (lf 120956614574106) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359007)) (node (node (lf 11342766215) (lf 7084306414808068325404) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 15838666860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 126459139653800) (lf 120958896275516) (lf 126459139653800) (lf 126459139653800)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 810734800788160542) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 8190993954647226564616) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 114362497499206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918820095555379332) (lf 13086588952) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132504104607889) (lf 135804450734131) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 8707601870102859120652) (lf 62128917192777) (lf 62128917192777)) (lf 16980549813)) (node (node (lf 1261038683667218440) (lf 107214061436974) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105565532881064) (lf 891811142845382682) (lf 105565532881064) (lf 105565532881064)) (node (lf 14967087323) (lf 107761669537806) (lf 14967087323) (lf 14967087323)) (lf 139654890127552)) (node (node (lf 12953313425) (lf 139651063988344) (lf 12953313425) (lf 12953313425)) (node (lf 17114341567) (lf 999906881429028932) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520133) (lf 108862657576996) (lf 59930162520133) (lf 59930162520133)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 15704998062) (lf 6862999535715749363752) (lf 15704998062) (lf 15704998062)) (node (lf 1712329) (lf 8707601867903835865096) (lf 1712329) (lf 1712329)) (lf 1974385)) (node (node (lf 79724190736521) (lf 107212853674012) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 990890333439754248) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 8707745985290935238668) (lf 5704933395) (lf 5704933395)) (lf 2056315)) (node (node (lf 981886983952621714) (lf 954870335869190202) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 936838887815667748) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 7305649328194964455450) (lf 53332555767837) (lf 53332555767837)) (lf 3211529)) (node (node (lf 1351717) (lf 109960827437128) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 1112518863621029958) (lf 12953575613) (lf 12953575613)) (node (lf 15906676901) (lf 7674728336952530599984) (lf 15906676901) (lf 15906676901)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994319) (lf 1134999473396580392) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925327) (lf 8117450172732132589576) (lf 1925327) (lf 1925327)) (lf 958515)) (node (node (lf 14027202705) (lf 878297596123529256) (lf 14027202705) (lf 14027202705)) (node (lf 466967) (lf 12013633548) (lf 466967) (lf 466967)) (node (lf 16443482325) (lf 6936669404126758780942) (lf 16443482325) (lf 16443482325)) (lf 14020088513050675347516)) (node (node (lf 1286285) (lf 1144021520621748288) (lf 1286285) (lf 1286285)) (node (lf 68723570810925) (lf 891809487940640816) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034719) (lf 8191237158922709663770) (lf 53332690034719) (lf 53332690034719)) (lf 3522835)) (node (node (lf 125906229469349) (lf 8053424152) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 999920075568562268) (lf 1728707) (lf 1728707)) (node (lf 16175128805) (lf 120958090969136) (lf 16175128805) (lf 16175128805)) (lf 3457353))) (node (node (node (lf 756683911430455428) (lf 107214061830190) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446959) (lf 98964100350004) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695823) (lf 129751499767816) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 116560313335940) (lf 107214061027372) (lf 116560313335940) (lf 116560313335940)) (node (lf 1564823) (lf 891811142040076302) (lf 1564823) (lf 1564823)) (node (lf 14967038151) (lf 7231916388498450808846) (lf 14967038151) (lf 14967038151)) (lf 139104664395965)) (node (node (lf 10551816850382935736334) (lf 126456924258400) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1135012671898730652) (lf 16577331248) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9371950412022486253726) (lf 7231916400593078714404) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195173)) (node (node (lf 11745419399) (lf 837755296490553372) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 6051162634893771505672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742819) (lf 7674737355146901635140) (lf 7315742819) (lf 7315742819)) (lf 3473751))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 963856088607408156) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 8117197971152999383048) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941739) (lf 8117504248913009967172) (lf 1941739) (lf 1941739))) (node (node (lf 900812294115631236) (lf 116561319952468) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11215908654132681343016) (lf 105561170116672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302181903) (lf 6493947545257412608012) (lf 5302181903) (lf 5302181903)) (lf 8121131109)) (node (node (lf 5838675991) (lf 13087014956) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 990869989521514510) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 8707655914397899292686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884563509310)) (node (node (lf 12819095707) (lf 139651063988320) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 990895278289027123) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 8707655926492527198244) (lf 1859683) (lf 1859683)) (lf 3424553))) (node (node (node (lf 873787397950718084) (lf 3457383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879653541) (lf 864777997927317534) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 7231817306008113594376) (lf 14027399367) (lf 14027399367)) (node (lf 13429788191944845590572) (lf 129755660517446) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879698046982) (lf 13087211544) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8855301943827497287824) (lf 806234502379896840) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1513271053890756680) (lf 8117360102938608271372) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2023543)) (node (node (lf 50029859659795) (lf 878307492533633076) (lf 50029859659795) (lf 50029859659795)) (node (lf 94905178124558541550665754) (lf 12013748250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846151899) (lf 108861181181966) (lf 16846151899) (lf 16846151899)) (lf 3162371)) (node (node (lf 105563720745104) (lf 1080949682140479516) (lf 105563720745104) (lf 105563720745104)) (node (lf 17114325167) (lf 13154803780) (lf 17114325167) (lf 17114325167)) (node (lf 64328208785445) (lf 8191345250811324891172) (lf 64328208785445) (lf 64328208785445)) (lf 3522871))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (node (lf 59926672416805) (lf 9371756729744811786280) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 7674638242969750470664) (lf 876623) (lf 876623)) (lf 1974509)) (node (node (lf 97316511015049) (lf 878304192522305566) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685090997) (lf 9127780360) (lf 12685090997) (lf 12685090997)) (node (lf 51132995625029) (lf 8707754992490189996044) (lf 51132995625029) (lf 51132995625029)) (lf 8255266875)) (node (node (lf 51131384569869) (lf 107214866939962) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 990882085961695268) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 7231916395095520575514) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3244301)) (node (node (lf 55528357437477) (lf 1080949679992307736) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559217) (lf 990906273405468723) (lf 12953559217) (lf 12953559217)) (node (lf 134706081079461) (lf 7674737344151785357360) (lf 134706081079461) (lf 134706081079461)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 900822184887795756) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432133) (lf 8191246156226359771144) (lf 14027432133) (lf 14027432133)) (lf 811059)) (node (node (lf 1237139) (lf 878307491728326696) (lf 1237139) (lf 1237139)) (node (lf 516119) (lf 1112473779885522958) (lf 516119) (lf 516119)) (node (lf 134705007206597) (lf 8707556835206096961550) (lf 134705007206597) (lf 134705007206597)) (lf 16980599005)) (node (node (lf 14832607389) (lf 109964249989192) (lf 14832607389) (lf 14832607389)) (node (lf 95509714816837451367415836) (lf 990888683031461936) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825364418591) (lf 8707755000186771390490) (lf 69825364418591) (lf 69825364418591)) (lf 3490073)) (node (node (lf 1026919682161262724) (lf 131948912312344) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 16577691740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503794345) (lf 8707746011679214305340) (lf 15503794345) (lf 15503794345)) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 9298239962830412316700) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 5682236760618164142088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722712165) (lf 8707854102468317904964) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1155085) (lf 126456924602470) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 126451891093600) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027448463) (lf 8191048000041778364428) (lf 14027448463) (lf 14027448463)) (lf 8389566549)) (node (node (lf 14429642899) (lf 13087211564) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 1112518859862933518) (lf 8120705081) (lf 8120705081)) (node (lf 1753300) (lf 8117414147233648443406) (lf 1753300) (lf 1753300)) (lf 17114587327)) (node (node (lf 12819095695) (lf 1135032463510175844) (lf 12819095695) (lf 12819095695)) (node (lf 8523341883) (lf 12616958003) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 8707709969688055742500) (lf 15504023779) (lf 15504023779)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222793) (lf 1080950779504492574) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512009) (lf 84671522357256) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091621) (lf 122059750096976) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96216999387271) (lf 878300893853155356) (lf 96216999387271) (lf 96216999387271)) (node (lf 483379) (lf 882803942382665736) (lf 483379) (lf 483379)) (node (lf 941365585509941392) (lf 7231970430594467725324) (lf 941365585509941392) (lf 941365585509941392)) (lf 974935)) (node (node (lf 85232590957988797898440714) (lf 1026927929504596020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845873339) (lf 806241101328810020) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675162) (lf 8707854072781503954958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 2617548835) (lf 9664462892) (lf 2617548835) (lf 2617548835)) (node (lf 35738356260913) (lf 990900775847247923) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369789637) (lf 122056797306916) (lf 15369789637) (lf 15369789637)) (lf 3522875))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 9297996775047603634216) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328519692063621130) (lf 7231970428395444469768) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16175177905)) (node (node (lf 114910844559503) (lf 107212987695134) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702859460773) (lf 882782497342382092) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804051) (lf 114358605185036) (lf 14832804051) (lf 14832804051)) (lf 17114816731)) (node (node (lf 12684861595) (lf 954870336271843392) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 1062939679999754276) (lf 68723570860061) (lf 68723570860061)) (node (lf 995415378645057692) (lf 8707655920994969059354) (lf 995415378645057692) (lf 995415378645057692)) (lf 3162383)) (node (node (lf 88255274414894044227608610) (lf 864777994168942616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581241) (lf 1112511167710609488) (lf 1581241) (lf 1581241)) (node (lf 1892455) (lf 108863462883376) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 855780697969049742) (lf 1080973869248479276) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 8707800026287440527368) (lf 14832738501) (lf 14832738501)) (lf 2007267)) (node (node (lf 14161240211) (lf 1035935127954047016) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 792711603165724686) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 7305649321597894688782) (lf 1761367) (lf 1761367)) (lf 16980549869)) (node (node (lf 121508719730829) (lf 1080980471888609364) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665309) (lf 1062946276330856496) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 8707800036183045177370) (lf 140202699612375) (lf 140202699612375)) (lf 3244315)) (node (node (lf 6912598055) (lf 9371657643955939688476) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 16577708126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16174882985) (lf 108864268189756) (lf 16174882985) (lf 16174882985)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 86867861405726) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453641) (lf 7305550239107557474312) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 8117504250012521594950) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1206988891270258698) (lf 13087408248) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030849681) (lf 98417297514532) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 7231862344203410636812) (lf 1712209) (lf 1712209)) (lf 112434676557187076642734132)) (node (node (lf 963857191810515078) (lf 878304193596047406) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526453) (lf 792718200235491354) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 7305793436785970806798) (lf 6376104027) (lf 6376104027)) (lf 17114734785)) (node (node (lf 8191210140077751713934) (lf 131954482544752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 936856486645727300) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 107763145932836) (lf 15504007331) (lf 15504007331)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 837761893560320040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646789) (lf 7674584199774221926408) (lf 1646789) (lf 1646789)) (node (lf 1135039063399416012) (lf 129757136912476) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 927837190414786694) (lf 954870333855924252) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1532083) (lf 936847137911209992) (lf 1532083) (lf 1532083)) (node (lf 1080978823225868432) (lf 7305793435686459179020) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 206716307161204)) (node (node (lf 981871590655615122) (lf 1135014320561684532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 882803944261713956) (lf 16845856923) (lf 16845856923)) (node (lf 51133398294557) (lf 129751902421006) (lf 51133398294557) (lf 51133398294557)) (lf 3383707)) (node (node (lf 15235063971) (lf 900818891184865332) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047702576) (lf 1062958370958917683) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 125909316706469) (lf 8707709976285125509168) (lf 125909316706469) (lf 125909316706469)) (lf 3309885))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865974057410596) (lf 9371810772940340330536) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1925325) (lf 8707709954294892953608) (lf 1925325) (lf 1925325)) (lf 16174948529)) (node (node (lf 11879456905) (lf 1135014319085289502) (lf 11879456905) (lf 11879456905)) (node (lf 466995) (lf 1112503466565697548) (lf 466995) (lf 466995)) (node (lf 14832804051) (lf 129751768203276) (lf 14832804051) (lf 14832804051)) (lf 2072701)) (node (node (lf 14832345243) (lf 1080971125838446656) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311917) (lf 846773490995847216) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616360984732) (lf 8707709964190497603610) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3326223)) (node (node (lf 88255274414894044227608580) (lf 1134993975837704216) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 581699) (lf 13960110160) (lf 581699) (lf 581699)) (node (lf 15504007335) (lf 114361021104176) (lf 15504007335) (lf 15504007335)) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 107212988088350) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688749) (lf 131948912312364) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832738445) (lf 120955406614536) (lf 14832738445) (lf 14832738445)) (lf 2056419)) (node (node (lf 98966516678788) (lf 107213658980392) (lf 98966516678788) (lf 98966516678788)) (node (lf 1466535) (lf 1112492471583473678) (lf 1466535) (lf 1466535)) (node (lf 12618104419007622332438) (lf 8707601871202370748430) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980484285)) (node (node (lf 52228882915343) (lf 1135024766928781398) (lf 52228882915343) (lf 52228882915343)) (node (lf 864795044787683484) (lf 11811577904) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1144036915530088606) (lf 122056126218266) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3440927)) (node (node (lf 15503532199) (lf 756690507358601244) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 16577822828) (lf 1630279) (lf 1630279)) (node (lf 131956832010408) (lf 8707863105269526151228) (lf 131956832010408) (lf 131956832010408)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 810734802398773278) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 8707502788712033533960) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429613) (lf 8707854103567829532742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112159850864772) (lf 107214463729688) (lf 112159850864772) (lf 112159850864772)) (node (lf 864788446912512144) (lf 2023475) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12396716473473078771784) (lf 90169349013516) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16443547861)) (node (node (lf 153935386189832) (lf 1080971124630487086) (lf 153935386189832) (lf 153935386189832)) (node (lf 1531963) (lf 1112503467505221658) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 7674737325460087685134) (lf 14832853203) (lf 14832853203)) (lf 17047716032)) (node (node (lf 12953297041) (lf 9664036888) (lf 12953297041) (lf 12953297041)) (node (lf 12819325103) (lf 1112511166905303108) (lf 12819325103) (lf 12819325103)) (node (lf 55531981545509) (lf 8117504231320823922724) (lf 55531981545509) (lf 55531981545509)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 15704998050) (lf 7084360464600666636328) (lf 15704998050) (lf 15704998050)) (node (lf 14027399305) (lf 90169080578056) (lf 14027399305) (lf 14027399305)) (lf 62129722499121)) (node (node (lf 9731956877) (lf 1135014318951071772) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864357) (lf 999897532694511624) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 107761535320076) (lf 14430150867) (lf 14430150867)) (lf 8523849851)) (node (node (lf 1286173) (lf 963877535123947578) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 936847139790258212) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 7674584209669826576410) (lf 68725987057693) (lf 68725987057693)) (lf 3227913)) (node (node (lf 24741763391523) (lf 131951059927136) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575601) (lf 13288128563) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 8117450194722365145136) (lf 16443547845) (lf 16443547845)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 1360121175547961382) (lf 1144006672785539112) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1794243) (lf 8707745983091911983112) (lf 1794243) (lf 1794243)) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 878300894658461736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 516147) (lf 9396215820) (lf 516147) (lf 516147)) (node (lf 1810645) (lf 7231817309306648477710) (lf 1810645) (lf 1810645)) (lf 14020088513050675216444)) (node (node (lf 1548445) (lf 963880284506996808) (lf 1548445) (lf 1548445)) (node (lf 68723570810909) (lf 891809491229130800) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 8707745992987516633114) (lf 69825498701911) (lf 69825498701911)) (lf 3375385)) (node (node (lf 125906229436549) (lf 95665565057048) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 1062970465587003443) (lf 1859779) (lf 1859779)) (node (lf 15504023753) (lf 8707863098672456384560) (lf 15504023753) (lf 15504023753)) (lf 3162443))) (node (node (node (lf 900799099506311300) (lf 107214464483380) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605737) (lf 9298239976024551850036) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465223) (lf 6493893502061884063756) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 954862087519223940) (lf 107214463729708) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1368215) (lf 1112497969141694478) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 7305703364793423233038) (lf 14967038103) (lf 14967038103)) (lf 139104127525053)) (node (node (lf 10551960982613777399830) (lf 131948912312387) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1135012671898681500) (lf 882808885621522483) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 53332690051153) (lf 7305703376888051138596) (lf 53332690051153) (lf 53332690051153)) (lf 3227941)) (node (node (lf 15503581351) (lf 85768349777948) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 6936606350433440595976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255283307) (lf 8117459212916736180292) (lf 8255283307) (lf 8255283307)) (lf 3539287))))) (node (node (node (node (node (lf 548869) (lf 3342685) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 9371909845535072895004) (lf 26940786663433) (lf 26940786663433)) (node (lf 7896134315035445444742) (lf 8190984947447971807240) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925347) (lf 8191291225207982391364) (lf 1925347) (lf 1925347))) (node (node (lf 106507) (lf 117660831580246) (lf 106507) (lf 106507)) (node (lf 11216124826914795126824) (lf 9298239982621621616704) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6375989263) (lf 7231817308207136849932) (lf 6375989263) (lf 6375989263)) (lf 8121131093)) (node (node (lf 2080563219) (lf 125357412614188) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 990890333842407438) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 96766553096206) (lf 14430150857) (lf 14430150857)) (lf 14093884496544902398014)) (node (node (lf 14966579355) (lf 1035953271707844708) (lf 14966579355) (lf 14966579355)) (node (lf 8523358271) (lf 1062952873400696883) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 96768029491236) (lf 6913040483) (lf 6913040483)) (lf 3457321))) (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 900806793335734302) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 7305604282303086018568) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788193594314358828) (lf 8191345275000580702288) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9961593097067773902854) (lf 138551552344088) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1080969475564830864) (lf 1112479277041090568) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 114912724066449) (lf 8191147079233580695564) (lf 114912724066449) (lf 114912724066449)) (lf 991351)) (node (node (lf 85231410240267290920763402) (lf 900827139937992756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819341499) (lf 10335739930) (lf 12819341499) (lf 12819341499)) (node (lf 14967070875) (lf 8117504219226196017166) (lf 14967070875) (lf 14967070875)) (lf 3195139)) (node (node (lf 12886196368) (lf 810740301567524904) (lf 12886196368) (lf 12886196368)) (node (lf 17114325151) (lf 13154312260) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426148) (lf 8707854084876131860516) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3195253) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350157) (lf 7084387486198430908456) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 8117360100739585015816) (lf 647179) (lf 647179)) (lf 16175177937)) (node (node (lf 114908697059465) (lf 900827138461597726) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622757) (lf 16577003528) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045637) (lf 108861046964236) (lf 64327672045637) (lf 64327672045637)) (lf 17114833147)) (node (node (lf 1279072875734867994) (lf 1135014320964337722) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 68723570860085) (lf 999897534573559844) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 7305703371390492999706) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3260685)) (node (node (lf 55528894308389) (lf 756691601501437976) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559217) (lf 990906279244038224) (lf 12953559217) (lf 12953559217)) (node (lf 130307497435301) (lf 8117459201921619902512) (lf 130307497435301) (lf 130307497435301)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015240155279) (lf 1135009369000722476) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832771277) (lf 8707754990291166740488) (lf 14832771277) (lf 14832771277)) (lf 679987)) (node (node (lf 1269907) (lf 900827139132686376) (lf 1269907) (lf 1269907)) (node (lf 974871) (lf 738668407637180430) (lf 974871) (lf 974871)) (node (lf 14832804037) (lf 84671925010446) (lf 14832804037) (lf 14832804037)) (lf 16980598973)) (node (node (lf 12684861581) (lf 1135017070347386952) (lf 12684861581) (lf 12684861581)) (node (lf 95509714830349899516968988) (lf 1112510066051481648) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664186958) (lf 108861986488346) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3522841)) (node (node (lf 1368103) (lf 8053850136) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 14898937907) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112393) (lf 107764756545596) (lf 16175112393) (lf 16175112393)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 756691605259616286) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 6051171642093026263048) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 120959433146436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957888517) (lf 131951059927051) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318524493969) (lf 131949449314400) (lf 97318524493969) (lf 97318524493969)) (node (lf 14966972615) (lf 84671790792716) (lf 14966972615) (lf 14966972615)) (lf 8389566517)) (node (node (lf 10671546503) (lf 138551552344108) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 9529876494) (lf 3825541145) (lf 3825541145)) (node (lf 1753288) (lf 8191201123528620867598) (lf 1753288) (lf 1753288)) (lf 1148555360443547838)) (node (node (lf 14966579343) (lf 1080990367493259366) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 12617932860) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 103365099356196) (lf 15772459235) (lf 15772459235)) (lf 3440943))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 12416589993) (lf 86869472444446) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 6493992579054663139336) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167116) (lf 129756331606096) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938927759) (lf 878304192388087836) (lf 96217938927759) (lf 96217938927759)) (node (lf 417827) (lf 891811141637423112) (lf 417827) (lf 417827)) (node (lf 8855378520966094717072) (lf 7305757406889440149516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2089207)) (node (node (lf 85232590957989897410068490) (lf 1035935128759353396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 138001394393243) (lf 846766893926080548) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 120955809267726) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 6644080675) (lf 125353990062124) (lf 6644080675) (lf 6644080675)) (node (lf 35738222010417) (lf 990900781685899334) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369789605) (lf 129753378816036) (lf 15369789605) (lf 15369789605)) (lf 3178813))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723173) (lf 9371783751342576058408) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695949) (lf 7305757404690416893960) (lf 1695949) (lf 1695949)) (lf 132507057660081)) (node (node (lf 9731940489) (lf 1026927928028200990) (lf 9731940489) (lf 9731940489)) (node (lf 16443220149) (lf 882803942651101196) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 8707854071681992327180) (lf 14295916741) (lf 14295916741)) (lf 17114816699)) (node (node (lf 14832345243) (lf 107215269396544) (lf 14832345243) (lf 14832345243)) (node (lf 35738221977645) (lf 11006271524) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135028616763703452) (lf 96767358402586) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 86867861291032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581233) (lf 1062963869255565392) (lf 1581233) (lf 1581233)) (node (lf 1612353544697692198) (lf 8117504237917893689392) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 13087014923) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 109959216431148) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 114358336749576) (lf 15906480325) (lf 15906480325)) (lf 2007251)) (node (node (lf 14295474323) (lf 1080971124227833896) (lf 14295474323) (lf 14295474323)) (node (lf 1515687) (lf 1112485874513608718) (lf 1515687) (lf 1515687)) (node (lf 52232641470535) (lf 7674584203072756809742) (lf 52232641470535) (lf 52232641470535)) (lf 16980549853)) (node (node (lf 1302559) (lf 116561319755860) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 1062947930162167856) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 114359544709146) (lf 140202699579551) (lf 140202699579551)) (lf 3277083)) (node (node (lf 11342766243) (lf 6641584557038233780252) (lf 11342766243) (lf 11342766243)) (node (lf 8412634141899923931268) (lf 15838576691) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131956832239816) (lf 114361826410556) (lf 131956832239816) (lf 131956832239816)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 1080950779504066590) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 7674485120582419595272) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930661) (lf 8191291226307494019142) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997285959254020) (lf 138551552508028) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751733905) (lf 135801497608240) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412361) (lf 7674584201973245181964) (lf 53331750412361) (lf 53331750412361)) (lf 16980549861)) (node (node (lf 153933305790472) (lf 878307492130979886) (lf 153933305790472) (lf 153933305790472)) (node (lf 12416622761) (lf 1112485875318915098) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 8191237152325639897102) (lf 6241869851) (lf 6241869851)) (lf 16980517057)) (node (node (lf 10671595665) (lf 1135039060579942512) (lf 10671595665) (lf 10671595665)) (node (lf 12953575599) (lf 1112503470323793988) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 7674737337554715590692) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309873))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 12483674274) (lf 864783491727196200) (lf 12483674274) (lf 12483674274)) (node (lf 13490495625) (lf 8117306057544056471560) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598604) (lf 129757271130206) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 927837191354318991) (lf 85768349966364) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466531) (lf 936823497270362120) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8117450174931155845132) (lf 5839167571) (lf 5839167571)) (lf 1693419988264583224)) (node (node (lf 981886983952629915) (lf 878307492936286266) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 1112496871106445348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 6493992588950267789338) (lf 68725718605853) (lf 68725718605853)) (lf 3424519)) (node (node (lf 1368227) (lf 109960827240520) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 1062958375723958342) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 103365904662576) (lf 16443613413) (lf 16443613413)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 92367030583336) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 103363220307976) (lf 1695939) (lf 1695939)) (lf 1007733)) (node (node (lf 14026940553) (lf 1144021518340046878) (lf 14026940553) (lf 14026940553)) (node (lf 516153) (lf 1112510063635562508) (lf 516153) (lf 516153)) (node (lf 14295916741) (lf 6051225688587089690638) (lf 14295916741) (lf 14295916741)) (lf 68727732019293)) (node (node (lf 103914386186381) (lf 107215269593152) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 882803945067020336) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 103364428267546) (lf 1826911) (lf 1826911)) (lf 3358995)) (node (node (lf 99517145063587) (lf 92365419511832) (lf 99517145063587) (lf 99517145063587)) (node (lf 1614019) (lf 13959618640) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 8191345257408394657840) (lf 15503777959) (lf 15503777959)) (lf 3342663))) (node (node (node (lf 110510650499207) (lf 107213659177000) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622121) (lf 131949449314348) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480269) (lf 8707863076682223829000) (lf 15906480269) (lf 15906480269)) (lf 2056403)) (node (node (lf 116558702723204) (lf 1135014319756378152) (lf 116558702723204) (lf 116558702723204)) (node (lf 1466519) (lf 882803942785318926) (lf 1466519) (lf 1466519)) (node (lf 14967038163) (lf 90169483231246) (lf 14967038163) (lf 14967038163)) (lf 16980353213)) (node (node (lf 52228882882575) (lf 1144031966183538774) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135012671898730676) (lf 12013928496) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1144036915530023070) (lf 129752707727386) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490079)) (node (node (lf 11745419427) (lf 9297915703657241051164) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 5239505895649074839560) (lf 56630687899719) (lf 56630687899719)) (node (lf 131956697792680) (lf 122058407919676) (lf 131956697792680) (lf 131956697792680)) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 837756398552432670) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 78074452492296) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 120959567364166) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 112160656195725) (lf 109964249595928) (lf 112160656195725) (lf 112160656195725)) (node (lf 1080969475564880040) (lf 1112466082901360648) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1513262256791076936) (lf 7231916387398939181068) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547829)) (node (node (lf 1269787) (lf 107214061633582) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 990876586591281178) (lf 34638710399003) (lf 34638710399003)) (node (lf 16846135515) (lf 8117459183229922230286) (lf 16846135515) (lf 16846135515)) (lf 139654890127552)) (node (node (lf 105563720745104) (lf 9664462872) (lf 105563720745104) (lf 105563720745104)) (node (lf 12819325087) (lf 1062957276212330564) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 8191291207615796346916) (lf 64328745918533) (lf 64328745918533)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124066) (lf 810740298346299432) (lf 128655344124066) (lf 128655344124066)) (node (lf 1646729) (lf 6936768480020026228744) (lf 1646729) (lf 1646729)) (lf 202317723697200)) (node (node (lf 97316511015053) (lf 107212987269150) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337380) (lf 1112518859460280328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698586323) (lf 7674737324360576057356) (lf 14698586323) (lf 14698586323)) (lf 8389615707)) (node (node (lf 33537051025421) (lf 107214866743354) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 936838890433151012) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 8117306067439661121562) (lf 68725718556701) (lf 68725718556701)) (lf 3326217)) (node (node (lf 55528088969251) (lf 9664659552) (lf 55528088969251) (lf 55528088969251)) (node (lf 1581247) (lf 13289021510) (lf 1581247) (lf 1581247)) (node (lf 16443547813) (lf 8191237171017337569328) (lf 16443547813) (lf 16443547813)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 9372080988917983051816) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 107761266884616) (lf 1925315) (lf 1925315)) (lf 1007699)) (node (node (lf 1204243) (lf 878304193193394216) (lf 1204243) (lf 1204243)) (node (lf 417831) (lf 16577036300) (lf 417831) (lf 417831)) (node (lf 16443416773) (lf 7305604285601620901902) (lf 16443416773) (lf 16443416773)) (lf 14020088513050138345532)) (node (node (lf 1810589) (lf 109964249792584) (lf 1810589) (lf 1810589)) (node (lf 68723570745373) (lf 936845484885434416) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690001951) (lf 107762474844186) (lf 53332690001951) (lf 53332690001951)) (lf 3408153)) (node (node (lf 810740302977712260) (lf 105559559241752) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 1062970466325332060) (lf 1613893) (lf 1613893)) (node (lf 15504023721) (lf 122057602613296) (lf 15504023721) (lf 15504023721)) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 107214867136570) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62125695672361) (lf 9298239979323086733370) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376005711) (lf 7305550241306580729868) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450)) (node (node (lf 116560313417860) (lf 107214866432044) (lf 116560313417860) (lf 116560313417860)) (node (lf 9076653869361316282518) (lf 936826793187762190) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430036119) (lf 7674638246268285353998) (lf 14430036119) (lf 14430036119)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777367054) (lf 131954482479200) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 882808893070671932) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 7674638258362913259556) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309861)) (node (node (lf 15503515783) (lf 1080949679992438812) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 7231754255613330292744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630370142566047842) (lf 8191246189211708604484) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p31298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ee3e48cbf01ae3d6a65fc447088a386465f8f291e2e3cac09f80311c2a35846fd85211d3f11b474f4f7f807e02827bec4631ef70f7433f4f7998d2082c6cd4f77803e03d23d8c85b0f613dd615d81d49ee70b1c07d4f719e4e069a7b7c46b1d2d3db61d582889ed7111c2228e25198e3cac70f4f698756069a7adcf5b18d13d9600981389e53111c2228e191e5232fa060c46b018211ec7814f638986151a7b0c03f1ebb06cc0ef4f53906e1eca66fc249048e331263fc7b70e951f2622284811ea63d747b18d231a16188c419880d0e9220c441b8805105e21243e4882b10b21da4240847f1a4211040c38cdf1eca31fc7b0813d0286347c28d84751d1e3a7c2a680cf1a2a130c60a8417005a0f8a7b0c48108fe34840c38cdf02de111c221812901be056c01e8f611a3e151c7b3c4c301ed3d96223813f01293d8e7ae847f031e388a7b0c51b08ea05a47b0480190b620027b0c4dd0a993d762408d2508f63d347ae8c689ebf208c42888689ebb3d4c23d8f5b017a02cc02f805d17862efc793815b03493d6e7128f4b198d3d6605e8e8d002202ca7abc47f1c453d5628d85769ea737b41248e249ea3015405d80b29e9f039c7524f4d80aa030c0594f4b80523c5a7a4c0e70a4e04d2746c475017a3a327a3c0291cd53c5e2228f228af71acc357857a892f125c22384410aa2153c78b84c31dd13d16229844f0ae31acc35785709e87092c7a0c2531b6d3cfe0d980249e7b05940d44f3b805201c278bcf371e2d3ce623e8dec9e6f10d479ac4e10a213cce1318ea69e2f3c5c78cc47d1c051dbe41b876e9e2f3c6478b4e8b825604b40838e8b02fd3cb60d9823e9e2f3cb427d8f2d0902114c228844f0ae63c5c2388c83083a01842034f1789023c5a78ccf2d1e3212047998f348de31b9c378867e9e6b11442278f3500c210a474a4f359a3611b46974f33811a125429784791e6313ec20e850e9e5f06cc0f04f239e4639aa796c47d08fe3c6c78f8e229e571b6412981451e53188c72980949e3f138478f4f27877e0f3417f4f2585720adc0124f239ca6188a790c20b03953c7e20e85109e3311bc23f8f191c213c7640687969e3311bc78c847d09f6380a78dc47f1c213c66237848108a6113c2b98f17831e346a78ac18f0ae53ba60188ee89e2711dc0504f119e1e087c17f4f0f84660202776c04508da3bb273bc4731ced3c360c4818d05fd38e60f58e389e1720344194f0988e202822bcc04707e115d62bc84590ae93c1e22d84610ae53c1635e87038d521c0a3a6c74d10b21ce2781c65109613c0617882ed03291f863f0844c9dff1f1c3f24efd80623bee735849f1da71d2c3db87ec8e7b212439e48659da62192192c85b1059048e156812306493be615683249def1ee477ac86710c93bce28c817502513bc67728e6a9ddf1d3c3e3c85b0f8d3bb626c83ec9dd7395c3a04ee981223b9e1f18ee58e961edc3e74ee38faa21243a84ee1901221643f14edf8d5638e23e0c7c10f86218a3cdc8510f351e9e43387a685a71a5c18c82b306e6076c1694edd8b5619fa761cec305813b6e21d84aa9db313ec2b94ed7899a19fa762c6a7060e3b1272fc21105d2397c3c04e8b85d23a2c3ba42c185560b0276ac8610fe13b4e433884a9d971a9c7654ed19d92084a3c3c83f0f0d3b3e3de884f90a2213a766c72f10a93b2e10986b71d931e1c41f88529d8f0c4435382ab0d12070c762c6b7057e3b0e3cc884c8e631cc43e04ebd9d7a046a3b0c8510ec11fee3fd8825907e20923afc8610ebd21063ae81188e6b1cd442086688f3321843cc479d8e6a1e741744ec18f7a1e164288784903f219c40f4ebf82320ba472f875c9d7b1d8442887bc907b20fc41e4ebb8d8e19fa75cc43f01011d962088aae8e5f1cbc3b24eb7856a1abc367867e87ef1aac2c383f69d6b0acc1694eb387123ac63608323855a0c8a757c81f10ce1d72756c1c50421300e40f88670f011fd643387f497ff300c5ff841118010fde1fb85d09d5718147534ea982be06a2753c1b3047108060d882009d4b148409a49f393e628f41a28a469d471a6437f4ea1876e0ba472f87b89d3f057c74ec4e70a993a6e0c38e9981ce04d204dc0410135394601f8e509d2f056c01e809a9d2b13ec2034e93905e3a4642487c89d1f11d401e8e8d82d2026a723c0411c8d3a2e42887a088130f642044e89808211c404e4e878632069a742c02f048639ac741c2871d031d0c42d87948e5739ac3a2872b0f920f9273fc7471cfb20dc4024e7b87a6168c1f24e7987a6168c01983e49cef18142314e75837219fa327c64f096139ce0e98e718f9a1dfe406877e9cdf148c33f4e6d86520614099477d805e1df4735c087012539a6019820b0826399e02680709ccb02240544e6384c602d23fbc4f30cd21fdc730c86110851f4642c87d09cbf219c3ce4e5d809e02a272dc7411cb321643a64e5790b21da272ac76b10b61d3a729c833101a1d22728c46b01391df60e7874510921df225ac48d016912ce259844f09691a3629c868d0db9204e40a88129c9f0e04156833d0645393625b84f29c971ac40fa82fe9c930e8436783369c8f11c41f74e45870a0eda721c6af1c8307f42ec4e3f83da097253cc307061a29e271ec5870b4d38ee18182ab03920d3c15f421d845e087417f4e398b0e173a35ac6a70d69) (ReplayFast.packedGroup 6 0xba43e187a4866f030c05e818f066e03047b787970f66111c22284431c5638bc6668c6f04921b6404a80290e921d2c3a1880d0f6e216c41987b5100e1cec31285470b32130c7cd82030506082c1b38da305763e5e0218f969f3701340388f79881e14427b7c0c108fa1eca3b5c85b0ed53db600f80fa9eb7181c7ad4f4b85fe017c13480b89dcf17dc2fa858d0bb120d62228441106a1f5c7a5433788f6146c0c7857309da030c05e80c10c76111c22284410f6611f46378ccd1c5e0134014824701261d243a58743101a1edc42d88330fae1cec77382030416368c19b86d51e9718942cc85f70be2103c7d8433788f6146c23e8bd5031e15ec19b814f026a006407580b904d21da219bc47b0a3611f45ea818f0aee1c24386833703663d2c7b58f69833a1c8a7a5c47b0a3611f45ea818f0ae615ec22a823f04d213f43b44ee7809a01c420784131c16392626c85108f67389431e8e1a892f0f5c23283ec81831ecc24b84851a261ecc24b84831bee0d84060813d1ed103063d98497090603046fb44338e76031e42d874281830d8406084330f660d8406384969063130c288480587ae011c1f740c788f611146fc8cb31be6092c7d787490e9620343db88330f9e188c7cf84651bce00c43288fa9081e104c25980c718ad10ce24b83610f66146c233847b088a37e4659824b1f5e1d2440688330c461b544028c57018e12b420784331dce379a402c54b1062104c40248318a963b9c402c4e71bcd1ece24b87b3100a120c2428d32900b0d847c288310f66125c2428804906f0ad47244805827a320c09f814519ce34bc0c38f4e8f97201441b87ca90630d8424b84850f6620c2781c51b0a9920c64188f85190520c669a8f6f10623c0c69748318492111c22284430db2188c7a588311066307c41b880d100a1d242a380970986009c0188f6d1a353dbe1248447088a035c7958c1f1a5e3d2c2338f788f670d8424b84830f6604f47b480cb1f363dbc6694f9b827a04fc0a28d751c663e660c18f4e9ed3032c0c781a08f670d8424b84830f663da27c9c6d90c453da60658447088a110c71b82491ed238cc36c8623106220cc41b880d100a1d242a384c31ede334c7a5809718f2009c0188f6d1c213da60658f0388f63e823d9c361019611ec781847b06c2032c0c780b300ba017c3d98bf117ea3dc23d9c3610ca21eca7a2c26b05fd1ece124847b06c23e64065818f0166017402f801100323e4c22284b10966114c7a28f9b1f7a1b643118831106e1ecc7b48367057603ea7b4c0cb031e3da27decbe319a231d47a58fbb8daa1da27ccc0cb031e119c28d8f9909621c442bb4fb780aa00dc03d4fb5856a0e7c19b4fb18b9a0ffa7cac2b5066d3db61eb846508660fb2781c46b1e053d26304867e86c3125c23e8def092e121423e83611a5520b60d9823c86c3125c241847d06c2063c716436186c2125c23e882c90472144411482d88f602f405b82571eb211147178e2b04921b64311882d10b61e547b681a686c30d8424b4797827a1e5c66481431e92322a3cbc13d027e05147da4361890611f422384451c5e3334716818f1e5638ac1b0813d027e3ec21b0c44508fa38bc1248ccd08f6120c716818f1e9a31bc0148e6b0e92203441986210b321ed43cb8f4b088e3cac7158f550e121c3428d85730daa2f645ea8fb705120a2c12b8203041602e46d180110036017c02e81e306c20bfc164854b1f2a3ee625e867e9f6f0eac0af81a29087210c3344fb59e9235a27d9c01b03c11dde40a87769f633d3c6b74faf888e02527d6c3d708723bb27d5cf950cfd3e66233851b1f32152a7d4c44107c614e44de84a715113e9e2a18f8b90021f9224bcded092e38923e4c43b0a21125e3e484971f153e9621d84b29f43119c7814ee78062111c22085510a9604f42618ee7012d125e7d084969f47139c1eb804507e53e86233847b1f3f194476d47d990a21f627cec84f10211fe642887f89f37141c2b94f998a36063c06585730a0e3e0a7cbc1b303c53e561ee860708c53e3e3048f8e9f27015406380b29f230f740dc80249f1f181c33f4f8d80aa02ec05a44978f92125c7128f8b8db2387a7b5c51b0aa1125e24b87c908ea1b540b48f8a892f3dac3e484970daa057c7c5c4dd0aa93de636a851b1ca1125e24b87f08ed33c9c39144979c3638942408d250ed211ec0c78f4d198e125c745c13d03411da671284811a4a1f2422986d50186331c24b813d09ba153a24bc47b031e31a466f8447088a02543a4880d10661e5c3da86210b32125c144828b04ae080c05c801100363de41b0c45503c60aec1b0831d047d125e66f8447012a1d0c42d873b0e8221643b4874b0f6e1fb423d818f0f92155c36a83af06820eb474580b9009200a42368e03092e105c10380709d17111c04a874110b21da43a587b70fda1d2440687970aae095c1438207092f12042368453088e110c5de8bc11c063a2c20b8d67094a053c24b4f8987ae00ec21b83ee9ca313742a54cbf803608fa3f8cf571c351d7e3af87f08f9337b43e48e51197d3e1e0af854c9f07119c2564e518482092466f8e191b32034c7284cbf997e3e0c7c2c46b01a63a5a7c1c7c91c353e0629381369eb706e411f4f29863a08ea6fdc66d0cea1bfa65fc7c9197e37ec7ad847b198e3dac71284671e2e12b401884331c05)) (q (ReplayFast.packedGroup 6 0x89482bc04303c2007c07b505588e616dc2d5857b0aa2414e2a690518dd23b5a827c2431cd241362198f46a0971d3c3a880c720931f1c39e900fa01e3d1a823c5a702321d9c40e504582ea029a821c2310c920a82806c1b304564032820c4ed0a1540fe72d8e5ca00718148014fff80763ffa10dc21b00f540f6376867ea07711cc379862ea073011c2e383f2a06f1c8c81ac72120671b1c3875031816a065c05c502f874240b6367870e9dbb16dc76e46698b4e1f7c334502b889e116c31942e9904a0ba2814c6450c65409e059805d05fd409627083f2a0473e5436586490c6940867e583e2a03f037c096501d892615da80dc2631d55137e26784df0cfd406628b812ca02f1f3c80acc7f0121404e1f187d10f89404627f8114a01f00c420980c1038a0f92806c0390b760782805c6490b7618ca804c2571d55401e1ce8f949fdb00ec2708feca00b1f4439c500388de19242dc8632a00308ac03d4fff8842016c03e410f89863de2085c10b021e00923b7ce59014d1d4e3b78753014d3ff620983fc9ff71a742e54ff9819e3a5a7fbc2bb01e93fd61f783ed1fe7133c34e8ff18b5a19fa7f7c4e107d93fb621b83ec9fd713ec2024fe99f960f927f3c41307c53f9601f80989fc703447444fe1879e194c7efc225054d026e238809a9fbb056c04c4fdb828202527e6c4ed0a1d3ec621f85109f471f744104fa182923a623d4c7a90f7506c60d880249f33095c753412b8a2e04aa7abc14910c1172600a82388b6b16d42e4867e9e7f05dc3a14f1180863f32006c1411cae145c096800d0eb53c3e01c822300f53bce1de8fb09dd300a40484ec588da3e8a74ac26305493a1e02580a69cbf092c7a34e4d8096399271cc45b0471219e24880610171218607380f690bf39ac0008e6490b705d44068009014d08b621484088437086c11682fe90b3124403080b290a3012c3a08e591cc9212602d83d91e7d211e0148e5e908b00dc788484380aa01f241fc0871dd11cae018872a906b11f4743482988fa20d240dc6891d8920661e98fa0902b00dc787480d81163bca404c6ab1c711f0e2478e948ba31aac2e845cf8d56173a1f1c3d307c50f9e1e983e687cb0f4c1f244f38d5a13ca35cc6ad1c991a9e35386b88d6f1a9c35b44f58d5a13d2382c6a90e091c1e354870688030f54200412f811604ba093c08b024d04b6045812c8257022c09543f987aa0fe21ffc3d507fd0ff61ea83fc8253022c09440ab811202aa15fc2ab057d029604480a4814f022405343fb87aa0fea048c087012102560438094812f021c04b47b782923e62223c44708fa3d5a39bc7c30e6d1eb63e187ac8f231f0c3c8478b8f861e2a3bcc7c30ef11d9e3e187668eb321443ac472790a21c9a396c7b70e591d563db87548d2b216c34a444d90b61132007c85b001d1dee42d877a8fe720543f947df907e206a3edc83f0fb51f7643088428bff21842ff473390c21cca3eac86110bd1ed643088188f5321843d4478d90c21e32071c86701c5014e43380528ee7219c3b947a3901a1ed2394c8490e511e8642487d48eb721643ad472590b21c923cfc85910111a5642386948cd3211433445ff905217fa226c7df08991d6e3ee844c85d31e8c17447598f420ba23abc79f05d1038e3ab80e28e6f1d6c07147338eb2038a029c73300a51c9e39b8052801f1c9c007472d8e5a003a394c729001d1c96392800e9cbb12140448e5c9fb30e44782457987ae15e2206c3d9081910161ec84048e1f1abc38744c187b613021f6c3d707d939063588e408bb31ac42ec4e3b8d2638ea205c3d90815101e1ec84068b2f0f742cb43eb87ae0faa1f9c3d707e50fc61eb83f087df0f5c1f745058d661412723c3d71c8d3f5e0648263030602dc22d8ea69fab130c2a64fd381923f4603084911cc53f3e215807c9f9b0bfc16380f49f971f1c39d4fc9844a07822bdc51f0af53cfe01c8f3e9d3b11b474e4ed9891e3b627e3c44f08b215327e2c0c903063a940d2801901d60ef41e580b104ca0bfa7e1c5ad0b7a19fa7e0c263036608dc753845b0c123ed405b4fbf8926146c78a4eed87ae10d47764fbd8b323ea60d98fa89f630f2c7ac4faf81aa10fc0424fa980860782054c04f01120f5439d874f0fa601bc03880a701520fec082838f03d2397a7d0c03104a2168c3954f9b8d9608f27b7c0890e9e029c0b781a09eb3015c7ac4e8f81a23a3a743c0871d0d3d6602c82fe9eab3d5407b4e5f9e7601bc1878e5e8f1f1b542cc862684bb0ba43d088510f1e09727aac01900f5300e60182109d273a4c3104e21882200c471084a09d0f00a4743473f8f6e1cfa743ce21106939860a78ea49c431f940638090906b105425040858462020e0418011010920ce1eb846d09b2011c1f647f18db21512060c04d1e75024e04980c11bdd1ece01c822b03c10cde17486691cc21e7a060c0c108fa18f46f540938182024c19b84468e9708a417f457b8a3a19fa223c7f1090638b219bc47d08fe18f4710409388f60cdc0c780b300ba017c05b80c11ede024c060863b17aa2f6479387210e1a1c2417f87691d0e1bfc33686971c8217c2049c47b031e02cc02e805f00923d3431d84470a363d647aa85730af61ecc38684ed18de2f547178ccd00520bfc12480931d0e1d2c3b487b70daa20d23d2c43f00f91e5e11982fe8e87) (ReplayFast.packedGroup 6 0x121c42d51df818e1f9425051dd860a040c8b251db9f6a45a40d34e7187ca39c40ea51d98b5615ea8ebc6b30a194756025804f18014276018909c821b043401251d389ba153a6bcc25304a235e26dad1d31b6a09346c251d3848e090c6c64cb1992632c48e8c2411935029602580a49d830e0c13b81e91d81473e26d857aa39b120425051cb9dfe1282649c24b048a092464950e98d1243a241dc84f107521763d3885ca39310fc28751c780623bc41f151c588fa12828e1c02b2383012c03851bf88c2114c05091bd802a08f28ddc13f012946e602180f4a36f039407a472b87a61caa033c45d05ee019c792511185120d8478e9110a36b396472e480d9caa20328d9cf59010146c62828403880614428d7c63d094522de45b860f0eb546b6025876f8ede1d028d5c16f0ae546a603087c2a34f05741e481a2a34b00d4067807c8a8739fc2a151a38a2a11fc22651a18e8a3a441f184c30a9d467e2408e868aab013c1fe454f8a9e114c2aa519d891a12b28cdc04f07f5466629381870ae5465e302823ca32b1f2c2a35193879206a28c8c60d07c9463e76984a2a31b00a40258e4d014e3cec037838f020609c40f48846a3170b1407a421b81aa086a8c4c45508a60cac09c9187803e08f28c2c04d07f5460e77f83e2a30305048bfc03101213b061848ec0a2fb039c1958138a2f71a1435a46318c62115431c51798ece205a8bbc0251e4a07dc17f4ec184263b041db50b7808a107485b517587221c0a8b9c411093d45c61eb846d08c545be23a81630a9945b61e984170e5545ae23384b09df31b0c77c5169872a3e528b3c061092202d28b2c68702323b3676686b6a2c71a6c3658f9505da0e747558eb4a2c30e1c1d9515f870a0eca7dac1311f693b8623f849d1dc2159a8aec38522b70c3435b8ecf0765456622287e70941455e31e8828a2ab1204250911b1cc9441e3238469095539ee04481750a32441c0534c038e8a031c7488e7b18060f927e4c047036617047e45153805e45461288e6aa28f127c1028105228d3f067eb8fc0a22b4454414514f874e1c3a8a6c0490165452e7d185cea293013c05351478afa451631f883b0ff3208c3fc91438b9e198c2794c03809a1cec3e9806f00e20ff41878c02a1c7438c74c478384221e0c2d351418192063c0d34fc5829e3f1289cc6492271444e28d9112a27f1184319513d829e44ee290854ca2730f3c37987228f071ed43c1513788c2153289ac03d02d20282899c4cd09b641f2898c757093d44be3b787389d37052474d50598b764162896c5c11d8944ae2dc8ec4a2531ca43a251278926063c0595125831e0692891c6f30aa211843175121879e06a288fc3cf054d44763b787e2a2371d543f651198eb61f8a3abc73f0fd91cce00787330ead445e379854aa22b1e843f35113892615ca888c7eb0941394e7298e6aa21f3b4c735510d8a2e113280ec18f20391e4e72c8792a2173964878510980320202883c7550fc13bbe77783e49e13010478441cf87ca1f343e7877f0e7e073c882c00b00e143e6209802d21f1440e3658f94a20339c40e750fb817e43ea87fc203054143f639f8070a1f7098c04e80b508aa006c11c50f99cd2168c7f450db8a4a436a87bc03d08e2435a87ac52508c543ce01985a307cd43c60278485014d43be27f84069ecf00b47b383e2a1db10fc04150d7886a3fba7c6c4e121ad3d467a883a31f19210e2158842a1d7016c1ec842b0f8543a618386b68d9315442a686990d9219fa873c06121cb0f6421487c2a1c70e7c09c50e189f6142286fc7d50db543762cc81d2a1b7182423150d989b2435e20e83eca1ab17040f150d3808211c426c843507d910862108e48a1a3039c0aa90a69cc701547314797843e1e5a821c0c520853df6374907d1ef9410e1319042a19f06cc198823ea19b146c73b50cb87c22542864c4d520f93d161348f449cc7031473150c782aa43160738138a1871cec0638ee88a03140426041d983b20092860c4e10b8215e285fc2030bed42f640483fd07fe120c27950bb80ba017c17f4c0383d6300c40450b988de3fb285bc46f1fdd42d600d81e2a167130c41f50b18b720faa857c231215b00dc040486182aa2182855c06505fd42a60738037214f137407b50a589ee1302851c0a71cb60242850c4d5098113a623986f909d2154a84fc04b00dd42768408090a13708e411e81f121330e74136509788ee3dfa04fc47701a2027a84ac2431cd5424e0dc8596a1231bcc2a8507fa0fe3972042c0d50109400601c9000a11f121c0ba80aa83af039c07a81d70049423607a908b8d4203da844c6cb1f69421e0c784931e99421626e80f8a10739ac840cee507c941fe3a780c71cd541f630186010cfd41ee07a80f70d423ad283cc6f30c693dd626183e11eea03e283bc52b1d3141d61eb846f08c541ce2958335027141c62438e4ca0df080c03845c788de171a836c67f20d7174c2f75045890e4112402c01f03c1171e2e38804a09b090c105904d018141a62dd82250bed03fe15d80f981fe004c07c50678a3e14847ca50658486082c315cf4708663cea2e1c605047116c60c180b887d311bc2d885c307d215ec2a9862b08c5418e294867ea0c3013401487410e8a1f4439e8e9107fa03041f283e320bf161c0f585cf0d22417641087b50b4d416e0c18fa0a0b3))) (q (q (ReplayFast.packedGroup 6 0x16645a781b30f651ec631e8f99018e1f948e6840f0f6201147f74f99a5fa2b643d8824b1e8e48c456080311fda2e8a3d8d2fd15b218f422a92ff239a103c2408453089e092c13782af05561ec43a78f990e921dfc9808b4f005e074c79092ef2516168c5608203177a2e8c02d803b01014c060518ea70366095c11e8e651cba0e740248bbd24fe10227ccc48125fa3e6456c47b18496031c3d89231012a00c45d18e4917c24bc40a08b8d22fa2c8a97fd2fd15b2092c24087e50fc6031c72c8f99a4ea217c7cc8b4ea5fb4be45ba803d02b63c2405080991e262e8c2358bef17a618f43f680cf15811fb624083d301120ac4157804b082e00b4250872d0fd94bee302864b0c694be601e815b25ef034404c4f4f82aa3d3a97ad28b17794bce02390d89e430abc1558f20a5e30ab415581450db20d92945c04f07aa022415882af25154bbe15782ab005e072a976c2b1055e44a491852eb81120ac41578e590e4a110405352e9809a47aa973c47d082a48ca972c48924d14b8e28d854a9cdb053473652e1830e4b82193c32704c208da970c527029a04d296fc4651fd94b7601b807ca5b70154061807ca5b318343ad52d7804608e296ac4111cf1193e234864ea5a71f143e78e590e7e46327b7c04b1edd211e1c781e90206211a968c21d054d4b3e23f857d093d40ee302903aa59b13ec7df4f7b87b63dea89ac47522694b2e0738f66a44f018491350ff84ae43fa964c3d50a2a120c3ad52c78a4e3a6a962c5150a8d42c6237841d216140e62379038a1b311b486c52c38f8a1f3c7488e590e7e1f9c732807104f212820acc47502b1440688083e4a337104c8cd52c1885e392295fc487014d4af62619238a1fb43f43e752bb81ae3e0a95cc48b09594ade073813283630f6403281b0a56b13f42b952b38d821b72349c69305814aa634592a8823b157c08e52b183da3b7a957c685255b0c4435b52ab86b6072415f52a98c3a1b041a586daa54f0c443535283871a4a0a952c11103293af6081830b1d7a457a951c10502314a8641e863ea53f01ac109529d8d061ada94dc689057d4a6618a92978d363ad294ac6bd0e0d46b68d68ee8a5271ee477a8702a5231b74947c7d510994a3688d908ea2a300c48a88ee521e5456e341915aa51744a473552538a2e494c7758094a5131bdc2a852878d861c1a861c0290096430c03852858b324272941c6c30ac21c1a7a9c09706ca3d4c3a344438886029a940c6fd0c6922264448024a4ff07f4136527d8e1a06442bb50a7806e4424853527b9c721f8a6f2cde5048e32ea93cc247028a025293bc07d0bda01ea93ac02f2129080610c85d7040149ce26e8510a4e3082c121828a8253082c14340e181c2040c094517d82a645f27aec2cb00863d72937c061004949b6161822903bd4676065919ca3c7121c8f147938f260a1a80fc31d203d4986026841524c115a6248806110b2101c0b784ed0ad149ae17e8234a4c349844144feb891e3faa03fc05b00fd485619882369f173e2c2a251199c9a07a402580a7005201bc081838f2429127688c849ca3530f648d44fb380223eca934c05b0811499e00f8138a4cb05bc0d352638902012c25092618eae01c292fc41510521d5c060525d9e1a02c292dc15d03513cf61e28f3ca4b303ac0c08134a4af058404c52558596077a929c1410251494673f8094a49f088c06a82a6a49b181491a524b8b8a16cc33f52498c6e0dbc7cb52478afa11fc251513f88a644fa922c03b07e1490e0f5923ea4830e4c382523f8b0e17428d5c59920aa04f484e50fb865608ea71cc485235512be3238469095d172623486fd02ca18dc2a885c50b6615ea05fc0bf04c6172404e8011002a38e405a45c984c6113c22a85c921f548f623b90238c0a027400a8239047a0984811523b805a105c1f1523980620f8a91bc5870bfa3e8c76f51ab8fa23964027919b014e13b48d5523583660cac11e462988e611843148552a46701341fe461f8daa187a918c24b1cd548be2bd854a9fab04f47ea4f1784963c5a916c4671f3d1f2e1f187cb0a8148ae05981a700ba017c79352298b7618c280ac46508360fb2403c545202a201a913c3d9083a1f0a912c6f50c61150e2a18094a44711cc88b5221860a046208ec1090d71045e08e82db022d487e0149130a157018c855513b88e20fb20acc1592275487642d8740a43712242458504a43313b42865217882e012c24087410e8a396439e8e65014e01c48f58103071e07a490ac30f1d7d484e09f885a87e701041f9513180961204898806ea4230134209806ea41f007c00a80fa9edb010c7b681e4a41b3b2435b520b83660792904c4b70995481e0e18d92a40b0a4c11c520380c2124420352018f6a21328ffc41d07d547f620b849ea3f7004485a51f9885217da8fbc485233547d6240849ea3c705d4743512f849a025a533c46d07d526b60b580f882db11d40b680a0935726b424d89aa94c716d402383f294c3012c897807093f30acc5308a6714c60d344fc4a6794c20d1c1a28a0094c30ad41598a6714c20d744fd51e1856a0acc8f14cb1a3c232c28f9cdb5195147c63778722a3df00b47f491ea8f231e4441351ed82be139c02280fca3d7105c016806ea3d300c473551e7890239928f2c1650dee153a8f1c16507921bdc1bc51e1849636d242dce571cb2) (ReplayFast.packedGroup 6 0x2f8407387490f4605241f48bef01ae12ba1f4c2ad14ca27ec9788420873f055421392e509122a74154839e824f4bf456c800d174600c41e9808f17a6022415882af07d21ca43a88127164611040b780a7090e061c5f34441824e2c8c07392fd15b204f475292b717c20514210c32b1719049e97e8ad9001a2e8c01883d301120ac4157808f17a60fa4394876d0ea21c943e28741027a460409f8be1171a119c210817517ce122c28d8f6b1faa1bf42078bef095a4bb4093442185620ab4221812e87d34bf456c804f00962ef45608489084e00dc1f4841ba5762f821cfc407006e0f6407385211d4a04e40128111073e07e440a82fe87d32a74154813d028205145918b8d01ce39b406b918b1eb201f2006c00d1582023c96f8bd2801b011497e8ad907d22f84014804b011e2f4c232808905620abc0068441090a121c3928bbd17ce1d0480a841b0122135c27583ef0282132459185251d35003602283e917c24bf456c80290096023c5e9846501120ac415682af08421d0439292eb08920f540b78bbd202a106c26b84eb07de13240068b23029241da264ca9d05523fc2210c04525fa2b641f48be10052023c5e98465012205040a28b23171a039c9708be70a2a10841ea8f8d1779108697e8ad90052012c04482b1055e003c39687e10e9e17e4726825721f50fa604792c117a5049e06d8b74811f19845f084c90c722dd497e8ad90902023c3a087c50fc6049c5918a9d0552057c2108ba307ae11b476284e71c923a7c7e3851d0a3e0fa45318bef04a22d3a210c03122fe04fc5c68421247212841f284c30c32153c37e8bee8843105c7f7412782aa148426e91e50a9a2e34239825317dd023e3308be1090239643328ba31c92023c59181550a423a640b79149083a2ef2047c66117c219945d184e708da4bf456c808f1582012c01492eb02ea057c7818be6811f19945d1866117c2132497e8ad901120ac41578421024e2ef404783d5009e1c92332c66117c218e45ba92fd15b2022415882af07a600c4392804b158219945348b23027e2e3406a8f3c94d304f4854421b81ce04e474c839f006e496410d4a6584a221245a74665a5fa2b64018808905620abc1e9872500962b0401b866117c2049c8688b22824f395c3308be10c722dd415882ad024e05bc06a815f0341198631c8b7525fa2b6404482b1055e19945d183d30062402c26492fd15b219845a7825117de18141268b8d0cca2e8c54e82a90e8245fc8c090dd027a2c8c8c480e7135345f419586350c6641cc294823d0d2e39d2330d2fd15b219945d1803107a618e45ba808905620abc4d487250e8245fc09e866093530124027804b177a2b04111886d885642b2405c04324a9199631c8b750cca3f245a74665899218e45ba92fd15b209448018bee8cc305040a28b23171a039c27ac2cb2371132631c8b7525fa2b6415584c9018e39ac7a38095006200bc5608ba3169e3eb45f08145171a035416589a8899318e45ba84f5081e13245d1841708222b045de805b215d132627a840f25fa2b642648bbd251600bc8608b4e899313d420787e50c722dd4240866109460f7c33382d50cb6194c5328a7717ce1a9c2be884d17c23b5426c84c914e5198627a840f101618e4240849b14ca2f9c33284ed0cc214547248be08cc32dd416a866105ba159c381886d0e620f3c1db8a6894cb13ec332c4e10a1113d63e984810cce0b8416a866105be0b7433282ad1fda2e8c21a8a6514de1a9c425881f1dea1fd42e787030aaa29c45de84f5074240b427d8a6a9fdb1f947f68bef09024bf456c84a10c7618e45ba803110321cac9458b4f0b322ef411291f89fdb181486e863916ea4bf456c91ab0e8240e47f650dd8c7219245ba50398c722dd497e8ad901120ac4157846f17460f4c018900b8e4a012c7f7cfaf15813fb63a4877f0c6616643d8900b169d1ec615782ab005e074a31cc7b117de09bc97e8ad9090218e47f687490e82031c3bf8e590fca128c24f863b081e40e41218fef169d40e613792fd15b20abc1558fef169e4bbc10185f7005e43727f7c6050b764c0422786329fdb1ec45f792fd15b2028c8d59275169e09bc1238b8d249a1814755882d16460e7413681f11fda2f8423985bb24913fb68c08ba30f67138481c46398f622fbc97e8ad90f6618e45f38fed17c23fbc5a791172356091c5c692f587920b2c37a815d06f946ae97e8ad91cd63d1c0188ac121722e8a88bc7b117de4bf456c82ad05561d2406387a30fca473431d85bb0c621b5437a8b8d048e05141b24fefa5fa2b640178243212a4a2c3a48bbd0efe43ac7908ac09fdb146c7f64fd5a4723f548bf4fed88e61bcc88b85510986136409e8ba30f870f4c41f46398f661ec45f792fd15b22a74154857d17c211cc37987c30fca473431d86390b7246ac5d147c38ed61f1c3e184c309b248e45d147c38de611cc15882ad222e153c2898521027a04b459147b38f622fbc24d87b30f862f9c2be8be10de63e660af854e8f87103c3d88bef25fa2b647cc8ba307ae171c23783ed169e004401382430f864bd23d9c49b0f622fbc3d98be71f3213845d14f998fda104456090eb17791ece54e82a90afa2f8423984cd09b61bcc83e86450c691ec697e8ad90c7a3e643a280c71d221f948e6840f0f622e8c01887ed1582144426183e721e6)) (q (ReplayFast.packedGroup 6 0x268c58480dd0a2a15f41cf84c30a850b5610d800d00a62bb454882a9055e0aac01882d5160a11cc37e816505ba2bfc2a8854f08c2130c2e4863715ce16641218e7307cd0b76029800d05aa2c1437e847302ca3dac584803108fe0b745508417171a166480542dd80a6003416a8b050dfa11cc0b28f6b16120b74570851908fe0ac4157803107a6021c16f8e6b0e824684392875b081e00dc02485f9010229ac2f4863685bf014c006821b15da090c5d642dd82ca14842a842d5801a014c16e8aff04362bb415882af00620f4c043812715c2052416a80e71cd61d243a0877f0e4a012416f8aa1087a0fa216fcf2109ea2b9a16ec21b001a014c57682a90062049c57092c705aa2c24735847f0afa031c3f292cf23fa104455081d715f10b56121924d15cd05ee0d9900680a7014c065848d02f6192c8b5417b85aa014c0658469091a086c16e8f530b320b7c0bd82e1024e051458c42e1970a04fc58f42df8b32198415882a9055e00c41e98087030602cc00c80490e52023c3a2813d1cd604d409982470a521b4454c924b165d0b761e9808716aa2d8c80a81450306453404742d580a6032c234848d04360ac415682af00620f4c0438b410dfa05947c1854f0aa2103c26184bf08c2144c290851f07c6471c31b87c51cae1c9402480b302de04bc58a824314e505ee84e840f2339047e290917c8237039c0a98043059603f2029c21b1ea616645958a971ea6166410d800d0cce0b8416a82b105be0b7432d82af00620f4c04386390cc22cec20b8411108a091c73587410e8a1c94748872700a60f9c3ba875d0fde046c08f8b130a5e132a08fc11f030605ec4e44a979ea6166410d8a9716552a8e2959062952f3d4c2cc8031152e2d0423986fd02ca3dac5af8b8d081e105c7a985990cc216ec5518be780aa030c96e4b5f88fe2f9a5a0cf530b322a5c330903916272c4c0938b40952f3d4c10d82a9152e2d7c0b29054971b1bf423983e51d221f9c250863b14d611842a84b5f843640e480a4b3b80620f943e78c7f1cd6091c5c64b2b96be19842dd8b3a962716ec58946398b322d5431c85bb1655410e23986050de618da803c23d200e08e281cc14d030612b630284aca04f007c0995015962a049c5b1500b8c0a18da7a9c6451ea53f463f292469ea7086c89f86310daa489481d8fd1024e402c7a9905b16313d4e15682ab00623d4a805d05b16293d4e12381451ea53f4615682ab00622e145b182471cd61d243d18365027e416c58f4e6380860b2c905421b84362a4a5e9d0c90aa526a68c489a8978b463c0484bbd8926063c05b4ac1802e008c0ef4a9b8d3e3ad2534cf0d204d12d6359811105fd086e324860504c608e400d821b05620abc01883d3010e03247e884b505422b045e98bbd0406105c02680c113f71c9439c421b8c920034821821b13f62b9a10dc00d20862a445348af105620aa4157803107a6021c1268639207239ac2cc813d027e1d0489f8ae10e4a012410d4a698c9229a2531c0310822298c8e24a698992192454d8a69001a410c578800d028a40e45d6d00d15cd2a6e5348e63001a0aa40438b85160a2a6c80a805508f6116422d848d09222f145d6900b0c6618ec710813d027e086c58f500b8b3218e45a0c5bb168129a63248a689dff0f9477f92ce94d308c453449a981ce054c30289a89cc700341e98087089e11448059015024e398c5788ae1028a039c01b808f009200943248145001a40e40d98ae6a07300c404887490f460ab4155824d0c720d94816c5990daa18c280ace631609402e0068453089e398c582812722fa2b827fac033220139ee2438e7a9fe310d47fa485f8902217a7f7c14124a53fb620b91ee9f830c4c8b24f8d8d064572795c0871e553c860158f209e7b12148cd4f038d164aaa77cc6850d6d3bae12991ba9af3092c6bc406785ea019a752c0c91f81038e15880e28e6f0ac439b481b8556206a74fc3072535155624285549d370e349434e938916441a72ac04521ad39261b7916297c30e3477c4ba38a4642925a7c0451f192c8e74983e486e70dcc94c4b0f8c0a20b254ec04122750fce23883f28c0f181c8494a93801a2c3a53bc45b0c6929ce1548b131526492a538ce55025d1986018866094df298c2504a6b88e64a02534c0d5078a0a9a532c4732245298e77f83e493f708c432485bb10db10fc2fb46398062093431c8e6a81b3192406c843d096505560aa90a8908b16ec59747b180b621b2327c0db0c9d1db6245864e8e5b123c1ec90cc8ccb11cc3798521029e1542330d095048618e63a4877f0f61132623986fd0c0a18d2257c22b010512b619591870265075e02d842b215a0f6401b80e7029242340eb80f5102a3ad473684ad09fe060408a44ad80b620544228e4b0d66102a224c0e71cda0f140a4917d0656118495b823d06ea08ec0c0801b002a0b148bb444381b60682220c4c3073d109e01b87a4884305240c292b708370e540d143e981ae4b72093c14123023bac093439f806e3d5a093c2b1055a4062047c2b1055e00c4894917e801b4bf456c808905620ab4157808f17a600345d183d30062049c8bf87411cae1c94027804b177a2b042448427073e2c8c096851708350e7e0478bd3001a2e8c1e992fd15b200c404482b1055e049c8bf87410e4a013c5de848900962b042138049073e) (ReplayFast.packedGroup 6 0x439c63c42dd8d72429416e91bf00c212446d7822d21ce10a41218407238e13fc27c84c323610ff61218d9885bb1ae41fe80610922103416e863b17e208b487384290bae101c27f8aa19e4e1c8c39086c70e1e453c1d2886685bb00c45828deb012246ac09e8247081a124403080310fca1f1c91c83e50986166416e8b89045a10a42eb840709fe415c1148f0d15410b7601883e50b3248e426182dc9bd72c1412380310e8a031c74887e507ca466c2cc855700c2398c8728df4960b00c48dd43fd83761ae48528031160a0ff431d8e2518f63e0c02690611cd60244123827f1bf23cec1e4873b0e461f1c37b92390a7638d21fecb05006212843f280c70f8e39ac91c83e5048e130c2cc919d07fa0b746f543fd87fa12828e7c10502321d7c90451cb830645328dfcdaf1c4a413c63d51bb9cd6031c3f291aba1ce466a8cece6318a9466e250918b88fe38da8b2c03f24ad458e0a781a29fbb00e496d46b98d7200f47ee86b8a2bb056c07a51598926063c05c46b98d7233328a6d23506560b460a68461026d03ee27182d101f544ee23e8dcc9d5f3abc2e746b9a2761ae28a4c2c7063544ee01e8fdd817a3f72894c6b30d5e15d2891c2490db2189a863c7e5259d1ae686386b8a22f1e5c04150c7882e103c863849100c2101c27f840d1816030c7a68083031a2b6c3cb50c787be103c5f38bfe8d731ae465550c182be03da35cc6b908fa11fc8634b2f82ba0b2c07c46b9a1822cbc66a8ae70c7a00b425087e50f8e48ec1f284c30b321ae44008cd1193a15f428a80431eae398c6478cb322031b640a18544a1bb2024757ceaf02311ae631e86b9218f331c3fed0e719a51ae625087e50f8e48ec3f3873d0fc61f440169261230a4ba435c820f020a1ff4823c76702312cee0268b3a87fb1f9c1fe873d1cd10ff601687e50f8e0f9491d86910fce1cf43f187d1009a46141fe92e900e204142c3820f208d2cbe8608cd5165e0184863847d198d431e0308cc70c7a1284790c7e50f8e48ec2618e730fc52cee0168f2100e12cbe5978b3b08fa11fc66992cd198d2cee31e84a121ba440401687e50f8e0f942cc8adf15b62cec6478183218d2cee56c8add0fca1f1c91d84c30fc60f4c16f8b3b198e44162148510a203437431e9101094139ce3e88e72a2031f943e3923b098644043f183d3191e2d7c16f51018306053c7e380b8a1bb18f425087e30fa24374669422d892208b235cd18525d2041435c50dd9f7e13b427d9185198d3c868c283fd25d2041479050d789864862864c52124b1431e0a7852124b23984009801f0fde3d1418b81e4a183429460550af83063982856c6f70e4542a610f843f096a143a852c0c3084d425694b80f8a003030c02a9000a127055c6a4508d8daa153a5d6cbad07c941de82e8da2a0bf0b2c405801f237141760168e790b46091410587cf1fea1cfc88247f7898e13143fb41678596059c07c4f6589a23d924d6c4dd13594056030847f21ca377a7c9c47f1bbe11f47c9500ba39639e27c9d0e71b993e0e23e91fd1edb013423e802d0fca1f8c3f387c70fa21cf491d83e52466417c0384f6581d22e8a5c6c59917193d4e0ab8d3a9e431ae43fd88089dcb11547534e73a432461259dc04d1675211626e88449ad7081c5a04bad8b322e125c6c203170b00fc7974b5f8bf23a9a5aac0fd003e07925a0c58720ba173a59dc47d005a1f943f187e70f8e1f4439e923b07ca48cc8c280710d2207ac25b9236965f2b9c64e4b2ba55e2c8e412885295cf18f45734b1f81160b8258cd23508c245f258ac7cd1e16189a075c0eb00492c4e15982b703c52c2615c82b301f52c1623e8e2495ff3b243534227844e085c17f4af9887e17ca578c15302712bb6115843f2159039601280e51e892b9e73c80330b460914748915916452b862b7871c95433d144334a99803e077a4d6c2cb13591036248840c952f09247c94a918826386a53bc0e501d21412539c1b314e51d2e10c874a884f01542134a73865608da422c8450a992726785862482af0cac0ab9189237e3d9405042df81160b7a310c5a3048a1882422c8050dde15ea402c551239e153a0eec521218d07660ee81d88fdf004c40247298a2e05042a2472782ba0df61e2837c8da3114c2308634881b1ac435980610819199e333813f028a35ca333cd57028237ca314c4730c6218a431b4661812e3b941f1465b8192099c0c680b08c7311f4634422f879608bc15345c98dfa18c22a1c03109eb443c25044bf8c0a18ca0c9c56f0a19045602e819309fa039408a448d8d6210321f4c4730c5e11842a5439f889e29da170c47f05bf14643ad42dd85963db216ac64924510ab628b85151ad50aa630282630475086e15c82b50271049e20891c480a7049c029800d055a2c14234821b15da0b54578824715220aa401886051cd61d1474886f30c6e166433083e715ce130c2e285b3245d0ab60938469043600340298aed05aa2bc412382ad055600c40a280970e921e8c1b286d525f5049e10d800d00a62bb416a8af1048e0ac4156803115fe181473587411cae049c582847305ba2b84379813f0c6e18d409685990c7614645318b090e5a2be216ec127160a2bb4123803115fe39ac3a28e91011a053c290815501ba2a8443c923b08c6130c7e3412795da2bfc123808d028a049c5708149258e)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc26684f91f8e130400c8406a4930dbc11e4fb38ba6181a787c2251eb9085610a825f0539088e1118fb301aa3c3a917c15f23a5211e0258f3b0406067c423829ca43314542a04449a2fa117422452098e761d3c8c651f985660ad41ba51ef8896150284ac15f09ba42548e951bf81ce3c428ddc5a3162a39e28d8c031233946ae9638d0ea33b0f948cdc5991e5d460e8b5815f1f8d45267a38433213d420e2618f56a0931664841503581aa088c04150318d5e1c827c0c48109e9394e0c3814d06563e0239ac0311ca51c0639a87b9076d100e7ae8d1285bb3ebc81884030e02194c16e840f209231ba16ec653206a0b74824c0db096540d640c843b18691c0681884030ca60f3c81a90490e02094461e47018902104420780311cd61d243a087451e161e7c74887210e461c0436a8c3d18d2168c87986270c4a130c24d844b0a1213b427d856718f144ee8308722a093100c60f5035a062100c40c8c3ca063194c1e7924f2062100c7f080db18de103c2088ac3158e40d463450318806194c1e790312092094c92790ad18ad443e26190c1a3061282824c2251f7a1caa818c225206139860b781a480ff10b403f44039fba100c7308417209243041288da2a18341242098417081e194c1e7860b1e8e1d1474887210e461b1c288850f09863a8c8798d9702ba13ec8a781a2a0c3164c34b85f6a093103c32983cf044a0a7c39087230bee17d435786c7074a1c3c2c681fd0bb2439481a801100360acc0ef50358ca60f3c39187210d8e08942fb85f50b1a16fc33f84f90a1d39862018fdd0ca60f3c81a9061103241247308da2a09320641e98f470e56471c3a080c70fa21f9486091f5209214c46d450c189861444286842909da47dc6cb5061a06a206467b5049810e120496c91cca06b089420190318ca60f3c30587210e461b1c2b78f5d0dfd15be2df869b1f2d100e7ee8653079e100c129856f082e40c22b7c40304a63f7432983cf0ade40c4730c04b0062398412b829f0406498c03886191fd140c68568dee9cc3012c018848122aa393430c8eee8adf100c1298653079e1c8c37b8d128807100c2078653079e1c8439186c70a22143c2a481a30ade453a2c9c5f70bea16342e54403806239ac39591c70b32100c2c9484782de095c05244038e8a1cf4018804b00de01c426188191fba194c13784028b2b05bc0d144038406012c3a087d10a1a17c427685cd07fe100c02587450e7a1d0472c8e1b0902029c7268a931782211a2c9c81919ee1cac2cc8653044a17dc1128653079e0a7c329872b0b3208948e384c323ca0f3c3f784290e421c8c2f886c7074a1c3c72081930b2a164c73090069fbf0f3c7ef4fd5818e1f1c7ea4fdd8ca63d6e06d8fa48963115c22884b09daf136c76b4f498ca212ca35cc6510bed126611f8f5b1e910b7640c8c3481270b746ea86b90062126491887491e3a092c049840d0922018485282dd18de08b487384290bae101c27f903104ae3f7414390350416368a81ac25705120eac143820317aa45247a24fdd97aa18ec7938721074a3f72818cbd5006248c43a28e910e921dfc125849100c2219c8188183209235bc81a8da2a0934174879820b1ee940d60c4818d02de10347868f11058e037c07c8fef09ba38aa7eecbd51fb940561e4814d03453f7631d8f999e4e40d43b4409385ba386c7cc86b90062126491887450e7a1d0416e824b082643e40268f4d0e5601bc10782070b32166c7ee80931cc6368a7eec7d1246646140828eae9f33429416e8c6e9f27057c2a781a31ee70dcc07c4f6d89ba43027a6c41301812f9e0218f728fe7120c16f461387ba06d4012456989fa472224cce2f05bb0b7420b849918960b742078be689330b7420b86130c7a31ec309863d05ba126424d840f0d7201547b68491081a43ac2038e3709fe3f740618f4d010606340c187f324ea1d043cf85690a3235da7c1c6970b953db6309863d05ba39ce2088e2497771a9c4328702960b12f428246138d720b742088417081e00c43098bbb1ce648c406387e516093a0e41890f2960b2c14923927318e939ce20784110c2637ae20b8c7a97771ae416e840f0822184c20b8c688c2700c402a8fdd0186020c101861309221034203885922ce13fc0c682571d0a1fcc1258e8324611fce5a587968c27080c06180550062184c12592310e923c741438257016206341198bbf2151184e10180c300aa36645db8bbb1d0a087c119825724b912962088c6885bb1ae485282dd1bc2129431d8c4b1032361c30982530c3236dc84e91cb0792353c39181410dee376a309d1c709861444214913b0fe63732252c6b905ba37846f58e73094a405435c82dd1bc237ac73984a5103200c404383d309421f943f180c70f8e3ba491c83e50986184c22685351eda35e48f28d809edb184c12980871b6e439c8e58ddf05c2353a252c253103200c404383d3227612843f287e3094a1f9a739cf930a8537ae85282dd189536ce88791c48fe700c473591c70e82130c73944b98fca1f9c8248f6c894b031c3e387d10e7a024491c83e50b32167c309844d097214d42528d7d1cc636ca252d25f25ce4ba418781eb0422132c3f9878885bb1ae416e863d006248c406387e5094a092c8e384a11e2e14e436a847f238a130c6f590e71f3238ca6f5c0931c3e2e260b2854e960b) (ReplayFast.packedGroup 6 0x10c11292eb05ba00c457a8d110b760b540f0856f036a06f409e815f0122343406387e5259e343c7b2822f8dc619fa0dec22505ba34440de8d0d06fa130c82c41bd808616ec3f78f6c81571f143e78e590e7e02aa0a3c0a51bde00c40de81470e4e2aa4555822f07ca4274748813d0fce20e46288141259e308c9638c529073192423984bf0b5616dc281422f9862192401883d30b3207240e2902b227e18c425f847318a208bc09e8149012220fc61187410986216c6298e39189e1e3627d850c845f2aac554864910723a6492c878d030a08bc10e9297134d20e61e98c231c920504859478d95562aa424092c71d324964629816f030a066c967821d0fc60a7c72c92e08e4f192424080310e4e0f943e287cf1cb21cfc72691c104ae080c162472780a612040188727027a024486180c7038a2ccc90447278c921664318913f00a6120401886370e4e0714530816f1d324082393c04b090200c45998d8b2412031c3e3809123020f8c69c853b26023a6231bc5990b93192481d414789020b740188d8d18aa051c1f287c50f9e3a4472c873f0fce39348e091cd04ae080c31d82c5879e0a7a0a3c48100620f4c04381c1038a430c8e089fb028e1cf46aa87e7258e4b3c6fa41bd85ba00c46098ceb1a2219240de822f058a04f484e80910b3207240e287450c621cf494b80c1136a10a468542c585ba34443248af315ea17242d585b71536140c16245c985ba344431884bf252e11cc162cd0d06fa130c07c41bd99d60b746888649006206f409e819702be42740488d0d0b3207143a280c7227e1cf43f280c1259e342c76c8d0e837b0b74688864915e62bd401881bd0b3216ac2db83e5213a3a443f385031a1a050416245038c0a11cc2bd90530c6906f616e8d110c9218c425f84731a1a0df42618f7303790df601883d307c620fc74881410fce0b1666d92cf235506f63248631098603e47249297258e0bb481b40a59e1e029208fc6fd08e618da052d2f1023e0b1405281bc8157470487f8e4c814b047c32483c50546095c018815d07ca1f3c39f87c51cb2211c0558ab90b920292055c4811cc202aa0dec03107ca3a443f387cf0e7e1f1472c82dd02ba0f144238c6d0a0606f484e42c5a5f619241e282558dea1c8a08fc03107ca4274162811f17a602920e8cc35167e34f490492c7090e367a052c03107ca427408f864903a2029471581411add02961e2815d0f9e1cfc3e28e59089212b455c816f01490746302864902ba0f1401883e50f8a39643e6877f04aa0df414f82390406007c0d580151fee07421bec48106f9095674887e7239a0b7413782550f1a20e431f411f9d221f9c3e7873f0f8e1f1416e837b023e06f45e88e29089205046b641bd9d221f9c8e6863b090205741e287cf0e7e1f1472c82dd00620df414f92bb0406470463981411855047e72c82dd00620f4c043850318da012c8e08771023e029c0de8d6d02421c92281d1cd0c760f14856437d84ae1654055437b9b4212045a442c5a13a00c41f28e910fce4bec5358bd306f60b14147820302ba00c41f287cd0efe181411c81ab03a20aec37a837c86f72c0c693844902823382162c649078a0a7c5e9815d23f2181412f826125da16ac2db86f5073e18d4393837b0da24624162832d1a5e05049678ae519c619fc17f818b0a0615ca5e9c649099129ae6778aeb0b924bbc67892c7259e33ca2e4c64902ba0f148fc85c914d61bf423985b708c22f4a978d2f1260705741e281a8a60347d40b7911c969b19245a65021806240825a6c59924492d265a68b49241230ea0a3c3d30096051c038873b0f8e003c25d83e2a057192481552fb85ba34d2978d2fb07a620fc261815d0b324bc4981930105ba36bc0e290c318f54c0e2cc92f107a620fc261815d05ba34d4980c6491c9218c2052c04b014a01c412b8203053d4bfe72c8e4ca5f74c042cc92f126064bb416e803107a6021c6d787710382071497d92ff18554c0e697814119cd4c062cc85c905ba00c41e9808725e234d46d781c1038a1dc463d92ff93f635da3b8c4811c5d051e02580710e76003c53089fb020e051c0718770a043012c72480710986408297ecc37168a482297dc087028227ec63952f188924aec358828f052a17c2976c6492449392630280f91c9208f400f92eca5df335c0a08cf093f7012c5308071024227ea976c01501ed172632485c88ff71bf4314411d8aaa47dc8788e5d03da3b7c3fd811ca337466c395519d8f8e467282bc3e507c6109e2cc84c320ad03160628426a5d70acc15b81dea5cb1ac42fa52e184ae02aa0b5c3e507c616642618043059605ac5aa4fbd844a3ef484e5267865643ec11b846124cd4b7e10e85f6a5b310ec7a452cd89861f22212c42509554b0679d82030d7310ec35c52bba2fa118487d52ab8ca617c28a0c26310cd3ea632985f6977b08947d443c7878e0a7a16ec2dd2282194c1e787210e461b1c0648bbd206e40bc8a7929b8cb602dc00d845b047d4a663e89184a5170ad415b823ea50f051409f8d68a37f05248df514184c60b72133c0c9177a099c0c79129224e017c2498a6907964502799c5f91e654a06064925d84c62ef292ac0c91d4a0f1414ec2630539494e0c38ed88e6b1cd43134b29964a2ca417f524f890e1d6a926c01b002a01f237dc5af1f651bae37586fb0af6)) (q (ReplayFast.packedGroup 6 0x18a241cc4dd24451fbe4d589b08ee3463c73546a58596010c352476d82ba1bf48e947638ec604fc0a28d708ec735540a08df08ebf098490a46a587ca0f8c2cc84c316a918a62cc84c30c5112e623e9172884b03b409c438988e618c43688a6b0aa10dee23e91fd05cf1f9406384b88447050442d40e19f36401a03fc489084901ee070807f00f60dea070c07b0062412403f838901c201ec11191c705ce130c0188e6b0e821f448828c6121ae47da047c30f0096393405381e9011d0b9e8e38f470e82130c3e8850d0a2213b421491f71c35088e111807f01c2014c03d82dd04de038c17386a50c9200c473587451d220f942cc86308d4b1a940188e6b0e8a3a441f28599238e120477e8649097e130c22a8649079e40c437186ed0a2210a45578c630afa20e463246a5806239ac3a28e91169a0f92173c0311cd61d1439e8f8122924704052830f05ce0464950876281c301fc03d837b01c118de97280591dcd0dee0188e6b0e8a3a441f285990462192443641d18a363e1a070c07f00f6074407042c588763a4a0e8c64908d20b12070c07b238e00c473587451d220f9439e87410fa2395c03f81d10b2a0dec60b8d1d1a4e013406084c500de0c3c0708d2909064614919810521b90386187804d258e338428b814101c204643ae881f0fea42f21bdc595238e00c473587451d220f94348873d0e821f440e88637183e00c473580c70fca4b3c3a28e9107ca1cf43a087d1238e1924352837b08f634821bdd2c71eca471c0188e6b0e821d1439e8e9107ca031c3f292cf0fa211ec3248afb15fa0f3c39186ed0dc641f41bd46a5806239ac3a28e9107ca16648e384c302ba44fc31880f906de43140188e6b0e8a3a441f285990c62471c2618e488c6f306468f847d01824ba48c2830f239d16568e385038986441223dc47d16750b1601882c48713192423484be858b39ac3a28e91108d088e018807b1cd61d1474883e50b32172403f41d1806239ac3a28e910c6e0f9203fc07b020201fa0a3c291047104060de91c681c700c473587451d220f9406387e50e821f4472c91c7023a47d2055ce590fa2047203fc07f044a010c03d919a814b3d1c018921680ff3f7403f408f82060e3c75f407fa5f601ec16e807f18f502160db823e80ff0b7401883d3010e45247a3804b0e821d148e38e591cae1cf474891c107ca0c3c042808f00fe029405581e9028e36845e78e29037e1314392810102321d743ce80e307120e3c09541478e8a1cf48e082030e821f441ef92170d5615545dc8429079e44ea052c7451d220f94348830f09861d041e9852f02be03e40528da1037e1c9406cc4bb02020356265875f023102963a08e59014902160188f470e8a1cf48e08203238e1d0472c82dd00fe02140558257078e00c43a28e9107ca166439e91c104061d043e885f10bee17342aa80d5028a00345c592171bdd03562148e1c81571dc47264085898604f407c80310e8a3a441f2873d23821d0472c804b05ba0f4c04280a58902468405383730b29021672c80871b4206fc39280850ee2029a042c16f02422e1a03fc03105ba18ec7c08e2e80f7021405280ab01b240341188649049a051c1268649046200dc06a807b00fe12142408d96828f2ba4575803701aa051a055c085160602140e88469014a192405581450fdd02ae04281d108d2029412682230c92181425f86350b5616dc0558aa7154a30dc06d9051230502ae018808508d212fc2cc83e5014a0934018876d01b611ec6d28487015507460528085049a088c0e8864900a642742cc902b227e12fc23980310122031c28187e50e820f4c41f84c3058a30d49678c391c72143427d8c32858b00c404890c30406368c3a08e590902393412b82c48a07367424092fc83a3093409e813f028a19240298031161616642d585b707ca1f1c0e8848125fa1a949048aa7154a140a352c6a5152a140a585c64900a600c489f8631097e11cc61b8d9d168a34fc24080e7258e04e490483310f8e0f8c26180f906e640da111c2230c923d6a111cb030c920ce46778c0f15d22bac30282231dd2427406385990fca18c425f847319e24b3c37686e319e620e69638f6506f739d4803422395d62ba409e8145107233c2042cfdd014a0dec16e824d010a194c11882dd0ee201ea042c231006e2c2c5868cf501aa021411185e7028d0dee59f80a5049a2d2416e8031213a02442cc80c7177a0dea5a4c2dd1f7a33d259fc0a5049a0b7409e813f028a2cfc3298b49187630ac5998c729693093419c82dd00621dc45a48da717be2f7411292d320ad2d2616e8771009600c45a48043044a06cc797859907ca1f1472c80a71c9a05bc12b8f4f053e3a9c11b860922d12d2616e8771006235045a481dd258e1f1c1f184c301f2153c81783730e412e1e7a78d6c967f33d46728d2d1667010c8684b03808608943934a6b827a4a124fdc5990d7126d607389a7829203d223dc0db0062460c8b584c308f602ac1f1476d81b61db2052cfdd0149211e1f28599097d1fbe94284be86fb10b420342a1887e429a03dc03700620354150807b04ae0124732874f018e1f1c04883e3027a130c7aa41bd89863ec2052cfaf0149051e03d8ef3054d02960528147044a010c6f781bd06fa1c9e2dd8f2e86fb1204021822503760b740188b8b18aa2e1c8ce9208837b) (ReplayFast.packedGroup 6 0x103c79a8de6a5db15f46fb92bf094237b4970c40f25a713ec28752bf9bf218f48668db6a57712043e28e911cb21f443f390f123ee157c24f4e4f9cb21cf40478f3a83df07bc01247a984e6393c3d483b0a5730e4435b88650e0933e667c8b1919b148262d19208a53b07c413652999f5a373a89bc455226d437e34490e90ceb437c42645b78c0a08ea0eac1d520fa1bb42db863083ab18cc31a85b70b5608ba0e6c02b00d900160ea8005039919ae33586750b9520ee41d86b68c831c0c320883d10d50bb617c82ed04694a5e27d84290a1d49be0188f7723b31f0c84e80c723b249ba942d0f1223612e2937c7e50971494e26e81d0817702ec421523d89ba056291bcfb309bd48962939252a42b122c255446b88d64ae2904c251108d4766055874082f718140bd50f587ae43d47f84ead9eee050490e483b90761902370c1e904e23ab233bc6750cee141417e85d88dbf0c5c94b44b583e212d232bc6df0cae1b82750c6ab061207ac75051d385660c5c17f5033874a40ca1dac3b905ae0ed2369c45908b61b4a8e7c68923873b0c874509180c24562733c02b0416399a828c46d20a13e4e239909097bf0d1c5ef47f387aa1fca07dc04301f5269e26e8f9283af269c0eb50e381ce438a629c04718a53e1e1c68f86859308a416440ed8a5203b2116c06104593ede0618fb6a3570c4494e40a9890a02a2888c60b2221300e0168c02a343167c91b4f7580663dd2364c4610d9146762638b40a283060c8a0519b879e1c8a8cbc04509c23d5a8c4c4c3230700f47ab511d8902012c88e91fca2e700f404c4fe181a23f82809c4ed0986404c8fb516b8abe4a628aec3cd035144ee9638d508e3f0f3c38f40e38822038a899c031082236ca897c0cf095f10fc2575115887e17d2885c02b041601c281dc63b207543fe2dd85f0a1af193486ac6f30da24242868c47502c63dfa84fc20b23852eb610187c7175916d62508757213d03a607485b4a19b1b54581c3cf160543160a88fe4a17b0b740494cf3841633ca85ac45b0c5d42ce2448f9e9e93027c0a5923c892f011424b4ee388ce137489e443d81ae10f47a443fd84960ff2745cee323ed36d60b78e8a83fb39040fe867d05fd35e66bc8db4a15b090c1258da6a10b421470950a7873a08f2850c3a304d912d61d184b4908f00c44238096a10b09441258d7aa02f00c480b83e6992b384c64f824519291e4e3c98e64892f10bc24b507580e2023c84f449789c2125a197c52b065d19a62c4866886e73aa40af8f2506e6474a1f9c59907e5416605f8092a0af024c06e4f13807a3c4a829c03d02b63c4a824c03107a6021c28b9048a0a3139c0e850498eb61d047bb503582823ba2072c1b301c940ae062807aa043408412382431b1140866d8824d1af5403e02182cb03c9180630085969fef02d41d180b29f7b00e485a80809f0f1b0c1914f7d84fa0ec27bbc14101213dce09f8247012d3d5602592be86eb44549734237964a20fc16e8f551b1a3dcc5568029046e1d3c0638e6b1dd2094c09e837516fd08de6c6883f05ba3dcc5568481046e39327b9c40f20693d5641f82dd1b1a2bda592c83f05ba2c947aa423784ae0adc15a82369eab2d445d28d8d808e08946294b259eaa18ec41f8251005e39ac06387e50e8e39f416e8ba5079e36348f08be3259e2fa40c38435164a1c8c28b81410daa3d6e41885469b1b1c8c41f860b0cf219c415982b91b193d56017883f04a23e045884f4f80c212442044f2582be42124d3c037134d3bce15a82b90306052409949a785660ae44d34e9385660ae407a4e8989023932742c03701e9061e29382b50572061a694cd291e99398615982b9007a457272ac04904ae4562724c20b1d0938a615b82b907b249ba10dc14f043537d6282850e907f315441f4df18b32050484e4da5818a024a1bac2b505660f141ba4d9d8bf24a2a6c6d1ed0dfd35c615a8b0e9adb02f47444187830e04ea6b5c4350a21355613182369a83138407e4d3f808e17040f2485f8fca1f8c0638e5910bd34e61378cf0969300b45a44d299ad64b9a688c41115cd343e20b8ae686a30d4451d4d0d812633c2679c63d24c133c617a82f3056e0ad41368236907f0bd417982eb05ee20fa672cac304162d425dbc44b0a8d2ce65db82511671338e208807a953b103c2708a9c88e311c45a74ce1a2161d0262ac2b7056a465a629c2b70566435261cc5c1171530de081825c981f031c3e3873f201d1d963b28aad082a2e423b2c4170ec92fd68728be897e313845f84aaf80aa2aba5f8c03716112f7e34792b28437148410d4af188a645f2197c0e7065e2bc25eec69f0cfd03b627c80ec85930b242df8f9697a711bc72a4bd1a03631ca5e7c7c70d492ef62db91d897170114270843507e12e1e16580430182080c7bb880a96ab00f492b46f989ba3d9497186f91ef903b607690a0908f211c3a24b4d886a3ea216ac6f305a92d2602684110fca1f8c3f387c70fa21cf41f292e700e216645a2c5cd040617c21f4c6f308e60fa4899862e8c3f166430f4b3f8ca616e49124b0d8c0a41d2585c49321992c0e329872295fb039c5784aeb86220842574c03b086e4b6a557c3d700763c92553c13f152b00bc8974a6b91fa071c48349ab84c6170a423ce9107cd20fe5f88bf505fd18a601880c70f8e02441f283e3027a))) (q (q (ReplayFast.packedGroup 6 0xad41598abb157a14542be88070daa1b641e78aa9029a0de2022c2b5057204f409c8453169e01121bbc83f16862c1c5ed915300cf396c7aa4045808a019a17bcbd505ee04f415982b9008a350217bcb770f5a08dc47082b3057202443a082f70cf20ddc8f68b071642216c7988bda86ef2ddc3d68b2505ee19e442e8abb082a2eba17bc7ad046e23840488741164a0bdc1f8841506ee2ebc57d8b1b09b211b40b2885b0a9a146c5d843f1a3c22aea1bbc2f70f5a08dc47080910e823cc41bb91e1160d0dde1bb885b23c22c821bbcbdb21b200445fa42f7878a0ad415982f70daa0dda17bc7ad046e238404887471cfa1d247858b2505ea0bcc17582f715861054594840f107e182c3d685170e52151c2be849b09860fc41288b3921c22d1a1f8c83f0c4e16641f8801117ea2efa33cc7ad046e23843d68b2505ea0bcc17582f71652145c33c852f0ce220fc30586ff01221d1c73e82e1056a0acc86688070a8e126c60184c31406270453e8a7f0676067454348e1805200bc5524865879e3a5242ec2b3057247b23d6cfe315b510ce0258b9085c31944329843318aa0b8459687ad1a1a2d5a3d6c2b7056634fa170c4330ca631545b782e104a2093c5658db702c20f248fc443398aa1eb4219865305c220fc122824915922cc4678865101262cd4428c1611e111eb621982e10496090c62a8b4a8867315417084330496091c6fc8f5d0bd2398a219c2b7056610cc2f4804303c910ce32982b70566077c629803f159e33c4328809287df2cf41288ad286a321447a342e18ca60b821a2c029068a39aa170c65105c22f521a2c4331e990b8617082030c760bd4175883f0bc617a42f68345046a0d447a78b8b0c16024c7308aac86a30bd4179826d15861eb45d2804706a20fba3d6c02d082e498c58846c3882e498a1a2c22b16a20bd41798345174a2abc7c4826d06a31154945434596ee20fc30582f505e60adc15a809304da2b9c11f841108b649a45df42e18c760b845bb834505663c921a2c6c306a20d1467287ab85660ae474246c39cc220fc5f183390c1619e415b8adb0d863cac0a485f9200d1b0e33c867106721bfc4fc434580863a4a170cbd505c20d4415a82b3146a28cc19d8347068a28da1a8c15d171d0b8615b82b506a20b842fc823c86a30ad4159835113e60d143618347069a27ba361c2b5056628ec1ae89f085c30ad415988f105c2291c51d89f10e2a1c5c5278a4b149a292435e868921d214f494842e191e220fc36187ab05c21eb416b838d239e294438a8a5c85c318ec36a87170e22188c47188e114aa29444158be121d20b8443247ad91e21b0c3d587ad1d62294a3d6c7151f0e3ac452f47ab8f561eb4427886321d2294438b89f514b62f7c29e8a568d870acc51e89ef0e2a1c5c5228a41148628fc361838d0d0614f4191885d0db923c615a82b311e228ec1c08a41061a23ce1d987bd109e1a9a478c83f0c760c0c52c838107661ef43dc884f0f4e3bd487492950daa1c4431188f111e629744158be105c23a6a94aceb114b5296615a8a3486a30ad41598a59067e0d4252cc2b5056627bc19d89f0942714f436e49f7860e473a1a2c2b505661c5438b8a5f149a290c52d8a59068a43a44fb884b03323bd49418a129b67058404d4b919cb2479a3c9c4810f252ab65568acf172a2e4420a80291b6542363a48ed11e16130c84686268dc3105c016804b0902186425091550b6a498c3f181e9061e396437080a70f024a3e1c781030f3949be20b85b4a45b19547d24ef187ae0f7422f85cb0c8a39ba768c0311de20f9a737c3d708a218d42e54a0da3560c447684a039406282429c8a0c8d9b1b3473750ad8d6217ca04cc0350131418e94792b2815f02bc11d45b5890216d2667c0931b8132668568ccf048a326257ecafd065e418a725ce4b0bed45de1cb91769c97392c2f745438c8a18c21c5c4170a85048e1c58122a41b15841c992949f3b3e742c151c5916600928c8c3110dc145266f78c4d082a378a764c6b510cb219474d4c299852301409f8c509733113c229857694172e0c0a28b98940f07a457583110d0e4832502c6af0e3107664ca81d893db00a48a449eb95d61a0c76486b493d327a44f58a050aca282a4f5c5610abe281a4f4c9eb13d215744f6426580be09940584de59b8618f470541f39bca09241258cac83df07cc0f7511983e202bc85047a987061ea2840c02d090e430c04887450e7a1d0472c9118a09305049374fcf80b63f3a7b1c05b0856469279cc0c722a53b6e21492729b6311a43238eda8c6711647cf45c5891648b22d9c605161e06cc31986350b8a16cc07086cb1ef619fc2948462987f00b48408f46825309140944c038282300c04a917f206a454c977824b25da10fc61f4c03818e1f943a28e911e72103c21f8429086a300c6278c4d08fa471401891912091300e79c843518060b746f34c03818e1f9479c840f086a10a46f6847d22ae300c6d84f398e821f4479c8f631bda11f420a8fcd23093d8e2be92d31bed3ce63058f631e723ebc62b4f6398ae18f406387e50e8e39f4305857d1bee12540a0851721d60d847b14f39818e1f943a38e7d0afa37dc0a08517187e43ac79c8f638a224afc7b152ef828202548bf903522a6092c9768f351b614bb67d78c4d1f9230c295fd2ed0282022c95f84a11c42) (ReplayFast.packedGroup 6 0xb8438a88990e0e264c4cc898d128e260c8bd884b103e3bd49588e9b250624842ae88d5096a25d2383c5e920f20c6438a88990d7a178c1708023002e0074010888d112a222c43f8889071a45ec425881f1dea4ac4383920d10f6157443a84b5110d41e60a38451002e19443229079013a21e422f83d700463254049909a86471b041c083410645432e4cc8ef9131942860f890a0a17b36ec2d18dd2a1770c341db87bd109e1adc3418685131942ce67d841119fd2b861ed83d902222b8428250af8e1a1c72842c3d707b235fc6be84111af541e60dd85e90bc6225c44688951116220443c8683061a18742c386b72402169a6c6c989121e363448549899312186c30c898c828f41e444b814711264214854c61b10f1421683c826f112e051c44a86830d6a214c41e863f1125051e22f8023028d3c1617190551e0a226283cc89710ee09bc3298893112a46ac429883d10f2186c31f505587ba0f640f481eb10f6390c446504d87ba0f5c340868b0d06172c4c549778abe25da7f4c1bb0c16172a7f1c8570e621f027e2c3530682248a3e0c30907020d043e0464187020d041d8439187221902710c0871c413eae0169210954b180c5524f8782ca4a22520c30914811b3635786cc9e6b10dc79a4f7d86264a8a74ac4951d293ace01883e4846f122411b4123869a048a4b6c34b1d6511ae147911881a7034c235420180ca0802148c29112d90b9e20982e686f710441bd40a9805202a279fc49522213b9e11990a89d8700b490b46c988aa1b22758d2e51dcd388623e8e209d2b182c85e4e8588e6435a730c47321a907f635881fc94d7086c7e241c994d623ac46e81c911b138e671c896a9cb7117422b818b2569233e46788a9069a23fa467c35f069622ba464c8cf07c2232271cc3e112f125b61d2929c91a31a7c2e548a391a2228c4ca896d23ba24c25edc023002e1a5c5ed4d8d8c2e241a6aac45f25ad34fe22880171a7d32568428c949313262430e89969a830da411e4d3f8142067404e4d0d87ba0f647204a6b94d6070c0e2892c99cb005c00e8eb8986f3adc11e4bf58d5e1b1c7bd41138606044a5f8c90d13320d544ab4be180d6317a5efc69d110907d60fa85d897b71a6c0f14bbf86e208f25d7c28104fa258c2f588ee868f24941a389369723432c4a64b8f971e0cf41a0890e971f24041a5895886872e3c480834312492e3e19e833b11f92e2e5c588ff06b6251a5c5c343068e243a5b7c451002e0272595cb2b10112d5e228801701412d467cd8f7a9677081c107802d13ea0f8c1f2804f090218f48ab87ed06ea45543f187e70d56202412d8e590fa21cf459d88271e7e3a1a5a7d28f0f0208425a5c411090a00c41f191c721821f1413a91b4968f10448ec917e968710fc8d24b3d81b64c0a59cc2530db2025c598ce7f0a8d1dbe01882470ede39aa557c8b1126e0d344ac437d80b60df2272c46d09b247fa269c51b07ae13942698aae965b45e408b44c18022004c27c84c108b2101a51ec2631479284e34186bd14252ca67678afa964b1b2c37f40eb80ae03aa3cec103070a1e72590c1ed168127be14689ee9637057c6e747c185060ec21dcc61b05020ee43e0865696231a842884b07861a3b0a580c5491d452bf6081811895f70e0c1d8421383d6084a567d1df01291966189810525461d743b387f510ae13cc32c86b695971e5c21f91b2817342ec05c4ac98d5607b49474abd8066430255dc02f049a39aa557d0db1f552ab61238df895531d348e04aa58c8a1b8c3174a878d66143a53fd28d248d29f62618ed094e3063c0d14a6587921c8a3b8c4810ee1296e7c9864514b5297e8c7927494bb48c476991ae94b72ef453245098d661422202c6b30d62101252cc2dd1bf1295631d825587920952529c63d107d293e7e18ec487d711b428e851f1f860fac272845908c215ec2e98a4f0b2d180623986fd20aa20142a885d308b21804527c01b08110a9e1e280c9054d150e37a8542949b14e45ef4a4b88a2115c7cf4a499f3619fa523c6e30dda3dea522c417039f00b40e741b7836e09a42e14a4388ea0282520c1e904ee084251fc38322b528f606490af030600640584a3b88ca0faa51bc51507e528d602d842d010128ce1228db69407105482649f98406109a4fac04b090200b420b92c288f7105c96787d108f527ce0a88f1293e30c247be41238d82048a4f7c31903e208d24e0c17523c6146453848f1901a478a2bcc5c1086a15e2304c4111c721f12196c609065a20b22e3c42f0b8d238e195823d03722bf20fbc1f704d923860168fe92381217623490b29067191483c47ad887220ca33cd26322aa12842da8205041a1f8c72c80a7071e30da2a6c2511e8d0fce044924e81cb010c07242bf84c6024a089c68f06a60afa086c11302190fbe081922086f30dc4881437789860fca03ec07d00ae445a17bc41300f50ade2099232827704ec41f42378846102209dc13b16ed061e5bb8045174a20fc09dc2dd1cc22b6a022cbf1092e2ddc02282b7056a3552022cb770f5a0bdc0228ab51602363441f81871796121c014808d056a0ae41f78e6b0e823964726813b1ea901160c3821b0f5a0ad415c823711c2011404887411cb20de42a68b0706ee1204726813b82de095c09d8461251515360c390cd17d20fc628a857d100d0de641f81870436)) (q (ReplayFast.packedGroup 6 0xfde4c0830d07ba0f6c059869d13063adc341893f0d6e3b3c320437f93020c34170897907c21a144b580b321761adc17183850706212c466891b103e2b84686897307ee25ea109c213061a3d7c45242998d5e0f741ed86cf1d6e0da4350863e84271c4410983b51c8a0edc19c838307020a6449088c1122a0d5c3678fb511550a66091871104260ed41db838117e21a9c42a881306fe391417086af013a0a5414c902f118a2b84287429987b2155c2c18411082e310c148ce5b0f2e3392109c1230f7a208c42787850d4e1c14091898b07ba0f5c1ec82131322178c72188f50ca61914328891f14823b0420b90bc8427084c20992430521084e109829191ea027414c83d70c8a19440498291123e07b491f84110c2e42f411590848e0b1ef442786a70f0a176c4c885e911ea07ac94f88a48247048c38288710cb314444a5871112ce0f741ed865906a60d0449389390d423ada32cc96512961c444b38683113e41e442b873110a61e1c186809d07ba0f6c7c68a3f0766231c48c8381127211ac75b869d0cb121c64a58969070e259438e830d11e60b841ee8023002e0f6c00e80210a221a64543867f0d9624e419d833f124e03cc8e247c1918e43544ae470582461c8438281230e451c163828123129625945fa86970d36258449390e9109a1e6471d89028e0b048c4a589630e0a04ea091c1230e2625a44af8965013a227c0cd83130d4e231c42585611dea4902091c9670f82259434183c9113e41e442587a7013a11740118017003a00840cd819d118e471409a8123106e24e23e0c96712d2257c04e89650d061ad44258ef5241a066c46347058502240a32cc96511ce25844819191123234342f9463f92de12d64b283e1131512c6159869b0cfd0e5e31e8dee86bf0d3c47f42d9964a08f215fc949067a24420a3c3870702252204ec09d028e117c011815d029203820d4c3dd07ae18b42e5409d813a06a20e1c8570d4d027604e81470046005c00e8021110a1c4c4388899112a1c5c18988931112070c32c88870a0e220c24d8f9d0d4d0a3600b802101e902ce34c8bf4813b02cc101814708a20f741eb8023002e0f6c00e80210e2e1c4c44988990962222444a83110d0e070c95c8ec910f621fc15a86cb013a21e4146827f148e19fc34b869b17b6222c4b686191b26361464d83e1057e01ea146c8990046008400b801d1112070c22e84570ae22fb20e1c4b511a102ce2618023002e007401088771112225434386b51096207c77a80b3111617ac28840b383ea22340a387131132007422b92b11dbe21ec171828d072e4a7438284b50165066618881eb1d95051e16c8877028e0664440827d10f1066644a88970d060b6443b83110d6e212c77a81c30046005c00e80210e2a2264444920d10ea21e431f835f033221ca31fc6bd0d060c4435b884d0faa3b1c3468a1310fa221407988728c2f104c5ee4147912e0b6443b81c30046005c00e80210c8a225418886a71096213442b8ef50faa1cc478289eb1112185c38a8899241a21d40a3887f1d3612d62ab855d21aa221a0a3c89703861c5444c81470c7e36dc50984b48c7f06ec16c83d7067218fc4b68b6f0cd63ed231fc01700420c5475a81992115185e44b8881076a0d5443c41c385b20f741ed81c31de2415443b889711262204184871b112a1a9c4298857107a1cc43e0887f1d6e1a7c30b863ea0ab0f246aa81c3062a3bc40e182d907ba0f6443b88970e32225482a8e4313d617c40dd8a9aa153182c86f41c383863bc616c8877112609fc43c41c385b23bc443b887d038621e27e2c0931a0d3bc616c8877112e225443e90e910963bd478289ea97bb10446224b6f912e21f41ae887292db21dc43e81c71115185e30b889691a3158443a457f92160d6c498431991fa206c48642d98632225c16c90a911250ee61ee83d711a10b6618c845f08a218d416c436987ba0f6c1598bdc85b30b6419c896d0632225c1b4814708be11441eb8023002e0f6404e8893110221e4140823d0656372c6e08ca91ba6353404984111a0a2254824830d07710b662bf8df906d20b6444b814708a2005c18b809d1fb21e96480835311f90d1e7e283468aff00742bf81f1028e0b6411a80170f490da60a382d9112e0c6422f84510c6a2dbc22f802310f208f47ec836910fa3bc444a4fd99bf235e48e891f29de30d6c4fb42d9912e06ec16c81db112a21e443e835b103538f6357871a97bf024c70942d98afe06ec44b831907ba0f6444582d91c861c6216cc68b111a38f444a8b410f6a0b6442686a692db0c6425846179116185c449457f8afe07d444b889910f622347ec88691046213c958888b112a43a443e81db0d3e3bc22bfc319112e12c4357801d0046005c010887b1126222444a868303ea25b444685570e121ad44258855103e204c958888b0afe126c2f588828aff0f741ed8bd50afe19fc29c8bde92db1a0c817887f0d6a212c3d3896d10f107d61ee83d903e93f060bb8fc0a1ab0f6c1ec81110a0941e618986b69ebf0c4c18589568e0f1a3c34189328ce70e7458744b586d621ca1cac9570646251218cd07906321c5444c4319a0f2225c25a83950bd2178c0a386bd06324a74446888b10f64ac47af9174863341e425a839506320b8400e8457016a02cc0f883c914d2060c3399168896b41e418c85e90bc6) (q (ReplayFast.packedGroup 6 0x44c091845108ae12ac3918213132e26644c1849b0d120c1c874884d10aa1e6439782831bde243c5c583590d9e45a445e813111aa0fbc4534213822606641098981046225fc22f84510c6a241430d835b1bf108c6874884d0f320c1c34782828427066434781130606265418386a7109a1e641418113060626540918199060e1a9c42a872f0576117c22883d90426104420b8635121615fc6fc8ec71036313c4778245046236da181c11308ae114425581990246126c1818a651bde0d6c486430383321a3c09190e9109a1e64183849b10aa1cbc109828386720b02109c11308ae114425581991bde0d741ad8b8b11521b3c7da88bf07de226a0ccc1130246117c22883dd07b6115c0cc821309560a0c4988707125624cc24d86b510a620f41e48def0c6a23f430d834b0c86248c1208eb70b7e3682141c1130d5e0da438483d9060619dc28742138332044c3578123042624941b486cf126e0c0c5c783088427066410986af06d21b3c089812306060c241aa834111fd084e0cc8213022624c422f84510c6a23f430d83551bf1084e0cc8319124a044c498812312661c1c18686b710ae1cc44268ed510a620f4425881f06720f741ed82130bbe24bc141865d0d82248c75b869d062a23f414083b10c860b8c20885d0862b24a432f86d709950a0e19c83150c3623f2109c93312620f741ec88dd0bea0a0c721821312250c6619c811302460c2418143158d060c3433a86b686130f741ec8e4303ea0c244aa8995123a23bc13b821286131abc1b481f507b20f7472186cf0612245c48f891511b63f8c8d5430983ea0c2413d827911c90c261ec83dd0d5e0da42ec81e703ea1b3c35d830912ae23943418311141a105c41d43098426251447a83090f522432109c683061a2ca435b419982260f741ec8997133224d40cc8959061a084c19c83031c8607d449088f704f62bec76792a68427084c181c69f08be0f7473781db0be9084e357836912b21b3c4a3899707ba0f6472181f5124209ec14f8b8f1b6d066635783690d9e251c34f8113132e26641ee83d9062a066419c8eb50376076c48788f70bea0d2413f8e43117a24840798a0712e1066608989970246114422b89830956126c1e48dee82271c54091833f0426044c1a9834106ae06641aa88fd053303cc28841998d5e0f741ed88ad115e1b3c75b83690d420e52089c33f0532084c35783dd07b60dfc0cc89330226251475b869d13160c0c109809d070a0e0c469891f1a1a11ac2f941138702044c4c5830386060c64349411387020b841ee83d707b61a7433f83230376044c18cc7990f760fdc4524199867e0a643838213061a1adc1bf833f05320b8410986af07ba0f5c1ed884d10ae1e6439881990d3a3adc33f83230376044c1da419990ae1cc442687d510a61f7c109830d067e0a643838199013a2c1c49683190db619742d381c911fa09cc489846b22be230a18cc5a306310ed6491838107ee227218cc61d06310dfe19f82990e0e048c109871107ba0f6c1bf83e10c821a8c71c84b514f23adc29c86a720c60ed2320c213053206642f4864111ba09f447e464193ee23d413e890c86ff1c1c4b78929061a470a191c6450cd50a6619f812304260dfc14c80f31c72195c4b7830d0d061adc42588570f4e1cc419183b50d9e190232bc123096a1a1c18686b71096213442b87a70faa1cc4191868d076a1aec320c36d1f6a457c46443b592760f844a0429986fe0cfc10983b5130222ec14c8945131614f41c0868b2566218c452873107ef3d7c1d943b584260cfc58882e10d5e0f741ed8eb70cfe1aec1da4395916a0f8445c437f867e084c35783690d761b3c1bf8395076b0fdc1da893e87ef1a0c18686a7109a1f5436e853d115e0ed61c0915a86ff084c35783690d9e0cfc0cc826f06fe0e564a28381114a3d7c1d987b90f4e0e521bfc6af06d21aec34f809d07ba0f5c00b801d061a1a0c35b884d0faa1b6c30585cb03b61944040815b20ad0cfe109871113320c3435388570e620cfc1da83f706fe251a1fbc7110d5e1b3c1b489f712690ed638886af171e251c3678369068f24d41a7890e867f048c3888999061a1a9c42b8731109a1e641ee83db131a0f844b88347126a1a8475b894706fe0cfc07988bc86ff0e041d943478e2238ec487421385c2048c1098959016618fc5c84213929e048c4ab81990daa1a0c109895107c245ec4a6884d0f321f541a3893706fe1904382434792a20f844a683dd07b63adc35083b48427253c34186d50d5e0f741ed86b5109a1e643ea83470d9e3adc1b4869d124a253429c821306b62402109ce9f0cae0914480419985c2048c22e845107ba0f6c1ec8213129e255c1fb85db12a618fc4ac86830d6a21343cc87d5068e3adc34e894d0a9614e42f4865311ca371c2098198868f25643418937068e2e3c382c6c10d1a4acc4a6853d01e622c21a3c9370d8224941a390a9124a24dc1ee83d7068e293474f894d03763fea1fbc2130246255c4a883e1129a45ec42687d50e0a0b841f0894d016645ec426879907ed1c1617080b312b20f741ed86a11d6e24dc95489008c8303cc55743f792b20ed649283071e0624021bfc925126e0d1c3608e9f0b46437a109c2e10246084c4c0830d06fe0fdc4b586870d6e215c39883b48c7f1a5c5fa43b5876a1c444c183551209) (ReplayFast.packedGroup 6 0x155c14c41d5803a051c4b181f500f23dec10986cb127202cc4b4895f03aa15f414cce9b10d2213c4b2889f052f0c4c3534213803a257c0ea809d12ce14f47b488b283eb114422b84aa83ab1374098c02107ae383a00ec3d7003a00841ec8e02803b007434e8130803b114422b84ab003a06a601083d71c150076228845709560074010814703aa3dec1ec83d7035202cc39083db07ba1bc48a486cb148e027420a8c5d03ea0a5c620863d0492242a0fac5f508be0f7401183d91c8208fa0d4c3dd07b606a438c41d580420f5c1ec8765172900761ee83d7003a2bb427181310b96182c41f814709c6007422883dd07ae0f6c57681d50b95051e01083d7175101e601083d7172a294c0c3402180f200840a3411388fa2d2424f402180f2008408982130e39064e016926e822701e4010811303261c74384809d0952191422f8023087e07d40a58161200d064e14c807900421c740c981a2853301e4010809d022612a4322845d08a2005c22b8507087e1c740fa82130ae6065c050421388be008c817823c828f1c8c010c451002e0a6405080210c8a027408984a90425008604e819d028e01e438c845f07ba008c1ed80210d3a30da010c45d00f211442a881470226141c15f871908be18bc17183c91bf20c1c0108837119d008622e83dd07b6008409c8eb70d4222b41ad88a8860f027422e8021060e066c09a43079bf20d3404e845d08ae20dc49e893f033614f42b988c50abe38c2171c0791b190afe03c899900f2229c18986a700f2051c08988a70a0e25d442a872f1ef9064e286819321a9051e04e80170042051a0ecc451002e0c520a3c19d01ed01e603c843b022501e603c82bf0e42051c22f8023177e051c22f80230c8a07640fa814b01c10afe0a38299833a0272146cb3b24c1051e5ab81468463005c0108f6c83eb07d404e4147828e044c3228213813a10fc0fac65320ad051e03c809d08ba115c0fa81470e42066c2bb8213148e1acc19f8bec8427005c74941f5879e1c820f3c95704fa23d20a3c11303ea027203cc711028e1abc3638281022602742288023002e079c03c85eb03ca084c146826f20ae0bb4050814b032e34fc1bc8b01114608c41cb8df8851b084c00b86af0d8e0a04011811303ce17ac0f2809d00f2051c228828d1b6e415c17680a1029634fc1bc8230851b027422f8023033108c61a1893706be248a109c11303ce027403c81470d5e0f741ed821304de04ec3784213813a114400b905702c202820fac43f20ad079e35786c70502051c56081df0e22117c1ee802307b2084c2f841df87ba0f5c7c141478d5e051a0ecc43f022506a622f8023186d048e091895904622492091c34706aa1e92089c017003a07d409185e9010207d40918653022618b40d48651013a114400b9057053202820d4c12303ea194c08986970bd22b040d4411388a2115c7cf811303b2027400b80210e3a067407a41d983ea07641dc8113013a007438e8aed060d0766322812382261c64011845f02464b940fa869707ba0f6c00b81d925d629220ecc12325ca0f5c0a390608247048c1a081130e321c8436f809d033a0a32091c12303ea044c2dd822b0e420274228845709560c1a0a3cc55148d048e137813b08a2117c0918635148e008c04e819925c9048e137813b03ea044c1ee83db0692077c1a9869f07724b940dd867f0d76048c38d86cb028e0c440e187310f162bac0ec82e312b6244415f89f083b30c4457582e31775051e4cd8957121a25140a3833d0e063bdc4f8412383ea077c1a9869f04de04ec1ee83db02260d24972867f0d760ee40dd85f50246027400b801d00420f6414985d903ce020418481d91336247c452839100d61292184c31115fe2baa0efc11303ea0d24137813b02460f741ed81df11b223d447c88ef0d3e4b9433f835711ee186c18443578d7623bc137809d0d96237c1ab829311d2236c24d839086af0e3446c826f11ca0c3419e929307610d2604e83dd07ae0a5c38d8697044a172a0efc3d70046005c46c81df11ea237483088f706b60d221a9c113013a117c1eb8023002e080c0ef9061240a1c6a184c45108ae0f647cf830885070a0c4cc434991ee23e446c88dd11de1af430d90de8683044c1e48720863300c483f41f583ea194422b81f508a212aa0faca87063214440fa869908be0f7401183db14910c66170813083eb07d4089812306321c7219fc33f130a25dc46b433f867e23342ae88ca867f15842b2897286330f641e48def082237b218ac36b01410c267398e2e83eb044c38c871d03ea027414d8645060f34fc82b41f5813a067401083cd0672005c00e8aed20f504c60fa85f6822704c4089830703eb07d42f743078262044c2fb43038606104c2088c6c8607319c20b8e1885831e5c2fb428187ba0f6c2584131822604c414082c10e262552160c1310c7e0ad4089828112861abc363836912620c0c34b833b07ba0f5c41f8fe910350a060898303026218fc09d86af0d8e0da4228845705820a042558a5311fa0ad4183833b11fd0c1e34b83dd07ae206c6f781bb0dea172a160c309060604c431f82b50d5e1b1c1b48925126e1a2418390e9109a1e641a182c086131c4c0984303826218fc09d8113132a1c4c4ab828112190a0e4ca861b121908c615d835b0f49084e721823883330a3c11c41318332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1054093926114de43041ba87e30fce1a442c387d10e7a169c8c28fab103a0414187904685131d5c9674283828a1fc2140c04b090200ac33c423f8dc640f2118c5110392143a109c5bb201d07fe0f08f97036a1a8433f41f982924ada0fac2fb0a09079e15782b10e49078e1c781031d41077e379838883b705d424381412145072634e8fb8835302f46d94199805a0f9a0a3cdbf0126340a098c6171b8a105c621412383d609fc10840a1862e076c54d409d802e07e40ff802480f30c2c3ce884080471054733402182e60cda00ec32b029a409c11f4017803a0b8c00b401d8142005e00e81230bc2048c03c8909003a17b4476802107ae384c170809d08be0f74011801707b60a440f08987038a187411c8b3713260a543788280824701e400e81230bd617944c78909130e18640f3412380f20074010809d08a20f5c22b81310bba263c0f38d55028e0a4c0914147826201e400e85dd1212263c0f3861b0332264a098c3dd07b217c47208d54816715f46de4079826202cc03c802107ae20fc15f413180f2079a059c07900420f5c70980a1803a117c2288131050501e600e80790bce02844858079003a17ac010845107ae115c09180790c1602cc04e81470526066618a863f0e41051e03c860b0166077c22f8ea6816702cc04e845f0046481439140b380420f5c5258de480f302cc03c863b1b1901e603c80b31b1901e60598079003a17b40cc81470352078c0e4821303e9072636c81c8842700841eb88f70416317a0f1c3d70042078a0d4c01d016617b40d4802100f2072436c83d703c702cc1188e0e839300841eb8de6835300844cc898d11ee1a141844147887e0072059c0b3028e066605086531215051e03c802107ae379c52580b30daa01e430580a1003a103c1ec81a9033217b4388871703ea07241b08f3f09420ebc1d687e50fd60c9478e86230c4e0a1c2fe8809103e2094425886b1df21c0c4cd41239f3e3792059c5cd0c760284010809d07ae17c45258de5051e243448388fb22f62c8c958407988a20f741ed84570166048c0cc81470de23e7c03c41998142242a091c02107ba0f5c1ed82e117521bc2059c01d024636342f680b30426078c00e85ed0376182c050830d0332212c40f88d91012241a109c0a1121907260e4821311e907260e481e392a22cac47241c983da09dc18688eb1df22c8c76f4199a196413435b40b3803a048c6c6809d095218ec050829b03ea0eac01083d71c1606643f287eb018e3c748a9828904ae008422f83d7004602cc65e4199803a103c01083d707b23c6425041239b1a00742f68023002e048c16581e2824700841eb8d9481430074010809d08be11441eb8023002e048c141819903ce26242f681e1047208f414a8c9501420a041b681c91b290a0601083d704fa35ec1248d8884fb093c51941e787ae0084709419982460a0c2e6802108be0f741eb8023002e0f6c0f385f104fa2e7c5d086f11bf206646c9828103c90666010809d08be0f5c01182410332370213ec45f004609f416c82fd056a08f217ec09d08be008c0cc833e85b309f4010845f07ae008c00b81e5044a2d64140cf9b050109f6010845f07ae008c00b8249048a09f40f2869b060e07cc89a82d884fb00841ee83d707b62cd46c48b370de1079e0918283003a00841eb8023002e0b842f68e130e221c5c32981e105fa0cfc0f3827d067a254219fc02107ba0f5c1ed8b591af61bc41278db6867b008434281c506134abc2c392010b510bf6091802111d623d447c88e50d0a161c18683870d6e214c42b87df0e6216a4127824507610a0e22f84512051048e17e81228263179c31a41238612080c148812315820a0c19e83070262117c0118d411c790c1e22f802324910a0e18383090406048c18a829100420f741eb83db05062ea43788de68507080c0118283101637e2183c29100420f5c19c833d060e0a0c709433d8612048c0dd81eb06222bfc148801d081e00841eb8211175e09fc0f98d3f12a9048e148830903d6008404e845f07ba0f5c01181df0b960ee43408341255a214c3c3833d024608e4149833f048209246c9433f80420f5c575824f1b810cf61a0833f06790d0601083d70506481c499433f84fe3b1c956893510a6186c950433d932a3b1c498431587ba0f5c00b867125d6172a184c291003a17ac17e802107ae23bc18388f70c36384a183c01d0042117c1eb8023002e077c34b85eb25d62ea45a842fd8522117c228863505c7315401083d7057f2ea452342918bce0072118c45d08a23942109c27712ad04c61968368803b007417081310426117422b857124fa0a42109c21300420f5c1ec82311c060f5c010841518bd0a6620a8bfe8463007414c81310462027422e865301ba407438a86588533027405e81310426007431d802108ba0f5c22b83d91c06317c68d841524f620a2118c651003904c60988213803a00841eb86511c1504c67e6802107ae384400e802107ae04c43228e128263007432981f5042625cc45090d5119a21bc23f83d1046246bc09887e50fc61454226879f0bfa159c1c9870310d2213c14b8980842715f4118813083eb00841eb8dc283b30bf475841d5882a36e2059c1d9047d007628884e3028e00744b181f500f23dec01083d712be084c05986cb12d224e40ea82991c0e15742b087c08533) (ReplayFast.packedGroup 6 0x45ec21f89e28ba3150c6c545918b2206aa2dfc2430b2310440804389835610441c4859106a71bcc1a9459188fa104401883571b5d0a56208847d024e1f8c72c87d11cba155412c8294871311f40d5841100620d5c12184f501c618ec0ef83df0711109e24a8093084d0ea68d18fd083573cdc0d54393a17e18aa191c5590eb506ae6e18f370b5216fc5018c5f087e49cc79b8e0f0b5216fc5018c5f24ea031c3f2802f0e820c8c70987d1072606ac8528d1a8357280c62f847d24ea2ea45d287410fa23964121804f1cca09e421f86450a22472427684bd080217342fa85ef0466166476e877d0dc606ac01b8723021a0efc5654393887e19145d48ba508fa491c70890870ad247241c984ed09ee013c20085cd0bea17bc10f87971dba3c9c38686e30e350c8e23e8e0f17522e943e88e590c1618f41ab9247081e384484385112392346c27684f7009e3994878840104ae05bc2e683a9222a2be4191869d03923e3c2c88238875315a410f87971e4e1c340d183a90e3a0dc41998ea28b7f3cdc6ca45b58db22edc79545a99e6e05a465e45a188fa008c2bfd005230915de20792728ae33b4c967456788fa105401483568acb05bc4d342bd8dee2992104d1f709da4722002c2450fba1d0c15e85a1041200122b0c279207d15763f287e7018e1cf47a3827f1e751546967857d0fc63bec72c82751cc914f6014841508fa497c41484f50fc609c48da435784960d5a1e8c3d11a5914e606890c48997095c1ed44b58dfe0f3c32986c70e4101f603e85111ee2143c0c88b04896314542be8f8b248d12a672c87d102111296530916b0e710b8e17192ce88bf333c682433f867e4b3a0b9c2792381022e027808b07aa4b543e28e590fa21c948788e5d0aaa06bc0d6817308bd05f69678109a1e239742aa91f7071e07b4084817d0ff21dd2235c08b08fa0f5496a87c51cb21f443ad90f11cba15542fd817308c707b422fce3f0f22173a1a1c7c50fa24b9c016804d0f9e1cfc03881eb23d611f48c2810513ea451208ec74f0fa60472146c04f068505b631d90c082d30a3491e828d02d211d47bf803d051a3a3423a803d02da11769298457934e11467809094862b00b404487e50fc60c543e38e590fa248ec1f28e5d0aaa131c59044279a0a30740118cf487ef30440498c4087d349648df429188fa12843f187d1230a0dd43f3873d005a4ba414892608747104420a8c5a872b1b648f78a9686db14941ac428d81320db4146905318f502660ad809886db4be4305828d02b600f424a90f71d260e8c1b6841107290e8e05e80931d2e317c5d4844f1f6e3d44119821f14d10db687b828d02b60db41d183e918963fe4067844f08a60fbc96a8fe51b0d0fbe95d86091bbd0fa6027815b051a18f4688915504ae02641ed8c3c87af11547bf43a382b60e5604c8c5e86db346c60f8d071a22033c7f28cf68133033c04c428d82b600f497b90f706da414c0ad8495051a02f40498dc307463f946ca428d86da43dc026841502b611f4549828d072a370c68383d71b0e168c96a8fed11c21f141878e590fa23974878918525ce0424564884087af00b46838b79152610540ad81bb057e18ec5a492cf1bbe3dfc227845308aa182493e8ea707c60f9494e8426857f00b4026841508fa12848aa8a6f21820afc3f180ab25090e5602684150746455c31e87e50f8e0e548aa825707ae0f766ca83db9dca3dfa1cac4151a3633dc01683e307ca27e4930428d882a376c697828d1c1d0db682990f7092a384c71a839502b600f41b68de101a244821b6c47d005a2fcc5f7841507aa0ed44fa863b24760f942618f5701ee14340898d7701be13b4055853b230a1ce43e980230ed60dac80c86c506d90ed6016837524c2082c1da43d98bf20daa1ebcb3b005a498a1e8c0931c190ee654f81e5808606cc5878eab03ca0e740f083170e96017407243b5805a105423e926103d60a521d8c43f24e50ebe8958cbc875b16643228396823f181408f43a3805633ca1cbc6f3140a0fa21cad0591a690e4e85c8d1a8723104423e8f2109710e3631e8caa871312541c3cd351b4a384a1c1ccf51b4a364a1bfc6ab0d5a0fe2146c02d0c7a0a321bcc01322110db61f283e30d221314334436b81164432075c6d907e1005e00b80ea8217005c085410d802e04321b4c01722ed07be00b81ee86bf005c58540e5802e03921aec01721b50d6e00b8e7686b3005c2314025802e00921abc63d09e90d5637e83538c521f94093863b07110d363e38eb2869308ac4364347882240aa1a1c80d20890706208847d07aa049c53787e50382003a1a0d11b259d0cfe42d87e2867b2d7c226412b8ea604aa0fbc23d074607da19bc5150afa151218ac02b009a0f543f181e70fc60b8c3e886ab25cd0c268c2843509b24102183c7d3181e1f5a17ec55f23090b8e044802b009a11f420a83d50fca1f8c3f38e590fa21cf472e90f125ce461403881ed071e042410687590e861dd441385cf0b1611348d1851702f90b66015804d08fa10541f28fed0f8a1f3c74887d10e7e1f9c9739185228e01c215fc37503da105493085b5061e2d3a158c10503d64512157c47d082a29bc860812706ea49842c386910fce07ac39e8783061e3eaa14dc5bb20850a5653790c10d222d02149c72f02310a46107810521ba29ba147c02d08fa)) (q (ReplayFast.packedGroup 6 0x4aec1f2800f1cb21f440f382651cba43c491984b902f205dc35581ed0fce1cf40388edf041a0ba2007c41500564aec1f2923b0d22022402683d50e721f8c974807109724b3c10681bf023a036400741c9838202d40b4829d03923cdc65c41c981aa008c05a82bb04de072431d84350056013420a826f030e05a423e81e3093e4b3c1328ad70e720f3c8cd872100e21b1c10185111fe62d320f1c0890056013420a826f08fa0f543f187e71cb21f440f382650e7a39748789233226201c41e781e315010aee20a816915a22b341718cb6853b02d40b4829d1dda32e214ec0b502d20ebc0e080230ca602d406a802302d20f3c15e919b23e21b5415d829d1dda32ea15dc04d082a05a423e849f0fc639643e8830905cd0a7677680d5082a00ac026847d04ca1ce40388205004602d41e7816915a22b34656824f05ce1d443d0829d05763c92173d0f1208a05bc8b18c86853b080c132882b246646142e684ed09de157c955850d21e216642e584c30e9e18942c285fd0b9e208440f87dd10964a9c34a42659cb21f4417e90f083930224015804d082a0f541ba88290d561f8c0f382808383072401186530381072605a8169190507060e08022833f39d407040d5804605a405a8faf181502d601181c9082201ec13782dd01aa067c01882af0c7602d401181c9082201ec06a819f04de0b7408380a30276369c1b382e7259d06ae208847d0e821d143e8873d1d2248cc7a692e924723acc0f5830f0b0e1a443c1419f81aa008c0e48411205630f206ac1c9033e035455d80230392104403d836505ba0a7206ac307082211f402683fb0e821d14063873d1d221f947a692e924723acc106810508f612dc2d280d4833f008c0e4841100f60b74815826f02760e0c0d5917f157604f41329181033e30b2132c36518e5067e064818304ca416c0cf8459078a0ef41e58aab14d106ae137813b018e1f94093863b03550e7e8cd87210d8e453c0d3438380460724208810700f5072679b81c886cf33d41338daa839307246ca43658c9202d20e4cf3703910c7e34b92de83930724011826f06ce105418f824d06ca192412a8de686cb008c137841506c90d9e1c18022853b03246fc83c504c60a7415182030c76497a0e4cf3703910aa61e790368393008c0e48367049a19241fc80b581920aa44d5826300360a8c05a80b1078a0e7c0c1908887f3192412a8d08874b15f4708436787061054026862b040619241b343839f5e317a0e4c1c91f5e317c0268415005e11f473580c70fca18ac25082030c760d9e68d80c910c90d960e4831e86433964047431f809e00bc04383d51cd627b43158741041a081472c87d103ce39748788555071e040c355825c8393094470941c184de061c0d5c26701920f3c3909037074a0e9c1d0929a820f03241b940238046041c0b48caa82430d9c1b28321063e1c02083c1070046361a083c1ab0062008c0e481c1020e038c31d824d024236da0e0c1ab004607241c1835307f209346db8a5503810fe620891e90e8a3a4475985a50b3a07048f487410fa2395c20891c708fa3bf431d8053010e0f541f78c470a7615f41fc43efa3d21d147488eb30b321d043e88345168a48ca0e0c41108fa44cc7108a63157a093409e8599038a130c6db925f0ff63044623814120723082090c4110a861bd42cc839f0da20fbc1f24107968e038c0278031010e104423e8a63024e2af40e087e3097639643e88e5d21e215540f6810702421cdc4138ede86ab10441aa43838392008c0d58411070618ec12a8fb11b6e130c12691c6870744cc531824d0b32150c6db435388220d4a0e4c1ab082220646f0802382d2072464e81ab03920e0c20881691816008c2d0873b09da1f1c91d84c30a190e0e0d5841115ce07241c18033084e10447d8901323910e260b48388884f1044573883f02d20e246418cd1210e030c669857d087e26da1c4cadf02be296a1c1c16919a907260d58389084e07241c180e2839306ac0e48427092a11f4208803106ae127429a82470b1618ec12a8d8e8b1711f4208803106ae298c1da85990a8630c229acc3d0a6747a43a2873d0e821f4420891c70e561a4423e803106ae34a2213c1ab08fa104401883570486038c0e492750e8a1cf421380530e5616942ce91c71dfa031c3f287410fa2395c5018389010e0f54299853b259e0fe6298875b00a313142618ac518f24b1c2868c2d09da0fec1fc800900a240642e786c51f4514ce5018c748713072423e81ab082200c41ab83890a66038c14a827504fe39743a787510f8e1cf47598f4d0b32410c61d4533871211f40d5841100620d5c24a8353093b024c67a4389839211f40d5841100620d5c93a82430e8a13d4071873d0c76077c21341c983560e242df859103920e0e123847d082200c41ab816916962d1c14a82751cba1d3c72c87c70fc63acc25c85990a76174464c41c983560e242df847d082200c41ab849d0c76104421f8da9039212e43f287c7106248e20e4c43f092a0f7c1c18831087e2a1c41f8031010e104423e83d50f860f8c29987c50eb61f447d891c909da0fec1fc80510b9a162c2e785ef104216ac0e486bb0bfd127624a847d03561044018835707be0e242df83830b22091c04383d51c42298c86086910b3201a42e8853b0a6a12742c485a7103a1ed43b3884d022e) (ReplayFast.packedGroup 6 0x11f4774804d0e8a1cf479d82030e821f4491985cd106a18ec0288e13061343fc007416d868e0146109810908fa1044018805102da0d5c74a8db7028a34020b6c16d00a2084c084849506120f440a28df88613042418482fd0c76082418a8db71a0204fc6a5913f20b50c56084800f037614cc1238df286131044084800f037611f40a282d9051e0ba46db827f0a763d347e5923882db014408480310822084c040847d092a05b430581ab86ae0fda0b6c10901021044007847d18ea125414c883f006205140a08c131556308c021905b1eae116422984c302da16ca028c10900621044040847d092a4274710863b00a2182c1ab861907de0fda028c10922fe020400781bb00a206ac63a40518102125405a80510533024c60e40518212104484e808707aa11f48bf87410f86031c3f284b90a621d6c2c492cf016a1f4472b86910102014c02841ab854206aa109c0810212003c109830906860d4c0a083150ace0a621a9c10904260c2424a83471bca20d21a3c08118bd0d0e6de856718b50c26109860b0102042423e8495082200c4049835707ee340418380b48427084c1848e0f0212003c0a083431a32472c6ae4343a5ea003a18acb1918490c26109800f092a0c1c97a83d0860f04240188411027a020400781410d4a1f3c39f8b87163230b217ec00f03760a3a174c37b02110b668e3853b1df9084e16c800f010204240ae82bf003e084c20a8ee90e8a1cf45c3421384263172171c49517be346216cc109001e10443e184c3165d06ae29981aa854304248bf87450e7a3884208800f0376013479d827f035502d6208810922fe1d0406387e50e8a1cf484e847b0f8502067d7800f18720b64007822b010202d408482e3027a0b9c0718299054236f214cc14502820a62173c25320be36da171c08102120b645a38dc285b3003c115808102120b6417387ad1f6e0b8c68042e785b204f4007822b010202d401c8109092a3edc8598cfb20be36dc129813f238e420c66c42e3828a050467c42d9801e30e4007822b0102042424a8fb7216633ec0de87c2810302d400780390212092c11582d905c61eb421c85c118a602041bc8f89248a42b47de801b057e114c26b84eb058e03cc7ac90e305ce199c04a42e78e82396472e90f104ae05bc20d849885c702d4084800f045618f41259133007210fc1bc8f6d057e0b8c70781451bcd0b8e007822b087e0de401c8f6d016a042431e824b2266383c05a8109049602543a38e7d001e08ac21f8379057e18f48998fb1098616d46f342d9801e30e40078109016a18f4125913304563edc68d42bf859605748dc409d813a1762152c63d04962b3a14ac1451b6d07061a98108816b003c14a81c1021209bc0348c3901690a560078c39057e070415282951bc10b0e1158039087e46cc1e082c306350a5608480e300621044007822b007206ec14a42bf8382384a15dc145028244ec6fb4295852a09d472e874f0f8e46c2152c49503820e1a14ed2bb1d650a666a28b191b6d0a46372854a841316ec00741e38a3a492a074c1b3065a398c0748024838f1aa43568ee081ab03548fa87e31cb21f44878856323ed03562ad855901a907162be9218824f1664891412589c22cba089c52b20b50426084852f001e071c112826f02d22b7456c81bb08fa44b47d78cbd0226302c0928c83057e18ec1e7872123360e4414f802d04ae40cc72e85570e9e1d442c087c70e7a1e8440883e5238248cc4118808824b05a47d78c0b001e089456d80c904ce07143f188290c760f3c390919b20660a92084c16919a2071c08481270c76466c00782250249049e0b483d508fa003c0e38faf181610540938c8304de2b7456c81bb057e3f2465e412795b6099c09390c719a5072628b9100838f05a400781c90822071a0e4c1690212335465581c919060e34007847d09421f8c3e88c39197a0a441048c0a839305a400784950126071e61c8cbc838b2b7c56d826714d6334c6478f330fe5049e7eb8263191e0f6475341258ade3c3c25a4113892a0fd414c4109801e05a42dd810919a2172400785bb0c1605a465587b3197a0704605903b0769042608481691906003c092900d0226302a092c10902d2320c305800f1956049465e84110382302c18a83b5259e18ec66981b30c0a095409392288383403400741138c92003c11284150b7611f475582571cba17c43a885cd0f4248ca084c11302d23344007901b195616ec08484150f6632f4148863b169209549678cd3036618143188127a58e0382092c7b3001d0486301836c82270a6c0074109801e400400785bb02d2003c305883f0771036630290fa818b302c0628c8281ab3a2c87840b598f637841a38e12811711cc26e913d08b901c66a28c4102aa36f2011c7090dc61c7a007c169001e02d464e400f81aa02d4011800f02120494015808b01b219243058557009a1054137816904aa466c5a48ad915ba32cc66881130daa049c16c83430b3a169491d84c50a7602ac39c87af258e01c4647820d038a071c0904125801e008c05a80d50212022c13781870711022e137816901b2022c66a40d984de061c0b480d8823b03248924109816a16a206cc2671905003e06a80b502d207040e4800f19a5022e007802b082a39e43e28e590fa243c4084846b024a022a007c0890056013420a847d07aa))) (q (q (ReplayFast.packedGroup 6 0x3440a5902281fb058404f40d582b6425a05ad17d11c60cbc29384e30cde0b3c29680e702a603f2055c0e7004902a601690fd07c9020671b92c71aed003e79b800e80df39fc2da4051828230b2007c109016a020405481051e8e094c6f38051016a105408480a90ace04147a38253015605ac23e84a10c76047400783c500de1ce472c8e5d04ae089414f406f80a202d420a81090152159c0828f4704a602ac0b5847d094218ec014849f023a1844026852f010e003c0dd83d51e7601bc101830f053e095c72e874f0ea211343d080d52466048c2c088130f11047615e8db6820b042405a80a90ace00a40268415010e003c0dd847d07aa1d043a280c70fa21cf43f2918524663cec037849f061e07ac08282110f02207c3fa85cf0cc617ec19184f28157042405a80a901021054028808708fa0f547a380ab0e761ce439e87d10fce4614250849f09da184422685591a363efc70840ab821202a405a8f4704a63ba4040804d082a003c79d8203023a02ac7528d08823b04f42b382e68153020405a811d015205b470940a9821200a40268415010e003c0dd847d07aa1d043a280c71cb21f440f3873d0fca39741bf8f3b094209e4054416d80a2047408480b5082a11f4774813d02d6128431d8e6082d704247a38029009a1054043800f037611f41ea87e30fce39643e881e70e7a0dfc8c6411d8102042405a8029009a105400781bb08fa04743a087450fa21cf48c292331e7601bc0f5830f020a05ac171826f02f905ae08e80b5082a11f43a087d10212031c3f284a10c7648cc02687450e7a3cec10185cd061105a63018ed6823b020405a8109001e3ba40b4811d02d63a9468c416b827a3a140284169816a0424774808100a204740b48cfb1b6e04fc3db8d4482d302d40848f47010201440078169053607ca08ec0b501021054028847d01561cf43f384a10c76132470940ab816a0424774813d082a2e1c00740818212020416e80b50ace11f420a805101561f94250863b057a3d041f740ab82120b742b38415001e031c3e391e91d66094c2cc8e631b6d020605a841502120474051807b021204745a3813d014602d4040816908fa125406e8f6f016a0474055816b02122d1c09e883f082a014400787c702da3acc5b98599035637e40d9813f1a9a010c07381dd0a420cc492c81e103de3c420d5c109016a10543e3811d168e04f401486a5001d05ae0848029001e06ec29e82ae823b05ac084800f023a3a94671416d816a105408487c71d66166431d805108e644fc7ea416b823a02d4084849502da031c8f4816b016a1054084816d0f8e3acc2cc805120760bf20b6c4150212003c0dd847d0e761f4c7a692e9230a48cc082830f03d605b40bec21105261e220b6c47d021210543f284a10e763d3400781bb04fe14ca0b5cdf9048e117a08ec109016a00a400781bb023a09bc67182af0c7605ac3e7873f1e9a080c153416b8212014405a8029001e10540b5411d821201441aa80b5082a003c0dd849508be0bf4299827f05423d3409e86f70e76153c3e392bc816b020405a8c5e81c70f140d98263064e495410a82390442116c53440b58102042423e84110062038c05180b519c631ec1ab8c4a81c70424208808108fa02d4071811385ba31ea071c031092a06ac14c40b583820146028811d016a383c05581090146044c6718415001e06ec5b28dd916c6038c05486e1069902ae20a804f021214f44fa8b4b0aba038c75984b904fe02ac39c8f4c82271054051810900f608246ed8109001e038c1238e631be502d608e841500a204240078113027a050405a8b870e721cf472c87d10fce05f205ac10900a204740898145016a105423e804f05762e045be857d259e487c3f18e4f0fcd044e20a81091dd220d41098561218502d620a847d021200a4027808707aa2d1c82482d9022639643e881e71cba0dfc05a86e1053a12a205ac00f03760ba414782750169047602880a30102042408e8c5b074601ec0848b47027a00c4040800f08fa311c1ab8c731d56095c83f8e5d048e1d3c5e78c50823b01440408c5f014604246718109168e044c72c90f102de397412b80810822412461681450062003c23e8eab229a36dc1ab8df88227104408487c50fc648e429d84b880a3044c707810902da044c028826f001e084c0a28141023a342458c8cdc823b0424028826f02da084c20a8113056203240a0813d259e0aec1e2811d034a060c6ad42b180a205b420a8109009a003c3f3873d1e76080c92a4213821200a40268415001e06ec23e8ee90e821d1406387d10e7a1f948c292331e7601bc96781eb061e04141088781103e1fd48a1416d868e044e028826f0212003c0dd803105ba044c157863b19c603247ef41138226014408482dd0102003c5e88c188227014408482dd04de044c17480b5821211f405a800f03760a3c208853b0afa48e43e287cf0fa21cfc8c292331e9a0ac497441138212014416e8113028a084c0b683071bf1084e084814501020c1c609416d80a2406c007411384de061c084917f0822031c3f292cf0102307c1338c7880a3014470780510212084c0b68a0b0102003c24a83f5028a05046268db71a122dfc8a48d51057601342b380430226416c9678df90a5215742dd925f1eae080c0ff416d80a2042424a816d106a3794084816d082a) (ReplayFast.packedGroup 6 0x3dd487944bb882600b43e283e3098600f40ad850d14ee3d9a24ec6d90492168c8dd9123081e20bc7488e8288833d8c220446b88d63d8c0a943498b320d221cdc72307361c62235c1530883033c01a83d1887e0d567d891c9249a043625e810c82a7054c1e88f3703120d54220800f1969110631e847f0496003c6fe857d0a2a491c52f8a5d06461f946c880271bc6031c16589b5012a05046ac435582a606241e8848d08fe00c40078a5d0afa387a0a9cccd1c5611ac0c4824b23d20f441e98093010e1d0463f835502a6127412591e90e8a3a4404984410e81127670d85f9093906f60de8546893b092c7538257063234aa0a9cccd08d6024c1e88189093a092c6358d271c2a121c0a9449d849611ac8f487451d2231fc3a0808720ae024c1e983d103120d5425d849d081e3acc30689bc8977024c25d8188893b12744de44bb87a6021c12591e90e8231fc1aa84451c3631bc695841304c90d5628a92c906aa1f8224ec60d10623b42235cf371c1510ce01c884287a3135c668846b09ae127425d83d10c7a062492387e50f8e10cc64e446b88d612ea26bc49d09760f440c4847f006229742be846b049647a4264c7451d2210cc6d4449d9e6e32f425d83d103123cdc2648e0f00d218f423f857d0a2a491c52f87e50fc6031c3cf9279093a3622264ce0f049618f492387e5018e49e404a81411bce2c646af44bb87a218f40c484bb20ae132421489b9082e302a269c57d1379132631e847f049600c41c58a5d0afa31d225dcf37197a06241e88f371c1e11fc2be8a5d0052317a1e8c3d11e6e062425d8e0b199a130604983c323d21d043a28e911c56110669582231b4635bc22090f2897711ac1e8cf37031212ec705809320ae333470583c307a248c43a087451c563a442608c351032043e08790f2898310a42608067044605bc25c8d6e89833a0c67744bb9e6e062425d80dd199a382c1e892310e8238ac63785151cb2092c1e98d2b090e019c72683f302de095c1008d9d17b211347b844bb9e6e024c70544b98292068225ac00f1c4912a641f8439883e10e224fc721206e0e9c0d1449d87922a0c4f28ebd022e0c2c2b5872f0f7e45821bbd12306ee0e52246c00f198d11f60738d66887311b421c43e9a1c60fa223dc7230f1e17dc176903686531c8c8198720807700ec8e440e9808e03a2191c14524a20a0a09bc185065204da084c2f11be900ee7d8803b146a087c02d8fad0d6613fc0848f270e4611dc7f88ea3089e0c8a23bc70b0e410f0e122824b192d06266ef81891c6d0eee4fa81c58a0648ea0c4c1890776071471683c3001e388c214863d18f234cc2408e11082e00b441890c0889b10a427f850e8787003c01a80cf16863d8c21f805900ae2ec45d9807c83130eec71681c501262e745cd80bd001e37fc248806110b23fdc0c4822d0bae3e621ddc1c51c5a11c41e141c59c6e38b422681c51e6e11dc06e863d077511de79b80931c210716716863d089a003c6618c6504963cdc6ff8093038a0e2a226ce37089a3cdc02d8aed19a638446d68fb10496168c53e446b807211761158a34889b0f0c71640bb806a02ea1e1c00f1c450eee21489b91c22105c63c4323885210141be926909f2175c2e986f10e460eec1e1832288733b1426c90d90b5a16f41488509098219fa0cac195034510ce0de90f2884f00b420b8a6e884b10345e1441b801e310a20ac00f1b710fee0a284b087f3105c77e4293805e0a4a1d1c16507450fde23f8d81192200c45e2800f028235f40eb8d36842b003c6ed8dcd03ae08546a7406780ce3d1a1f7c14d13510c567088d1b18be478c6af42e988520ba418a43eb826236ea1ecc14d084904de0a6813687a300a40188c5887973aac339929c8783113c85a43bd89ee0ef2011c64d00450ef62498f1485cf1abc17343b980c64042148c51f052109563228254876b11cc41943af8a4614020e2c47d03890e8e2148600872328143b443898d5a1fda1c3c46d09a50e0e0198e7086f71aac8d04375883e0faa1b6c30f253d0d9e086850c86ab071470b84871a390d4e11580392365042e0858194868f0d1c0a2814319110d36123872a868f32bc6a981411bd10d0e1df83cd23650cbe65082951b8d0c9e6ac813f1bc5043608685048647016c174842b06290c862028315a15643bc17f430980262a62183c0310cc103e627180f885fb010c07381b1237d0ba6359848c825704ac6f742e78d323aea095d28702563322171c04b090e47043a68e6485b3372416c8cfc835706ac96742d996ba2d6c6dc81bf853a06fa15dc14b1e110ac690e8f72855f3d1c31584f50e8209e421942a78902012c014857d082e47f42a8921f0fc60c8493142a18286216a144c289213d0a7e7619034853b05d42be911c837f105c1e9802b009602242be92cf223a1f943f3817702f21f1c39e923b07ca4704262820d040a06fc399429b827e48748bf42998012428a149c2430ee10a3e01b80aa844315c48bf4215828248748c0421383ba36041238d8a841303dc7ba820306f1077612681dc83df15f428a8fa7248d07761218db6838b11fc2408d208383010c165815d236d06ae3f28801038905f60a2814119b505b62be8d8282d72cc454a415388260fba095c1431915048e9638d48823b039c0a4907a82131e5c75c410582ea04aa04fc477013e)) (q (ReplayFast.packedGroup 6 0x3941e681a2872718f44ff40afa45e13744d39089226e02ba1a6c2f50f6e01ca17ac073057a09e406e821b00e60de406e863d16660a9a10dcf37000a382a0aac40d172502ee90987411dd5020e10d80bb05ea020a002c155000a0d160498d34800b01cc89a818900e600140aa827920ae12d400784bb09620d14214849b18f63354025834d048e16641c944bb8606319c5da8bb9198a27d491c84c323ca37e412380a4896b0af46fc44b188fe003c76d8c67198a0e2c15e8aac88f700b4361445180b62bb4204c42d1f62113454384db0b26087c3cb8f270736152424f42eb88520baa0aac073226a05521c1d1e31a850a8621485f520c24b942e9880482ab0a8482b8155012601cc599837982be1374754850d03420efc95242a18542055217ac0390366212401280770219086e10d8a8701760de20aac0050c7a024c039815520ae0af4153cc93136105560aa82bd0c7a324c2b28451142d00160028e2e810b2c548794005810a01cc153816308ea3dfc00242eb908a02862d7906a800b01cc15382791e6e00141c1842905d60af40b1847517b2028442242eb85d60bd433882350b250286214866d01410e0e83b82bd082613cc6cb400580e60af4153816308ea09e479b818915722ad4422867b0b0a19b400284290143174c2c985ef01423c92002cc3515662adc24383d318c2013c1c1840f1cf21f343e2877f1cb21f4473280a723ee155412c825b02ee158c27785cf07e6208441385fd00090e0e15e810921290a9e0c4807304f2415c66682bd1bde09240188e6b0e82484c637806702de06840a78d6e854308ac01c8a35051300e4576843f0036043213cc3b100e5085e15e8fb1239237bc26184cd242643cc2828d3d029e432205dc217029e148492c82271e4e06140d140739e6e01cc70980731c6a062405d857d08fe024c0398279001e0a9c14482a1183a0e0c69142a1807e0a842be842918f600b420b89f5223a44c41f18fc115150a86007830318ce0a744fa8d6502964b2a144c0930afa11fc1508289183a0e0e8fe87e50f8e0712144cc7b082e0a246d741c3822e0c4c3b381c2854f024c00781890afa415c1a28d23198a2ed45dc82a718cd0d162148deb136d0a8600783031a4636641448c6684f301cc05d883f025212d20a9c39b058104a62158a871f6211343d8821f0f2e3c9c1cd8477093e0574751410f868a09e418c40bb9c5e01ce79b810f1c1e02ec0c48073021e3cdc0a981290c7a15f41c1863d0afa25f41508d1a870702f44de42a1836618f492387e31cb200fc28a83f30bf208e412b8a7f23ce0124025802501ce3092094c63d019e22441c140bb831201cc087863d1e6e054c92387eb1e3a0a8405d863d060a346c05e916704ae317c0948d94860b003c70140bb801e380c05d8d1a854301cc0c4810f1e6e054c15081890c7a491c3f3873d0fd63c743f283251e6e317c6ca804b048a082c885828b081e0eac23d42a1806a033c92b8f630c7a491c3f2832510021f8c007857d1bc60a841ca91891ab10a360078e1e821f0c14087809300e606240a98409001e18f423f828d1832347c01684170907140c860428d88fe18f4007846b051a318a235c02d084e105c5c692628813003c06791650c7a26c41248f631bd10e0e44783a91fca26c409e861509610c160398189060a054c087863d248e1f943e3800f0afa024c235803f19e206cc1c181611efe49b41ed844f08aa20b41ce84830852101493f90ab0811120e60a802d082e1a921c1c63d0706342c6098429082e2a22235c51507a618f492387e307e617e431e92470fc639642be8ea704ae479c53f804b08d6055c616446b98ae0e0e1248a74860b054c897810f80e6043c2358da91a1e31d2087c46b00e6062404981531e6e0c14087838309ae0c121c1c63d248e1f943e38383038a30c21c1c63d248e1f9419288010afa140c1ca410f8c7a491c3f287c7021e2b9a182c57d0c7a003c92387e5064a1f1c1828161070630cc676829d1ea50e0e31e82450b4643cc313853f14110c1631e92470fca1f1c192800f060a30cc676829d2476462469d43058c7a343c2d19123189d01ce79b80731c150436288810d0a1d01ce0398e2a85c705dc03c407380e602160498d2a80e70214039809302a60a36214815b035f06cc7bf83db08aa20b484d839d24fe17d20d6c4130542050c3e2828d01be3d9a042c073031211ac0a98c6f00960f4c548808504ae3a9c1ed85f9029639ec6b74085809600b42438e6505c62eb43a740738312024c23581531e6e021460b8cef0416091403980930a02135c6f74073812633bc2d18c17005a34742418413009a39e47fa83830f8a1f3c0d681af0fa21cfc8c2923300e613c41828eae810b11ac0a980851bde062479b80930976135e0b0819582ae0f24214844d0e46418417681948977055c26b8c351b2e34f48f18e590975135e0ab8161048a31bc87c820b20ba35848f1849d8e9e1dec3e384d6810b062479b815308d6127419c8093010a13da280c339023b024c042c429089a2f545ec803d02b6144424f84e309a20efc1e68f270b263e3c94e811d1c9602143358f9489ef14541e984f7186a365c0258413097639641f98e5d0c1a09e405444f7867213cc87c8c6e89e7318482e803d02b6103c275c5110a1e134453b810920f5127624e8da289af) (ReplayFast.packedGroup 6 0xae4179812482c3087c3cb8f2708ee3b74836413187963cba092c125206d04a604b8e810509049601b92dd033a41ea050c0a10055047656a8b1d172e2f245b08a0523ae2a1c0a086f50986103c6f78247060d028601b83d10142067421f850f0a2240dc25e81f4814300dc21f828904aa13aa04dcce1012900ae002802b1bc100ee0158005031200ec6e98187001e372c04d90d91f5a011c15e8fd90461026e6e9847f030e117c6e080a30136312482b82bd06f232a40a78f6f018e3d1c5998fd88137003c2288dca807b003c6e5403b831200140158f371ba637642be8ca916da2dc40c3845f1b8200ec6249057082e44746da90808077003c0948dca805700ec0028189005600f404d8471001e434c6e3409b88e200f42be8515014206a405e8db701361b6409e85451cfa1fa454e92ce814300f4092841b001e33f454e92cf0fc639648f182bb1a8d00ae08e8189000a00ec01e8187026205840508b591b7a058c2bb802b017a459c134817680572d640c3847502c621143368c4119f610a417585931af6080c0158de524c50286098803d030e028415e8dda8143059c6db8c4b02f210a40508ddb02c6376c5bd8475108905e66c3824f0b46073c6ed820308ea058c1504167881e105c9398c4682c30624002803b023a04c401e816702c2370a0bbc0bd10b245747864161807a04c4049816107a6145496787e50fc61f1c73c81c5182230bc1f98f5d036617e484d41679b8636dc0b086d90a0606aa0b0c417189504c601e81770262003c15e8dc6826300f420a817702c200f40988167001e4b3c62187e5005a2f3a0b3c09302ce00f20bbc03d02ee05e400790d11b8d05e60bb803d026210546db86d9007a00fc049800f0356310c67e84c3053a3d5c6a34177807a04c420a809302ee003c6be41779b6e093c2d18e790f8a39640078c4316b62d7467e804b148a3d548f38205041a05e40bb825c82cf003c62182d91af904c609881d518810476220803a807b43dc220803d02ce05846228dbb012633fc08e840f035e05846dd80930329059e6dd809319fe31141f5811d809600b408e87c51cf20f8c6bf84c302cd047672c9045212500f66db8dbb012633fc2208c4516c2061c0d6803d08ea058c422866d0aee3dfc6dd8d7f217a093c0e782030852164a01ec4411b76024c67f8db7035a31140258487005a373c0ad803d042a047413287c50ffe3d9c1f180df01ce35240e4853b11e1099672c84cb1cc908562078dbb0126056c0d7811c84030804793411d823a36ea0d6cc450096121c6dd8b61030e37141f581ad1b9e11d40b188450b0a085472c87d121e239747fe817908c5085633d802d0f8a39e41f18d7f098600fc0da8366835b121c01685150db2056c01e81ad1a92460c26187cb07c609943e24125819e3ffc01a843706a901ce0078dcc807701cc00282bd1956085478f8005024a01cc1e481890076021c23f815d24b6068c82b80dd030631046de8d45005214542be903502820fc45e288b70e81085601d800503e604940c4803b00e6001479b8415012600c4098800f057a310c6e38b5b16ba33f477f86e1014904960398005024a061c15e8128824b06240028073007604940f9c00f1941049615e8f37001e00dc09292db0126030c2078dbd1b724b3c21987e51e7235ea092c1870252003c6dc821519f900ee0028073031200ec79b8ca3188a00a46dd809320ae33fc0258125057a373a092c1db1a9205348c9403b800a01cc0c48ca303e64a6465181f3024a061c01d4125994607cc6e28ae919fe0a0c0928d7e8507013c8a9802f0e82076c72c8d4921e205bc80a41f3857a07ca13cc44f08b23e1a0f9cdbb012633fc6e781f31b8a061c09441f38062013c0ed8d49202a05bc878874f018e454c58c8d7e80e700140c4807303e637547768278846311b426c841d09ca142414887ef01ba3d3c2c6823084f3003c76d8db884371ac42054217830e10e20f9ccab03e636dc0cd8f371b7907ce79b8dba810710fc3f7407380e600140c480831956003c23f809307a636dc0c38f4323d21d043a28e591d2207cc82b821b027a053c10b8279182233641c5916d0c1a2c7a13cc0bb1842105c91d90c31d1210a440c8a071375086e82b8f4323d2031c00780931db6310c7b78cfc83e7003c1ef8db703e6114410bccfd0176351a0f9c3df029e148492c84511f624724266850481070624049800519fe121c6518f4300e636dc8f480bb018e35240a78083188a415c7b740839b6e024c67f8ca3017635247a191e90e8a3a443a08b6107be061c0f9842d010610220f9c289042d03ae84691e880e700140c381891baa01cc09480ea83373d0c0cbc5150afa0c8a039c189000a375482b8073071a36dc7a191e90e8e031c73e87e5032e4b3c6ed4197882e126c6238515050501ce03984d3194901ce23f8db71e860e2c0398c4681d7003c6db832f1942371c01880ea80e71b641fd40059e6e00140398e12815f00a42bb84f480e701cc89a8073057a3cdc0028cbd00e60d3479b800505ea086c0c48279001e07cc31e847f015e04f415280950e923c740cb8e0322ce095c4d08be1050d065e0ce81971c060ca443340af801e055431e80af054e2694021832700c2459c714915d01c902be007815503e602bc1c98327096206340cd90368963010c714806110ce)))) (q (q (q (ReplayFast.packedGroup 6 0x19242149068806b1b642d190f3006a1f3422589c8806b4654879402f848e092466540179e6e00dc03a8645002e00d467d8dbb00ea18ec01c800f1b72016c7b190eb15da327c6df8d7b192a015401780b30ee100e600b80351b76370467d80691b6e003c6dc8f6321d6327c6df819b017601c201ac07505c200d40b3803d018600e400b800f00ee01546504077818600f401c800f002e26b40b280750c7601546be80771b95015621f8a8702ca01d4170851107921bdc13c805480ef094404c403d802e32ac01c8083018600e400b803d08be01dc674403d80ea18ec00780a11b0235f4875816d0079028603a863b001e05740508dd91b96044487581d70fc637741118d4c8143094405040c3802e328c01c80c3010635fa061c0171ba601de1288160807301d43228038807b0fdc6c14039819e030c00b8075007a32a403b8c91007203aa03bcc7d090218ec805403d802e36dc03b803902021174129803c80ef00c400b80750c7635e47c08076819f0ec4061801719561044067803908ba3732067c411081e01d431d8d7923d21d140638e910fca044428884c3019d04466ec8dcb248e43ac6ee40cfa1e6361a061c0171ba901f67c08d0680ef33a440c845e80df11fc0924059848e092c6fc405580aa0df202bc14f066a461c8394055a4d212f42f185d70e3a43ac26d81a3146a40bc1d3801504da126200bc3b100ae005c01bc05500e9005e00b8e0f002e32f400b803702ce01f403a8e13049618ec02c403780fa005c03a863b006e0c143d8845d0bc63654149857d085a49a42478e1080b3003c68a90eb03ae345c66e92471da63f6a00bc06f19a201d43228017010601bc64c805880df01bc00b815d006e01f403a82e1087e0f247d881a3150e1344061848c80df059c00b807d00ea0f24007815d006e0b8421f80831f62068c54384d100ee030c0374077879205740d1816f239204447d884d1087e2a1c041803705c201dc061ca350bd23b9c1d3871d1f661bc203bc481001e0ff42828003258e048a037cd2319da0ff4050401782ce00dc00b8fcf00fa01d4034800f00ee43b42f489af133a26cc08b868506263b3200bc017006e01f4146845d1962334402cd1e9099238d200bc43f006e01f403a82e10c76005c02d845d0f62075c87588151962080c2f185e91f6211343039269150e130c27184d10f2e19fc22d870b06661b4c84d823b0daa007c12b907b050e04f43ca81ef018e20046fb92790a8e145c646401780fa003c03a863b06c201dc00b834700b237e46578d530062300c5e2405980ea003c712800f0c76331c36c927900b201ba03bccdf1bf2092c657401780ea0b8403b81b3002d01de01b8149258e10fc275405980621cd478b83e10549005e01b8017051e01dc02c8421150e46fa03ec15300af01d417080359686015c06790ed043e10fc7b18035150e01f202ac055018600dc93b416b87c2448a0a9c15302cf191403a41539c1633347d884c302a6016c8758aed02cd054e7d884c302d6054c0bc85991da2405c963808304961d8a0bcc075087e472435982e1007208ac1a18aed00b22be48fd85d901060b1c6fd90af06a5054e7178da302a648220b5cfb109860a240b3ce2f0786130476885a31b3d05860ae80a0823b0e2420040f98c0a426a075c45d03e502868f487451d221d243bf8037103243cc20784c3041102662d180ea81072bb400c82be80eb026405080750c1620fc01b85691eca10fc54381670dc63b74160870d077e1c8203ac0750142047400790eb1b9901d679a8074800705047f78003053101d603a80a102ba0f240d18191031640c43d580f905861e5c21f859280eb3cdc03a811d010605846fc408380ea028408e816b001e020c8758cc48107091c041416b823a01d40b0c63d095e0a9a03ac0a1023a01d40b0800f21d60ec46f4416180ea047400780a121d605841d88e1c82c3028408e92c7001e01d487581610aae01a431e836102d63bac09f80c70fca46bc2c088110ec2045c4e2815f1c3d05ae1d88cc082c30ec46b1407580ea0284875843f02f101d60508f650ad214bc9638037210e33c421f8fb1150e138c0b38f8f0b263a8c0708b2500ea1e5c1198477003e0da411d4123801e359a08ec0990142058408e81230a5e146c58d8f92824709546518dcf1bde048c5b08b77006e4b1c2b48d490a2e3ec48068167098635fc36a816a823b04746664167887e1c8c1cd8797068504760b080a1023a04f40b3851b1f25059e08e80a102a738ac0a08166823b0584050811d0a3620e208ec11d04aa058208ecdef048e058485c80a10ad24b1c0b08167023a382c01880970e8e39f45ea8e2b0a2e10fc7d884c30a8e211c36a8152824705040914167a58e35ba0b0c16102ce0ec46e74167999a0584717824b02cd05e6576822b0c6d059e7178e2b1f5a382c8f487451d223ec426190f31da20d246d141619baa05840ae8ccd1bde058409e80a1048e38bc36c92c7012a35bc3a385171cfa06f20b0c1611baa333405083c9034606440c5816f2062394c875908702ce092c1218cf11b42089c7ae41679ade050470d809b1a5505860b08dd482a716640a94161999a37bc0a282470142155c03489fd13862cb42c140f9859e03e2092c4811a650286050842b00b600ac543850f089a144412a8aed09f21ec440a84e302c2) (ReplayFast.packedGroup 6 0xdc0b48dd708fe2d945b1803b0026105c24a80b501263404080842708f60a042cc8203170a3602088c169007600dc00980b507be00f40168417092a04440b68d4f2306130c07e90c082db0a746ef4169806e051e00792971b99044624a8fc4816b414c01d40a5816a0cac8de403d892a120423f8146807700ec12a8013006e0294007802d082e00f46528ca1194e4b3c3f287c70a060f8a072c0431d56482c16380e4807b00dc6db8013007600f4052800f030e04445b38dc702d204f409f8d4b0306039c0d183b9036e3c9a0b4c00f1b8e105c0b3c5030f8504460078417028a45fc3e180c709861f9496791051b91029601d8255007a003c01b8111014a439c6e34111801e439c65040a5802600dc6db8145082e1f0c261800f0f1a373201ec495007600dc00980dd04aa00f4075800f082e36dc08880a519422d745ad8dc9065e4202088cd0118fa340c0a28220814b36dc20b811100a602940a2917f018e3b0c3f292cf16d10296029804b1b6e00b40c38b6716ca375c0b28d4b09720294210818105fa084a0b2c175027e428a088c417194a329c2be8111223a32140b0c16f097100f600792971b8e328467e8b5d16b63b0c96390351a8d00ee01b8013092a415c01e8495007618ec0b084950126105c1ef8db702ca3764654845f16e22db46ee81452101059620b81650902012c0c9915508f6128421381e9061e1f8c2d182111cb21e24743872f15f905966db8d0118fa066c681403d8026125401b9057007a05861e4925a807b00dc24a801307be4b1c01e8dd91952117c5b88b6d053e353201ec013006e36dc24a8fc516ea2de46558ec304a647a201bc03d017e00da050c64d0de6172431a86d1140a152c2c78168806f00dc89c80a0816f105c0ef40a1807a028406482630ca60aa40b0818d08b602da0b0c263079e194c15487210cb640bc65f40a18026058400780a11c490586873803c82a718141ac403d806e44d4009841700f6003c6638edb006d00e632492d0806f4be401b803d06ca00e204cc18f013100e60078fd31c4900de009841700f62a4c01e80131906335401c8c9d001e00dc663403999a2003c6638add0071048e0168417218203b6261878c807b004c01e80a185ba123201ec01305ba00f4016841719a208942148fa90b323bfc9698cd2807b004c16e848d002600f416e802d082e334464e85a31dfe1ff201ec01305ba334456c8add1906327401cc1bf252e334a009c0130072370a00ac01522e100e601c8013001e085c6e64039802600f46ed40138072004c62f4039807a004c01c8eed0141038e06480e31d4902860078c628073004c01e821718e9004e009803900af43dc1824039802600f423891351c1d004e009803900ad01c623984910a361be202bc187007a004c7078cbd22722ea40078e031a36384c0388d9500ae02846f340579752003c70192971c2202ec02b8d5e80e3346c2408070814310a419686fb0141015e290814f24b2015a050c1650dd63b5c5c4405783661d7c0a786fb01da1b2411c805704be19fc16482fe80e313748eb815f226e3c94917804b001e06ec4d3816f014e1d3c063854d157638046fc9249085206e43754013807a048c7e98012802b139427c85bd1f1d004e01e818700e2054c1468013001e3492009c015014200a402584810a363a7409e8ee921461d040b78e5922523a2412b84d908da4b8c76284350025028600780a0802b003c24680151f92366a00ac00f178611b42a687411cb23a2412b8ec5086a136497180138b7a0fb40098015174612643658a4e82a73cc40384125891e107c202841f08da123c1c3835d07da299c00983af1f8501c601e807102473bb41464071807a061c038812280ef11b42738ec50c3e154a038c187087234bc03b8cd11c663f246d4854d0e8239648f180711ae501de30580768247048c21c8124826f1acc10d4125967e38d2091c439200601de20f8076822f16e4858841d08de2a942f786b10ba6137a01ecf37007a370a088c34123c5040624a80fd8c7600aa075c4811a0d033e6158c77187615f454a87471cfa433439440c38a2a43342a240b3801e31a2000c48118ee000461540b1889202c48be405580aa31da000d21302ea1d043ff800301220cdc000834b020902c622c840480e3194c1e28b03055240c403840a1a006331204cc2631356006c058403d9e6e00f2038c6e700e1020e2be8515038d01de5818653079e1c843638ea30a2101c609b8e6d08a6004c7f8405b8406417a01ec03d00b603440388e1301fa3d22038c0d100e2357c03a8de7049e050c0ad89a280eb03445aa407181a2052c8b9405b807a3f846ca403d997a00f462f4055a19a0fc201ec02900aa00f40c3803900b6346c6f3848100960514851816f028a003c70184290c9200a41e78b030e421b5437683f11c223fac76c85d30d99016e6ca852f092a11e4007852f1752380c6f38e13049a065c708848f06ba194c1e787210e461c34214844d063e1bfa02acc5f001e380c01c8029007a061c02a8ba91a36012c32483ef1abe40d40ed87411c22396474482570b86006c87240559c262ea468d8d950902012c2a683c50e82396474480a70ca6095c0b783c7089a1c8410e870d202a0c5201ecf0f197a010c1128727001e380c6f38e1304a6065c94b8e108073003c7e98e02806f)) (q (ReplayFast.packedGroup 6 0x27e0818add1d7d02160258481005a105c04f82ae807b00dc0198023007a18f404284170c7a120401683571a1e003c6cd846b091902162408122807b003c94b8e24803f057c75484dd06e6010c07b81a110c2007c1cc810a8067008c20b802d006e00cc01e863d092a09bc049800f1a4a01bc241403d8046125401b826f0126003c94b8d248067008c24a803704de0d12002c26f092a18ec0024023806602cc82980330c1620fc56380230746008c0198c0b0002315c12391e90e8200f460f929718f2484c3328c2c807b008c305803b907e0d7c11684290076480a011c255092a00cc63a800104de008c06e929718f215f401e402380660fd4305883f0162103c0118084816300040198c0b18ea315c93c80c70fca091c96791c701da31e2052c60501490286302801b00ca08f484c85c2810b480c7a7803b89fe10342eb8645154100ce829803b00661232029cb0f1d560d6c1ce9066807700ec029407188d636a2029d053006600dc1dd8c8280771034305883f089a10a411692030bae174c01d4033806e01c40198053001e09bc04282470486027c6858ced013306cc07c8f5c810b003c7a38d2517823b0a019c03300e212540428447016902161af803380e200dc00784171c3e00cc12382431bda366c58c8e631be2359a019c417187e16642a1803280e707c405c4033806e01c40078e1f082e3d1c06387e5259e388c08a8c3f0b3210940168ded028a4b1c6b385170066366c0218b0f1d563cbc90581b7073a474a019d0651caa00ca038c07300e24a5c03780b480e301cc01b860b107e10342488085048e090c038809908fe02d204ccdf71b5a047c1ad832d03c5021603984170c1620fc1d68c3e80e700dc1378073010a091c1218099013f00b420b8481013e473423d87e304e24bfa04fc27504fe2aa4726409999ee0f2c2014085882e165203acf8102e63a22039c25521ce0184248840d006e105c11684290bae480c27f80730b62021404c80751be5026623f860b107e15f41fc82470486363c13591be810b37dc03ac2470b2901ce20b866702cd00ce1238ee90e82395c3a4877f04164194094800b0012072c19d812c800300040398075006600040398037002609540078c0105ba319a01cc481007100ce000807300ea00ca01cc47f183500ce0008073006e004c0198039081e02c201cd141007100ce000807300661bdc581403380e63f4c000803700260214019809905ba3c3c5fd40999e1e30ea042c255000100ce0198c0b18ea30b40a08f770e824a5c0b44023881e46a46344001800201cc7478013006e01cc0008023010a19941ef849501320b7476d8bfe81333b6c1814085947a00e2011c00100e63a3c0008073006e004c01191390109015609f8c2c804701cc01b801300aa00040398037030e008c04f8c088047004c01b80730002008c04c8ea505aa30ac63b829b18390266009803700e600040118099082202846158c6718ee30ec09f8aa71fa61d0442d8c1c814300040398187013f11cc0504099813244e4604409981323a9403d4099820e115a011d2c7000201cc747801300e6008c01b805585ba302a011c00100e63a3c03980370026061c0118c0904ce338c04c807a804700dc0c380010e5a008c30284730a36057c0e884e91ed61354374819e8047003c558400180e64be40118073006e004c04f8085000202dc605803105ba051402a40b7892a4a04061800f016d030e16e807b244a0c0a042ca5917f90006009803700e6008c04f80850186302c16e876300023072061c03700e6028c0628013006e01cc011809f010a0b743b18037002601cc16e8abf030e038c067409f980a0b746394085892a027c92e8084813f12540648085801e021401c4099892a021604282dd252e3002042d297060500e603d8c0a804701cc04f8073010a026401b8013030e01cc0428023081e2a1c1e7864d0546069c130818b0071008e0118149224102661e7864d073d008e011836501d5008e04c8f65153e0f3c32680232242069c8ed8191031618142db9007223e097c0dc91d30cfe138c9074099813201ea042c0c300e6021432483cf16060aa43909033066216da061d2c7010902de9128c00810b00dc616803700e6032405b8085022230145fb8c070afa216c3ff80c2822300dc042801300e6032405b80eb22fe1d04088814682d3307c42d8c78828f31c442d8c188223103c08840eb81d6021403d8c0517ee0cfc60340b7801e00dc05b9297184d02de01b8085002601cc05b840f001e4a5c6008c630223192428b8511098604068bf87471cfa405c816854681d701ec5fc40b7801e032494b807b18010216614814102862ff203ec27d0b460212039c037189500f64cf81c3137d00ee27c85110c8a3c9c271822f0e4500de01b8495002602dc049803b005a105c1ef818700fa058c0a3803d005618ec86084a1084e130c3f1859902b245bc2a78e590dde03ac2bd8fb300e503ae5778b6b23c62c5a03ec03b006e125400980b7005a105c1ef8169007a00ac31d90c10986479431d8495012600b420b83df01d632ac250807d0fc61f9c0808f4303ba396439e87ed16e24632080cc7d1e86117a05bc64500761bcc2398187016e281426d84cd20fa18d205bc03b0de6061c1cb9223140a2ef205ac15f005a105c37980b70a9e18ec887403b8222) (ReplayFast.packedGroup 6 0x44606d91208217103c31d84aa820f149c0a9402f886216e451d4001800200ba07cc001025503de00082ac81db00045eb40eb800238ba074c0011bdd03960008ad281c7000466640cf80022f2a062c00117a9030e0008bd8816f00045e640b58002190a059c0010b0502c60008dd2815f000420c40a18002375204fc0011b9d02560008bc6810f0004713408580023822041c0011c0901de0008e0a80eb00047164071800231ba037c0011c5501860008dd080af00046b74041800235a201ec0011a9100e60008e1a806f00045d540338002367a015c0011afd009e0008c96804b00046d140158002328a009c0011a55003e11e901f0049001e0f687588003000424a80059f5e005a000c001000a005462f4005802a02cc002801515863cc463c857d087231d2002c015000a001c23f8639244e31e2003c00f000b0004009802b000a092c00a863d00661f940638325012a009c60f8481002a001400080130c7a00cc12580870fca031c7358007183e217c12b808d067a00da013c13d0896144c311853700ee31d2007c00100260014015824b235e1f94063809514ba009c31e8a5f001e00545638c69158630f403081b301d202ac02a8c56805700ac00a80b2805700ac798803d0082436400a803918ea00542be8c788073005401c885118ea00540388c56807b0054605402b802a489c0378c0a80471a6c5924015807a43dc0418075007e005403a802b00ae43dc042804b0376001400080130c7a008c3f18e59062a479c0a5825707b901d621490f70056015c04f927300ea001400080130c7a012c6ca824504161e4c5498ba7004609643f587e30fce3c7472c873d0516467c17181cc813f00ac87b80858002346a015d0f70056020e0008304805708b42eb80010026003c87b815500ae0014137860b092a00ac170815b02ed01d60008e1080df10d472380050002004c137860b092a08b42ed802a80af4a5c037800f198e000402b4071800a0004009863d235e1f94400832506ed01be046803d9e6e00040078e03000232f4002800100261254137807101ba00f403a80010026001431e8e5f018e1f943a08e591a362e945d4806f00460c547438e89029e14840b78257034a496410040759cbe1d0472c8d1b09023a1c74484fb02de095c7838ea680e3000465e80050002004c72f80c70fca092c31e90e700463c6c057403d8002003c7018001002600141378495007a03746ca8cbd0c7a397c3a487411e3a396493883ab1a3612049328e86807b00046ca8001197a000400980050c7a397c72480c704ae1f9484880230aee397c06387e50c7a3c6c2504005800a01c201dc0bd224d00165e98001001e001470140098a4e0d62002c009000a31ea01bc0010026307c60582931879002641f8005007a0022019c4a30902307a004c00118bd001600290f7001100560b18a42801300047099053000b0004009826f092a002405180dd002a384c66a84a900663cc471a80050052120401b84a3178a1f8c09e81411cb23a2412b92671aed00de2be8e368067335441f80591e8e031c3f28f310872001471a92471c6d005641f803d0066005465e8605076a00a413780a30142012c2148137014a384470781db1abd005613780a3002900ce0198cbd0052012c2408de71c22091c0b28f471abe1d0472c81611d0d00ce65e872d0052383c6f39279048e1d043a28e590e7a4b8403a40099e6e002412a80011c25008e78d80330945005605090e480130004009883f0012008c01d918b000a00dc20780150872346200ad20309221034000883f1c260dd400a403784de384c01b92f3083e32047ec8c9b1e9e29b410585e3147100ee004803b000244ac68d4023801220fc092872d00450026004807180023cdc70940378052016427a4009801220fc01b803d8c8a045a01bc001197a00dc000801304de00a40388f47012240841238a0b0b7600f468440718052000420780c70fca346c5d48e111c1e379c7a792030a2a15f4923814509fe175c403863b1f7500de85b8001002632f41378029006e408412385bb1a122e0c01ec06101c900de78d8efb00670e947074009907e00248738d34804700048738d188013123c0048b0d083e16e48588525080a48da004c00121ce346a000c023001200dc0b18577001211d4000803315ce3dfc61e4037806600dc00080230012120460580310aee0d5a004c03318ea000403880230c7a00dc01e808900660f4c63c857d0752491c2fc87e510020c940418009185a055c62b816b0729002692387e31cb21f943b5803701120f4c1d485f90a2a05d453f904504ae0024794812e8107008c31e803704de00f4051803315ce30f401f81b321363d740f0812718ad01c6019800f252e31a2011c033004631ea01ec037090200cc01180b318f6302c63a8001006229742be929718f100de0118033092a00041378093183d00ce01b803313ea48ec2618023007a001423d820b00e2020c0ac8481082e12843f18e5908d60e0c6d6408380e200dc0198481082e008c01e800509421f8c72c8e8702de0214007826f092a415c1dd8cc323c606840a78c8880e300dc0198023007a120420b800509421f8c72c8e870096479c12d847b041e081c10581930fda021404f8481082e12843f18e591d0e012c8f381930fda01c4081841702321d74947808317d5))) (q (q (ReplayFast.packedGroup 6 0x28202cc053252e000a02ac00b00ee014c038800d01da000c9638057003a4a5c01c400b80a6000c0388029001a03b42ab84e1016e4144963848500de002c7bb80c71ef2007a029cfaf028d012628a86d9026d00ae0a6914d14e60cac91a90a1024a11847c78139059a0c2200fc02900961cec3a7907480073cdc001802b003e01bc7078be31c6601246f98053029201540b78fa1088611646ed82471e8e1d2405d877f1b5203646d88e3480ab37cc243806f00961dbc0888dda80a7121c6b9866702ea46b2024c06f011a028c59e8ddb009235cc0ba80670256090c04c8da8809301bc59e8ddb17ca2f8c046832b014a07e409580a6803f3cdc051803500ee1374046815f003e48bc7e380dd05ba03ac37e8053011500d626e87c880573cdc0018029006a01d403b8ead00ae05240158049014219241e7849e809300a475680570186031404680a304de03740248039097205bc0c0818500ce0bf412180248093413c0478024805703ac16e80a101fa00ac01c8413029d00d679b8003005200d4024848700aa01e41e980591aee0b746a7923104961d243a0874706a210ec3bf8a371cfa095c2fc80fb02ba3a9c06c8d4281f714542978d570cce1b647ad405980063cdc01a804900aa01e4014805901f645fc0a280ff05ba454c9188d8681ff36bc6fc9275167a378207dc7411cb23d540b78fa108a618ca06cc24b027d01660018f37006a012402a80790086052458c8e9301763d1c8bf8059028a29646db40bb81ce05248dc82c701f6108402187410e8a39647488f551ece05bc2078e99150e04b430981b52156043203cc0290a2a384c6af80791b2a010c58c8f571bce130c0a28b3880f30524025854d0e921d0478e8e591eaa05bc74c8443034611642298dc307564194085927080ab21740018049090e00d479b80551c06359c23e814900f2366c21d8fdd220e373422c82431d32029e0b7806680f305240518043057e3d5c6f684c3028a405c8d6859902de110c09840558006012c0248487006a14bc79b800d00aa01e420980a7164e420409e86671cc604d482f40a78826028c04782f7001a2de48408b190529023e209804304de04a203ccd5f025e2c646e190091bce091c1a84055809614bc02a8ba9174a357c6ca81490842039c7ee8dc320ca49d420787411cb241cc05291071eaa1c3c6f3845902de051403c4055814601546a1904f05ee353a02ac413001a028c02a8b53029242040a28d8f167a036202ad04b1eaa05bc0a4843b1d3211648834049806a3cdc00180a31aea38440248dad00aa38dc42e8e23209e0bdc6ef405580aa4b34904405580962fa45f6852f027a05146fb8fdd1bbe419493a820b04861d243a2877f1d2202947ba90f31c6d012601a8d7501ce01240a282bf1bed012602481271c6d01260018f371c2245fc3a28e910e8239643a48f0b0876010c01a8d7501ce2fa40148055213a0f9c20984c31c46046c5f38489036237dc190804904a6189422285f91c9a095c867405580063cdc708917f0e8a1cf401a8d7500961664960917f0e8e39f402180e717d22fb420983e11c4606c402485470a26045a024c6d9163237da01acf3700060034014804b03b605047bb851717d62fa470887450e8e3a4473e843b003a388c24487c9098606642a385990daa217471b85a31b5a194435c839b04520864190401d80523ddc3a2873d0e8239642428fab011e3d32005c49700ad000e0018c7b001601c47718ac7158600740528c56803b01c47718c75092e317c0188469028a02443a08e5910ba31a4878816f0c663e82005c071092e317c0188c79000631ec0518c2d1d5a31d400f876d01b6315c62580550561000e63c8071090e125c62f83d30062002c61681750176315c16e8c4b2462092c3a080031cb20b7c63a908f0bf23c94917825706de08ea005c0711dc631d424b8c5f0062121c16e8149189648c412587490e821e8c72c800b18d243c418c816f04ae01b40fc81a3003a0c741d58c57028a0d8a005c071092e317c01882dd189648c43a08e590e921dfc2108ee318ea039c5638ac30846002c0538e6502de095c00e83b90a22315c17e84c3028a00d461e400b80e2108c244849718be0b74625824b084205240188ac71586002c024840709fe0bf461e91510b46074c26180fe824f11a409340cf8bf617f48a540b780723cc403a4079826627a200ec32b05a20072036c6d50db2315c034c65114c9005e00b807080c3038c6b68076806701b403c828a805701a40469057097205bc0c2818100563d1c03387490e8202dc03080cf1e16396417e80fd1d0e00cc22286208057092c1288f43163200aa0a7c04f090a00c41e98089049648c48e3872b06321d04348859b04b21f440f3837f23ee155425b8edf06f62084791875b0d7e1f720a3c43d002d04fe8a8881904163dd203dc2dd060601ea09bd2cd0a8d0416282810924d5037e025882d063a270408280df02860afc07441358b32080c054413394ee04d2097c149022104b655182b50265016e0ad802d0d4a1f3c39f805b238104ae71a824b19a10366302832b01b207dc256400f9cae003a094c03101463aac09882570b323bbc83841278c8e16ec25f40098c0a0d74004817a80f3040c03c4035849e00d2092c52907b1048e29183bc823f2c4c0ff4105890e041208bc14907d1) (ReplayFast.packedGroup 6 0x11489380cb210e00ec24985730a4a144c2299199001a038c261807101f2124c01e800900da415c041403d805203a412380970e8e39f42a386d902f6415c0368084802b063c8899281008a449c065908700e200ec26184930ae6144c2299199002a027c01e8029028202443a38e7d0a8e003407486d9001202c2022c18f092615cc2ba870d0a4a3c1c8cc91291d4e017c00d8011015a08f480382b524da29a2005c0a7008a2ddc09d800b0101029e1708d390876032c259403fa52e00fa037c831258900ae3258127087610f4244851109a2143c015921a80db1704023902480d30bc41778f7080cf191439040638926048202dc497009d008e7c28012800705040a2845301b6035c011800300de45f4031402384963d0c8be80748007036c0a2813d016e129c2298f470e921dfc0338db70006008c05380e701b21444839805b09a2138c33f81170b5e175430340679e8e1d243bf8141027a1154578806d00ce01d406c80691d4e3d740d981c1214e1d2a05bc465009d00de20680368157138403b40a98672077412080148007000c0be40a780062bd2052c0031839028e0018c1e8137000c0bf40998006348a047c0031a3102360018d048117000c608408980062bba040c00315ed01f60018d2480f7000c68940798006339a03ac00319b101be0018c0c80db000c57140698006335a033c00315c901960018ce880c7000c609405b800633aa02cc0031905015e0018d3280ab000c6834053800634ba028c0031a15013e0018d1a8097000c67d403f800634c201ac00319f900c60018d34805f000c67a4027800633b2011c00315e5008612380268027000c009401d817e038a00cc019002203d200bc5bb03c900360c791a680170334916400380063e1400580038006038c01a800c801744d4005806e801b002c0018cd0801700347c2800a801b002c21e801d00160084011848900062b6c017800d002d00be17882fb00c60ba2011c0650bae08da00bc0230006002c01084230912101400b8adb0ca23e7c7938723065240dc22a872107423cb417690608043002c21d80031816012c01f85cd001600b4018848508260adc3e987d1005e1f1c10189fb0041012e0018017197900fe0018c0b007e000c8ea8031082617bc09a85f4807f194400540318006331a017c739005a4702015c10503b1008e0058003004632f4006801d0b8e10bc0a38adf15b611a4325885d005e16e455284cf09be17bc35c81090baa08d2011c003001a334c243801d1956051c605800b005a00ac01886d5004621746638413007e327410584a51cd100fe093800a8063000c0058031193a10ec32385bb0782441a018c003003a32ac0a38c0b0096002c105843b0c8e21748838cc70782104c2cc80a88057012c00187ff1006396439e8e6504ae3aac64e8e6910ba331a011c003001a334c28a8487003a32ac0a38c0b001615142a084c30046327421d885d0a16331c2768e69082615fa011c043165e3d5c6598143191d00767ee800a802f125c005c01701d6002c00e8056802f005c00580570006038c0ab80e90db2182c00692f901fa008c8cb8076804700948c4807c802f002c02b800301c6005c29c813d0006038c01f800b00ae028c0d98f7f07b61154853826d03f602aa00bc0170016015c00190c501c5005e00b800301c60344305800b00ae030c062800301c614bc05180a1029600ac0d98f7f01d2115436c8249105a426c50080231ec1005e00180e30016015c0758151212d002e018800301c6002c0ad8fe100ea005c1eb80de8063000c0718031001a01d40ba84870006038c012804f01d64be400180e302b6028400b824520ba3a1c105849c809f000c019d05301c500c687b80768043104c1f2401d93e60072006c003001a002c071401d8006038a005c00d00164be4050400ba52e00341378147001601c401c92c702b6104c00e802520ba3c4c075401d80ae056c06a805b01d603a412481430db206cc7bf8a0108aa0382006c01d000600341628cd4801b00c47ee8003195610ec0069297198d00360018add001a002c01683d3090a104c9638c8f00661f4c3eb87c706d61cfc3aa83e507c617f42fd8fab23823a1c2cf84c50206081c10780208067002c7e68f3c8063000c21e8c0a80173cdc005401d8876034a005c00300ee3e1465e4003801a014c001800b0916155c044801d158a125c2e292c718be31d461683d30062014428b803318963ddc3a087471cb21f4473e82c5252e31ec634806d090a013c72e90f10a8e1d6c12c8171098a131c2fe85fb019e0472019c64f0225007600e800b00a6000c1628fdd0052012c0068089092e17149638e131b862e9c7078d5f1cbe092c94b81410a2e1d243a087450e8e380c04d8f1d1cb21cf473e83d5090a39343ad825704b217e402a803304163a9c6ca40558c1e04da00ec0590039007e0e0848b0ca24854229927d0e963d7200ec00b1fba002c0298003058a007c00580530006007470f8dcd1c4a01549638e5f0986359c3a38517028239f42a386d50db201a46f6401d801a014c0018557258e01e40338e3501022fcc00e4079801a376c5bc801d1a9d019e209814f0496043a02ac7c90015007e00580530b8a000a005c0530006028c03880ed001a002c03b805500de137428d805900721214209801f2446031c03d80eb1cbe)) (q (ReplayFast.packedGroup 6 0x6e79b801b00660024042401b8c16002400d4003806e000a00bc0170005006e030800280333bcc0014015a406000a004c0030012024a009c22d0005004600480a0801f032c00140099fba0022006c0f7010e14640204009800600241b280ea8013002416e800b9e6e01da004c0090caa000c00480cd1f49002600e8003800610f400940038006008c02c40038026016c009800300aa001c004803105ee217403e400980aa002416e804e8013125c00940038006000402b4003800e002c0188e5f0e8e39f4006807b002600241e4846700a610ec96c865100061c8c36a806e801b091c0098497009e47a43a38e7d0002015c00580310012119c02981450091002e009846900130024018800104de00ac7cf4009800e397c3a28e910052125c02786510f9201fc2618fe700f9001e051807101964b62000c001058a0032000c0090002004400392970069001e000800d000e3e1402c400780120044000800d087a022c79b804b082600240088001011a001c0068f3700964b1c03a800b04a201940d98f43028210f4045802d0a2e02240c38f65201e05741658043165e1a7435280191f1e003c3e2400b82824b341834009a58e00240008078801300540108001001a3e1402c80091cbe1d1c73e87451d2200a400381410a2e002c94b843b150e1f2426192091fce151c01386d9003e014200ac0010036028a004c001001a3cdc2ab808f002a0024209803a802b000479b808f000e00347c28059028200f4261800922fe1d043a287d10e7a3a4401781bb00023cdc0478007001a3e1402c929708760264285804d09da0052017c0011e6e023c0068f8500b200bc8279297013100f60478f850f86016201dc03f0131008679b8001009d006e21e800c80233f74006c0010025001e00080130b8a001a004c43d0149001e0298001800e002c0004007818a0006008800d0012063c89490870926155c27e92810036141c000803b000e1a9c429884d10aa1f6c3cc88130166289c4e780210c8a024c057806b141e0bb42f48a2b008a288c01e8317143638ec50a403d80e60bfa010c0110036063c00085570926421c8948009001a13f494085070076001c3538855102602cc4e78a2710ae1cc442987db0042024c057806b141e0bb401e8045879a27bc05c403d831e29c451187210e461c24580833906e20ecc1c08a1e804300042ab8493031e421c8948009001a004427e92810076001c3538855102602cc5168853107a48ac05e860b04aa02d407480211429001e2ab8493031e421c8948009001a004427e928109f6006c2838001007628bc4e980b31022205c3cd87d90e62001c7938a71144a00f411a8317143a0114391804701d20d3c50c404786720dc41d98381144101162f48a311c76286201eca291d622844322806b012602ba01dc301007602cc408884f007a274c003830f06163c9c11a8a50807b0c44874917b0d6a0c4c18689d10d06271c4e589cd05a6275201dc9cf062628ba000c18f2252124c00884fd0aae000418082d705b6026c3bc8817016600ec1df8f4a807700ec542831313bd00ee185830d13cd00060c791290926004491580bd09fa4a0400680090aae0004353885510ae1cbc4098731016600f457e89df070a457c1db89d9004302a40104001831e44a4249801109fa155c000803b007a2a1201dc9e702060e1404d87750ec20462000c18f2252124c00884fd000e3c9c000400785de0be47a540018aae02cc407877310221d84000809b070a04644f04001803629c42ab80b3102e1cc4003818f2252124c91580bd02460034172810313c227748af83b7015a000432280670e460b9c07780f11f21000600089da800f063c8948011003613f428392810012421c2ab8257071e456402f8f27000e0b6c081803b0d4e279c4f080b3102e1cc41db827313b500ee1c7885510ae204c39880b313be0edc13989d8800f0e3c01d87750ef21ddc4278785102e1efc0598007008a4a9c0f489e7150a2a2c13b836c800f213c17691d3046a0c043538a7b150a0aac00383b7151a09ec2f18a8e800f1aac003404594ae0a5c4eb403b871e026a00dcd6b2502004427e800d031e44a424980770126006c2b6803d00cd006e302864504aa004427e8123031e44a4249901d24fa1c247a582ef07221bb433f81b91f420382008d0e7008a00340c791290aea1c3424980b90a1e0f3453891590a1a006c00885730a46149422992811e0e43d401d80470bca17b42cb82e70e4501160c78575092615cc2918009210e01144f7850d0a1e17942f685eb0e46181c1734045831e44a424985730a46149400692810a1a3cdc271867f008a181c01dcedd007501160c78493225215d438681150a1a01140fe8a71008f03cc18d400d831e44a424980cb245500260c7912909260024065800b24550026004800c808b0efc1e681fd017100f61df83cd1e950026023803d001213ec28385c1008a0ae433e82e1013a17ba022c18f00da2e64384849308a649f42e0803d001213f402384bd22521d2c08f403d8af20036940800d0077024c03b400d801a063c8948d7100ba3aac7a280ad00d10056016841307fe03041f183e503d64672006d127019201dc049818f002a2e64384800d031e00542298fa0802b449c06480770126124c0318107001b4bd40bd40098a1a00540c791132502) (q (ReplayFast.packedGroup 2 0x39400c8f25220a09540068095098603e4080400ba16e01da003cf27047e1c8a002c00b00120014008804323ae2c2400b4005802200041fa8447000a001c209802d009a130c1f187c50fa20adc00485cd000a001c01683e30f9e1cfc00280070b76191483785f08023004479b807700360014003904f0049) (ReplayFast.packedGroup 1 0x1001e4b62000c001000a00e2000c0070852005427f84f90026174c2eb8005000619140004007a20a00240554001800e002c00090530566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31298 : (runProg 6 (evenMask 217) (s31298,get4 s31298 0) p31298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h55 h74 h80 h85 h86 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u76 := (R u108 (R u80 (R u74 Z604 74) 80) 108)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R Z5100 u86 86),Z985,Z985⟩,⟨Z1791,Z6722,Z1791,Z1791⟩,⟨(R u101 Z2732 101),Z7738,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4008 u8 8),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1216,(R Z5710 u112 112),Z1216,Z1216⟩,⟨(R u37 Z1962 37),Z6898,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2946⟩,⟨⟨(R u27 Z515 27),(R Z4328 u86 86),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1394,Z6138,Z1394,Z1394⟩,⟨Z2207,Z7112,Z2207,Z2207⟩,Z3211⟩,⟨⟨(R u80 Z751 80),(R (R Z4664 u112 112) u124 124),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1554 27),Z6495,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7506,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1026,(R Z5255 u124 124),Z1026,Z1026⟩,⟨Z1848,Z6767,Z1848,Z1848⟩,⟨(R Z2776 u38 38),Z7788,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z4096 u76 76) u112 112),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R Z1250 u86 86),Z5957,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6973,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z619,Z4416,Z619,Z619⟩,⟨Z1457,Z6270,Z1457,Z1457⟩,⟨(R u101 Z2311 101),Z7140,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R Z4747 u8 8) u76 76),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u91 Z1592 91),Z6560,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2559,Z7543,Z2559,Z2559⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R Z5349 u124 124),Z1106,Z1106⟩,⟨(R u37 Z1878 37),Z6819,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨Z383,Z4200,Z383,Z383⟩,⟨(R Z1330 u10 10),(R (R Z6021 u55 55) u119 119),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2112,Z7003,Z2112,Z2112⟩,(R u57 Z3112 57)⟩,⟨⟨Z680,Z4492,Z680,Z680⟩,⟨Z1504,Z6377,Z1504,Z1504⟩,⟨(R Z2350 u38 38),Z7317,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3372⟩,⟨⟨Z890,(R Z4899 u8 8),Z890,Z890⟩,⟨(R u80 Z1644 80),(R (R Z6595 u55 55) u119 119),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2583 116),Z7649,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1176 85),(R Z5431 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1901 101),Z6848,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z417 1),Z4269,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1369 27),Z6105,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7060,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u80 Z711 80),Z4568,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1521,Z6464,Z1521,Z1521⟩,⟨Z2392,Z7362,Z2392,Z2392⟩,Z3434⟩,⟨⟨(R Z932 u86 86),(R (R Z5009 u76 76) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1726,(R (R Z6665 u55 55) u119 119),Z1726,Z1726⟩,⟨(R u116 Z2679 116),(R (R Z7685 u55 55) u119 119),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1000,(R Z5174 u112 112),Z1000,Z1000⟩,⟨Z1814,Z6728,Z1814,Z1814⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7745,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4024 u8 8) u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1225 u8 8),(R Z5770 u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1985 101),Z6923,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z531 27),(R Z4352 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z6149,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7118,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u80 Z755 80),Z4680,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1564 27),Z6522,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2493 57),Z7512,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1030 116),(R Z5274 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6773,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2781,Z7805,Z2781,Z2781⟩⟩,⟨⟨(R Z323 u8 8),(R Z4132 u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1254,Z5986,Z1254,Z1254⟩,⟨Z2056,Z6979,Z2056,Z2056⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z640,Z4436,Z640,Z640⟩,⟨Z1476,(R (R Z6288 u55 55) u119 119),Z1476,Z1476⟩,⟨(R u101 Z2320 101),Z7147,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3321⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R Z4800 u8 8) u86 86),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨Z1603,(R (R Z6564 u55 55) u119 119),Z1603,Z1603⟩,⟨(R Z2565 u52 52),(R (R Z7555 u55 55) u119 119),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1110,(R Z5356 u112 112),Z1110,Z1110⟩,⟨(R u37 Z1883 37),Z6826,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u80 Z387 80),Z4220,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1348,Z6046,Z1348,Z1348⟩,⟨(R Z2138 u44 44),Z7010,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4512,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1508,Z6389,Z1508,Z1508⟩,⟨Z2374,Z7335,Z2374,Z2374⟩,Z3378⟩,⟨⟨Z901,(R (R Z4922 u76 76) u86 86),Z901,Z901⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6608,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2587,Z7655,Z2587,Z2587⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u85 Z1186 85),(R (R Z5457 u86 86) u112 112),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1934 101),(R (R Z6854 u55 55) u119 119),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4288 u112 112),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1377 27),Z6114,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u74 Z2162 74),Z7083,(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3192⟩,⟨⟨(R u74 Z715 74),Z4588,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1527,Z6475,Z1527,Z1527⟩,⟨Z2404,Z7371,Z2404,Z2404⟩,Z3441⟩,⟨⟨(R u27 Z941 27),Z5065,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1752,(R (R Z6682 u55 55) u119 119),Z1752,Z1752⟩,⟨(R u116 Z2686 116),Z7699,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u52 52),(R Z5205 u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1819,Z6736,Z1819,Z1819⟩,⟨Z2757,(R (R Z7761 u55 55) u119 119),Z2757,Z2757⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4035 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1234,Z5882,Z1234,Z1234⟩,⟨(R u101 Z1997 101),Z6947,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z557 91),(R Z4368 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),(R (R Z6162 u55 55) u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R u108 (R Z2275 u76 76) 108) u112 112) u124 124),Z7125,(R (R (R u108 (R Z2275 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2275 u76 76) 108) u112 112) u124 124)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u80 Z760 80),(R Z4700 u124 124),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1571 27),Z6534,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),Z7522,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1034 116),(R Z5300 u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1856 116),Z6795,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2801 u86 86),Z7834,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z347 u69 69),Z4148,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5996,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2061 u112 112),Z6989,(R Z2061 u112 112),(R Z2061 u112 112)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z647,Z4456,Z647,Z647⟩,⟨(R u85 Z1487 85),Z6358,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2330,Z7164,Z2330,Z2330⟩,Z3339⟩,⟨⟨(R u65 Z859 65),(R (R Z4809 u8 8) u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1628 u64 64),Z6582,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2573,Z7633,Z2573,Z2573⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R Z5370 u124 124),Z1114,Z1114⟩,⟨(R u101 Z1890 101),Z6833,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u80 Z393 80),Z4240,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u74 Z1353 74),Z6063,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z7025 u55 55) u119 119),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z702 74),Z4532,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1512,(R (R Z6394 u55 55) u119 119),Z1512,Z1512⟩,⟨(R Z2379 u112 112),Z7343,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3385⟩,⟨⟨Z907,(R Z4931 u76 76),Z907,Z907⟩,⟨Z1659,Z6620,Z1659,Z1659⟩,⟨(R Z2618 u52 52),Z7662,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3976 u8 8) u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1202,(R Z5472 u86 86),Z1202,Z1202⟩,⟨(R u101 Z1938 101),Z6869,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z503 74),(R Z4301 u124 124),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1381 91),Z6125,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2188,Z7089,Z2188,Z2188⟩,(R u128 Z3197 128)⟩,⟨⟨Z735,Z4616,Z735,Z735⟩,⟨Z1536,Z6483,Z1536,Z1536⟩,⟨(R Z2429 u112 112),Z7385,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3451⟩,⟨⟨(R u91 Z967 91),Z5076,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,(R (R Z6702 u55 55) u119 119),Z1762,Z1762⟩,⟨(R (R u116 Z2695 116) u124 124),Z7720,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1019 116),(R (R Z5219 u86 86) u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6742,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2766,Z7773,Z2766,Z2766⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4048 u8 8),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1246,Z5910,Z1246,Z1246⟩,⟨Z2017,Z6953,Z2017,Z2017⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4384,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z6249,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),Z7134,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u80 Z806 80),(R Z4724 u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1585 91),Z6548,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z7536,Z2541,Z2541⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z5317 u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u116 Z1860 116),Z6801,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2805 u86 86)⟩,⟨⟨(R Z352 u69 69),Z4168,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6000,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2070 57),Z6996,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4476,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,Z6366,Z1500,Z1500⟩,⟨Z2341,Z7309,Z2341,Z2341⟩,Z3351⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4864 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6591,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u116 Z2579 116),Z7643,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R Z5401 u112 112),Z1154,Z1154⟩,⟨(R u101 Z1895 101),Z6840,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z398,(R Z4256 u86 86),Z398,Z398⟩,⟨(R u27 Z1364 27),(R (R Z6093 u55 55) u119 119),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2154 108),Z7056,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3178⟩,⟨⟨Z706,Z4548,Z706,Z706⟩,⟨Z1517,Z6456,Z1517,Z1517⟩,⟨Z2383,Z7353,Z2383,Z2383⟩,Z3403⟩,⟨⟨Z918,(R (R (R Z4959 u76 76) u86 86) u112 112),Z918,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6624 u55 55) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2646 u119 119),Z7675,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3654⟩⟩,⟨⟨⟨Z186,(R (R Z3992 u8 8) u86 86),Z186,Z186⟩,⟨Z1208,Z5602,Z1208,Z1208⟩,⟨Z1957,(R (R Z6876 u55 55) u119 119),Z1957,Z1957⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R u74 Z508 74) u76 76),Z4312,(R (R u74 Z508 74) u76 76),(R (R u74 Z508 74) u76 76)⟩,⟨(R u91 Z1387 91),Z6133,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z7107,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3201⟩,⟨⟨Z744,(R Z4652 u112 112),Z744,Z744⟩,⟨Z1549,(R (R Z6487 u55 55) u119 119),Z1549,Z1549⟩,⟨(R Z2433 u112 112),Z7501,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3467⟩,⟨⟨(R u91 Z977 91),(R Z5089 u86 86),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1786,Z6715,Z1786,Z1786⟩,⟨Z2700,(R (R Z7730 u55 55) u119 119),Z2700,Z2700⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z5161,Z989,Z989⟩,⟨Z1799,Z6723,Z1799,Z1799⟩,⟨(R u101 Z2734 101),(R (R Z7739 u55 55) u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4012 u8 8),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1219,(R Z5734 u112 112),Z1219,Z1219⟩,⟨(R u37 Z1969 37),(R (R Z6899 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u27 Z518 27),(R Z4332 u86 86),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z6140,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2209,Z7113,Z2209,Z2209⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u80 Z752 80),(R Z4668 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1558 27),Z6496,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7507,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,(R Z5261 u112 112),Z1027,Z1027⟩,⟨(R u108 Z1849 108),Z6768,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2777 u38 38),(R (R Z7789 u55 55) u119 119),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z300,(R Z4108 u76 76),Z300,Z300⟩,⟨(R Z1251 u86 86),Z5973,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6974,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2998 u124 124)⟩,⟨⟨Z621,Z4424,Z621,Z621⟩,⟨(R Z1469 u21 21),(R (R Z6285 u55 55) u119 119),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2313 101),Z7142,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R Z4753 u8 8) u86 86),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u91 Z1596 91),(R (R Z6561 u55 55) u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2560,(R (R Z7544 u55 55) u119 119),Z2560,Z2560⟩,Z3577⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3835,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1107,Z5350,Z1107,Z1107⟩,⟨(R u37 Z1879 37),Z6820,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u80 Z384 80),Z4204,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1344,(R (R Z6022 u55 55) u119 119),Z1344,Z1344⟩,⟨Z2117,Z7004,Z2117,Z2117⟩,(R u57 Z3118 57)⟩,⟨⟨Z681,Z4500,Z681,Z681⟩,⟨Z1505,Z6378,Z1505,Z1505⟩,⟨(R Z2351 u38 38),(R (R Z7318 u55 55) u119 119),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3373⟩,⟨⟨Z894,(R (R Z4906 u76 76) u86 86),Z894,Z894⟩,⟨(R u128 Z1645 128),(R (R Z6596 u55 55) u119 119),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2584,(R (R Z7650 u55 55) u119 119),Z2584,Z2584⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1177 85),(R Z5441 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6850,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z429 u10 10),Z4271,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1371 27),Z6106,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7063,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u80 Z712 80),Z4576,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1524,Z6469,Z1524,Z1524⟩,⟨Z2395,Z7364,Z2395,Z2395⟩,Z3436⟩,⟨⟨Z933,(R (R Z5018 u76 76) u124 124),Z933,Z933⟩,⟨(R Z1734 u38 38),(R (R Z6666 u55 55) u119 119),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2680 116),Z7688,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1001,(R Z5177 u112 112),Z1001,Z1001⟩,⟨Z1815,(R (R Z6729 u55 55) u119 119),Z1815,Z1815⟩,⟨Z2753,(R (R Z7746 u55 55) u119 119),Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4028 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1227 u8 8),(R (R Z5771 u112 112) u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1986 101),Z6924,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z550 91),(R Z4356 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),Z6158,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 (R Z2271 u76 76) 108) u112 112),Z7119,(R (R u108 (R Z2271 u76 76) 108) u112 112),(R (R u108 (R Z2271 u76 76) 108) u112 112)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u80 Z757 80),(R Z4684 u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1565 27),Z6523,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2499 57),Z7516,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1031 116),(R Z5292 u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z1853 108),Z6776,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2784,(R (R Z7806 u55 55) u119 119),Z2784,Z2784⟩⟩,⟨⟨(R Z324 u8 8),Z4136,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5988,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2058 u112 112),(R (R Z6980 u55 55) u119 119),(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z642,(R Z4444 u112 112),Z642,Z642⟩,⟨(R u85 Z1481 85),Z6353,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2322 101),(R (R Z7150 u55 55) u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3322⟩,⟨⟨Z830,(R (R Z4803 u8 8) u86 86),Z830,Z830⟩,⟨Z1606,Z6572,Z1606,Z1606⟩,⟨(R u116 Z2568 116),Z7558,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R Z5360 u124 124),Z1111,Z1111⟩,⟨(R u37 Z1885 37),(R (R Z6827 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u80 Z388 80),Z4224,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u74 Z1350 74),Z6054,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7013,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u80 Z699 80),Z4516,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1509,Z6390,Z1509,Z1509⟩,⟨(R Z2376 u112 112),Z7337,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3380⟩,⟨⟨Z904,(R Z4924 u76 76),Z904,Z904⟩,⟨(R u80 Z1649 80),Z6610,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2592,Z7657,Z2592,Z2592⟩,Z3637⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,⟨(R u85 Z1188 85),(R Z5465 u86 86),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1935 101),Z6857,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z443 65),Z4292,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z6116,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u74 Z2163 74),Z7084,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3194⟩,⟨⟨(R u74 Z716 74),(R Z4596 u112 112),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1529,Z6476,Z1529,Z1529⟩,⟨Z2406,Z7372,Z2406,Z2406⟩,Z3443⟩,⟨⟨(R u27 Z945 27),(R Z5066 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1759,(R (R Z6683 u55 55) u119 119),Z1759,Z1759⟩,⟨(R u116 Z2689 116),Z7702,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),Z5206,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1822,Z6737,Z1822,Z1822⟩,⟨Z2760,(R (R Z7766 u55 55) u119 119),Z2760,Z2760⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4036 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1235,Z5890,Z1235,Z1235⟩,⟨(R u101 Z1999 101),Z6948,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z558 91),Z4372,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z6237,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,(R (R Z7126 u55 55) u119 119),Z2276,Z2276⟩,(R u128 Z3294 128)⟩,⟨⟨Z768,Z4704,Z768,Z768⟩,⟨(R u27 Z1572 27),Z6536,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),Z7528,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1035 116),(R Z5314 u86 86),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1857,Z6797,Z1857,Z1857⟩,⟨(R Z2802 u86 86),(R (R Z7835 u55 55) u119 119),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z348 u69 69),Z4152,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5997,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2062 u112 112),(R (R Z6990 u55 55) u119 119),(R Z2062 u112 112),(R Z2062 u112 112)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z665 u69 69),(R Z4460 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1488 85),Z6359,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2333,(R (R Z7165 u55 55) u119 119),Z2333,Z2333⟩,Z3340⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z4810 u8 8) u86 86) u124 124),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6584,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,Z7634,Z2574,Z2574⟩,Z3602⟩⟩,⟨⟨⟨Z113,Z3862,Z113,Z113⟩,⟨Z1115,Z5371,Z1115,Z1115⟩,⟨(R u101 Z1891 101),Z6834,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u80 Z394 80),(R Z4244 u124 124),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1355,Z6070,Z1355,Z1355⟩,⟨Z2148,(R (R Z7029 u55 55) u119 119),Z2148,Z2148⟩,Z3155⟩,⟨⟨(R u74 Z703 74),Z4536,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1513,(R (R Z6395 u55 55) u119 119),Z1513,Z1513⟩,⟨Z2380,Z7344,Z2380,Z2380⟩,Z3386⟩,⟨⟨Z908,(R (R Z4934 u76 76) u124 124),Z908,Z908⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6621 u55 55) u119 119),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2623 116),Z7664,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3644⟩⟩,⟨⟨⟨Z165,(R Z3980 u8 8),Z165,Z165⟩,⟨Z1203,(R Z5477 u86 86),Z1203,Z1203⟩,⟨(R u101 Z1939 101),Z6871,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z504 74),(R Z4303 u124 124),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1383 91),Z6126,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2193 u44 44),Z7090,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3198 128)⟩,⟨⟨Z738,(R Z4624 u112 112),Z738,Z738⟩,⟨Z1539,Z6484,Z1539,Z1539⟩,⟨(R Z2430 u112 112),(R (R Z7386 u55 55) u119 119),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3460⟩,⟨⟨(R u91 Z970 91),Z5077,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1763,(R (R Z6703 u55 55) u119 119),Z1763,Z1763⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7721 u55 55) u119 119),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,(R Z5240 u112 112),Z1021,Z1021⟩,⟨Z1845,Z6743,Z1845,Z1845⟩,⟨Z2768,(R (R Z7774 u55 55) u119 119),Z2768,Z2768⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4064 u76 76) u86 86),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1247,Z5930,Z1247,Z1247⟩,⟨Z2028,Z6956,Z2028,Z2028⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4396 u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1446 u76 76) u124 124),Z6258,(R (R Z1446 u76 76) u124 124),(R (R Z1446 u76 76) u124 124)⟩,⟨(R u101 Z2304 101),(R (R Z7135 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u80 Z811 80),(R Z4728 u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u91 Z1586 91),Z6550,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2547,(R (R Z7537 u55 55) u119 119),Z2547,Z2547⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5340,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6803,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2859⟩,⟨⟨Z380,(R Z4180 u124 124),Z380,Z380⟩,⟨Z1307,Z6006,Z1307,Z1307⟩,⟨(R u57 Z2074 57),Z6998,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3105⟩,⟨⟨(R Z670 u69 69),Z4480,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z6369,Z1501,Z1501⟩,⟨Z2342,Z7311,Z2342,Z2342⟩,Z3352⟩,⟨⟨Z883,(R (R Z4865 u8 8) u124 124),Z883,Z883⟩,⟨(R u128 Z1636 128),Z6592,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2580 116),Z7644,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1156,(R Z5415 u124 124),Z1156,Z1156⟩,⟨(R u101 Z1896 101),Z6842,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u80 Z399 80),Z4260,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u27 Z1365 27),(R (R Z6094 u55 55) u119 119),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2155 108),Z7057,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4552,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1518,Z6457,Z1518,Z1518⟩,⟨Z2386,Z7357,Z2386,Z2386⟩,Z3410⟩,⟨⟨Z924,(R (R (R Z4963 u76 76) u86 86) u124 124),Z924,Z924⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6654,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2674 116),(R (R Z7676 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3656⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3996 u8 8),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1210,(R (R Z5635 u112 112) u124 124),Z1210,Z1210⟩,⟨Z1958,(R (R Z6881 u55 55) u119 119),Z1958,Z1958⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R u74 Z509 74) u76 76),(R Z4316 u86 86),(R (R u74 Z509 74) u76 76),(R (R u74 Z509 74) u76 76)⟩,⟨(R u91 Z1388 91),Z6134,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2201 108),Z7108,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3203⟩,⟨⟨(R Z745 u16 16),(R Z4656 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1550 u86 86),(R (R Z6488 u55 55) u119 119),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2434,Z7502,Z2434,Z2434⟩,Z3489⟩,⟨⟨(R u91 Z979 91),(R Z5090 u86 86),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,Z6717,Z1787,Z1787⟩,⟨(R u37 Z2706 37),Z7733,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,(R Z5165 u112 112),Z992,Z992⟩,⟨Z1812,Z6725,Z1812,Z1812⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7742,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4016 u8 8),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1222 u8 8),(R (R Z5735 u112 112) u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1971 37),Z6920,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z4344 u86 86) u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z6145,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2222,Z7115,Z2222,Z2222⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R u80 Z753 80),(R Z4672 u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1559 27),Z6509,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2488,Z7509,Z2488,Z2488⟩,Z3510⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1028 116),(R Z5265 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1850 116),Z6769,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2778 u38 38),(R (R Z7794 u55 55) u119 119),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4112 u76 76) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1252,Z5974,Z1252,Z1252⟩,⟨(R (R Z2037 u8 8) u38 38),Z6976,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z2999⟩,⟨⟨Z631,Z4428,Z631,Z631⟩,⟨Z1470,(R (R Z6286 u55 55) u119 119),Z1470,Z1470⟩,⟨(R u101 Z2316 101),(R (R Z7143 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3317⟩,⟨⟨(R (R u80 Z827 80) u112 112),(R Z4764 u8 8),(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u91 Z1597 91),(R (R Z6562 u55 55) u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2561,Z7552,Z2561,Z2561⟩,Z3579⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3839,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1108,Z5351,Z1108,Z1108⟩,⟨(R u37 Z1880 37),Z6821,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨Z385,Z4208,Z385,Z385⟩,⟨(R u74 Z1345 74),(R (R Z6023 u55 55) u119 119),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2122,Z7006,Z2122,Z2122⟩,(R u57 Z3123 57)⟩,⟨⟨Z691,(R Z4504 u124 124),Z691,Z691⟩,⟨Z1506,Z6379,Z1506,Z1506⟩,⟨(R Z2353 u38 38),Z7333,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3375⟩,⟨⟨Z896,(R Z4917 u76 76),Z896,Z896⟩,⟨(R u80 Z1646 80),Z6605,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2585,Z7652,Z2585,Z2585⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R Z5444 u86 86),Z1180,Z1180⟩,⟨(R u101 Z1932 101),Z6851,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4272,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1372 27),Z6108,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2160,Z7065,Z2160,Z2160⟩,(R u128 Z3187 128)⟩,⟨⟨(R u80 Z713 80),(R Z4580 u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1525,Z6471,Z1525,Z1525⟩,⟨Z2401,Z7367,Z2401,Z2401⟩,Z3437⟩,⟨⟨(R Z934 u86 86),(R (R Z5038 u76 76) u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1735 u38 38),(R (R Z6668 u55 55) u119 119),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2683 116),Z7694,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z5188,Z1003,Z1003⟩,⟨Z1817,Z6732,Z1817,Z1817⟩,⟨Z2754,Z7756,Z2754,Z2754⟩⟩,⟨⟨Z247,(R Z4032 u8 8),Z247,Z247⟩,⟨Z1232,(R (R Z5844 u112 112) u124 124),Z1232,Z1232⟩,⟨(R u101 Z1988 101),Z6927,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4360 u86 86) u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),Z6160,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R u108 (R Z2272 u76 76) 108) u112 112) u124 124),Z7122,(R (R (R u108 (R Z2272 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2272 u76 76) 108) u112 112) u124 124)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u80 Z758 80),Z4688,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1566 27),(R (R Z6525 u55 55) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z7519,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z5294 u112 112),Z1032,Z1032⟩,⟨(R u116 Z1854 116),(R (R Z6777 u55 55) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2790,(R (R Z7810 u55 55) u119 119),Z2790,Z2790⟩⟩,⟨⟨Z332,Z4140,Z332,Z332⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5990,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2059 u112 112),Z6982,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z643,Z4448,Z643,Z643⟩,⟨(R u85 Z1482 85),Z6354,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2325,Z7160,Z2325,Z2325⟩,Z3327⟩,⟨⟨(R u1 Z833 1),(R (R (R Z4806 u8 8) u86 86) u112 112),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1608,Z6577,Z1608,Z1608⟩,⟨(R u116 Z2570 116),(R (R Z7559 u55 55) u119 119),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,Z5361,Z1112,Z1112⟩,⟨(R (R u37 Z1888 37) u38 38),Z6829,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u128 Z2900 128)⟩,⟨⟨Z389,(R Z4228 u112 112),Z389,Z389⟩,⟨Z1351,Z6061,Z1351,Z1351⟩,⟨(R u108 Z2144 108),(R (R Z7014 u55 55) u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u80 Z700 80),Z4520,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1510,Z6391,Z1510,Z1510⟩,⟨(R Z2377 u112 112),Z7340,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3382⟩,⟨⟨Z905,(R Z4926 u76 76),Z905,Z905⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6612,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2594,(R (R Z7658 u55 55) u119 119),Z2594,Z2594⟩,Z3639⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3886,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1199 u119 119),(R Z5469 u86 86),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1936 101),Z6860,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z450 65),Z4296,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z6121,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z7086,Z2170,Z2170⟩,(R u128 Z3195 128)⟩,⟨⟨Z717,Z4608,Z717,Z717⟩,⟨Z1532,Z6481,Z1532,Z1532⟩,⟨Z2420,Z7374,Z2420,Z2420⟩,Z3445⟩,⟨⟨(R u27 Z954 27),Z5072,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1760,(R (R Z6684 u55 55) u119 119),Z1760,Z1760⟩,⟨(R u116 Z2692 116),(R (R Z7703 u55 55) u119 119),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R (R Z5215 u86 86) u112 112),Z1016,Z1016⟩,⟨Z1825,Z6739,Z1825,Z1825⟩,⟨Z2762,Z7770,Z2762,Z2762⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4040 u8 8) u124 124),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1237,Z5899,Z1237,Z1237⟩,⟨Z2011,Z6949,Z2011,Z2011⟩,Z2972⟩,⟨⟨(R Z560 u76 76),Z4376,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u91 Z1421 91),Z6245,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z7128,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 Z3299 128)⟩,⟨⟨Z776,(R Z4712 u124 124),Z776,Z776⟩,⟨(R u91 Z1580 91),Z6538,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R Z7529 u55 55) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,(R Z5315 u86 86),Z1036,Z1036⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6798,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2803 u86 86),(R (R Z7840 u55 55) u119 119),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z349 u69 69),Z4156,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5998,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2063 u112 112),Z6992,(R Z2063 u112 112),(R Z2063 u112 112)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4464,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),Z6362,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2336,(R (R Z7170 u55 55) u119 119),Z2336,Z2336⟩,Z3341⟩,⟨⟨(R u65 Z866 65),(R Z4828 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6589,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2577,Z7640,Z2577,Z2577⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u21 21),Z5372,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1892 101),Z6836,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u80 Z396 80),Z4248,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u27 Z1362 27),Z6072,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u74 Z2150 74),(R (R Z7034 u55 55) u119 119),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3158⟩,⟨⟨(R u74 Z704 74),Z4540,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1515,Z6449,Z1515,Z1515⟩,⟨(R Z2381 u112 112),Z7350,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3390⟩,⟨⟨Z909,(R Z4935 u76 76),Z909,Z909⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6622 u55 55) u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2624 116),(R (R Z7665 u55 55) u119 119),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3645⟩⟩,⟨⟨⟨Z173,(R Z3984 u8 8),Z173,Z173⟩,⟨Z1205,(R (R Z5490 u86 86) u112 112),Z1205,Z1205⟩,⟨(R u101 Z1940 101),(R (R Z6872 u55 55) u119 119),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R u74 Z506 74) u76 76),(R Z4304 u124 124),(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨(R u91 Z1384 91),Z6128,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2194 u44 44),Z7092,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3199 128)⟩,⟨⟨Z739,Z4644,Z739,Z739⟩,⟨(R Z1547 u86 86),(R (R Z6485 u55 55) u119 119),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2431 u112 112),(R (R Z7390 u55 55) u119 119),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3463⟩,⟨⟨(R u91 Z971 91),(R Z5085 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,(R (R Z6704 u55 55) u119 119),Z1765,Z1765⟩,⟨(R (R u116 Z2698 116) u124 124),Z7724,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1022 116),(R Z5244 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z1846 108),Z6745,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2771,Z7784,Z2771,Z2771⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z4072 u76 76),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R Z1248 u86 86),(R (R Z5946 u55 55) u119 119),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R Z2032 u38 38),(R (R Z6957 u55 55) u119 119),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4408,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨Z1447,Z6264,Z1447,Z1447⟩,⟨(R u101 Z2307 101),Z7137,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u80 Z817 80),(R (R (R Z4736 u8 8) u76 76) u86 86),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u91 Z1590 91),Z6552,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2551,Z7540,Z2551,Z2551⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3829,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5341,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u116 Z1863 116),(R (R Z6804 u55 55) u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2875⟩,⟨⟨(R u80 Z381 80),Z4184,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1322,Z6010,Z1322,Z1322⟩,⟨(R u121 Z2093 121),(R (R Z6999 u55 55) u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,Z4484,Z671,Z671⟩,⟨Z1502,Z6370,Z1502,Z1502⟩,⟨Z2345,Z7312,Z2345,Z2345⟩,Z3353⟩,⟨⟨Z884,(R (R Z4885 u8 8) u112 112),Z884,Z884⟩,⟨(R u80 Z1640 80),(R (R Z6593 u55 55) u119 119),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2581 116),Z7646,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z5416 u124 124),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u101 Z1898 101),Z6845,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z402,Z4264,Z402,Z402⟩,⟨(R u27 Z1367 27),(R (R Z6095 u55 55) u119 119),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7058,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4560,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1519,Z6459,Z1519,Z1519⟩,⟨Z2388,Z7359,Z2388,Z2388⟩,Z3432⟩,⟨⟨Z929,(R (R Z4976 u76 76) u124 124),Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6661,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2676 116),Z7679,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3661⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4000 u8 8),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1212,Z5648,Z1212,Z1212⟩,⟨(R u37 Z1959 37),Z6889,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z510 74),(R Z4320 u86 86),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1390 91),Z6136,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),Z7109,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3204⟩,⟨⟨(R Z747 u16 16),(R Z4659 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1552 u86 86),Z6493,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2437,Z7503,Z2437,Z2437⟩,Z3491⟩,⟨⟨(R u91 Z980 91),(R (R Z5095 u86 86) u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,Z6720,Z1788,Z1788⟩,⟨(R u37 Z2708 37),Z7735,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3749,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z995,Z5171,Z995,Z995⟩,⟨Z1813,Z6726,Z1813,Z1813⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7743,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4020 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1224 u8 8),Z5748,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1973 37),Z6922,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z524 27),(R Z4348 u86 86),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),Z6146,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),(R (R Z7116 u55 55) u119 119),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3237 u55 55)⟩,⟨⟨(R u80 Z754 80),Z4676,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1560 27),Z6521,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),(R (R Z7510 u55 55) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3512⟩⟩,⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨Z1029,(R Z5270 u112 112),Z1029,Z1029⟩,⟨Z1851,Z6770,Z1851,Z1851⟩,⟨(R Z2779 u38 38),Z7803,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4116 u76 76),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1253 u86 86),Z5976,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2050,Z6977,Z2050,Z2050⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z639,Z4432,Z639,Z639⟩,⟨(R u85 Z1475 85),(R (R Z6287 u55 55) u119 119),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2317 101),Z7146,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3319⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R Z4786 u8 8),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u91 Z1598 91),(R (R Z6563 u55 55) u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2563 u52 52),Z7554,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,Z5352,Z1109,Z1109⟩,⟨(R u37 Z1881 37),Z6823,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u116 Z2897 116)⟩,⟨⟨Z386,Z4216,Z386,Z386⟩,⟨(R u74 Z1347 74),(R (R Z6024 u55 55) u119 119),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2134,(R (R Z7007 u55 55) u119 119),Z2134,Z2134⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4508,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1507,Z6382,Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z7334,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3376⟩,⟨⟨Z898,(R Z4921 u76 76),Z898,Z898⟩,⟨(R u128 Z1647 128),Z6606,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2586,Z7654,Z2586,Z2586⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1182,(R Z5452 u86 86),Z1182,Z1182⟩,⟨(R u101 Z1933 101),Z6853,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4276,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1376 27),Z6113,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u74 Z2161 74),(R (R Z7066 u55 55) u119 119),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u74 Z714 74),Z4584,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1526,Z6472,Z1526,Z1526⟩,⟨Z2403,(R (R Z7368 u55 55) u119 119),Z2403,Z2403⟩,Z3439⟩,⟨⟨Z936,(R (R (R Z5039 u76 76) u112 112) u124 124),Z936,Z936⟩,⟨(R Z1737 u38 38),(R (R Z6681 u55 55) u119 119),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2685 116),(R (R Z7695 u55 55) u119 119),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,(R Z5201 u112 112),Z1006,Z1006⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨Z2755,(R (R Z7757 u55 55) u119 119),Z2755,Z2755⟩⟩,⟨⟨Z264,(R Z4033 u8 8),Z264,Z264⟩,⟨Z1233,(R (R Z5847 u112 112) u124 124),Z1233,Z1233⟩,⟨(R u101 Z1995 101),(R (R Z6930 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z555 91),(R Z4364 u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),(R (R Z6161 u55 55) u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R u108 (R Z2274 u76 76) 108) u112 112) u124 124),Z7123,(R (R (R u108 (R Z2274 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u76 76) 108) u112 112) u124 124)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u80 Z759 80),Z4696,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1570 27),(R (R Z6526 u55 55) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R (R Z7520 u55 55) u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1033 116),(R (R Z5295 u112 112) u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1855 108),Z6794,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2800,(R (R Z7815 u55 55) u119 119),Z2800,Z2800⟩⟩,⟨⟨Z334,Z4144,Z334,Z334⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5994,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2060,Z6983,Z2060,Z2060⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z644,Z4452,Z644,Z644⟩,⟨Z1483,Z6357,Z1483,Z1483⟩,⟨Z2329,(R (R Z7161 u55 55) u119 119),Z2329,Z2329⟩,Z3337⟩,⟨⟨(R u1 Z840 1),(R (R Z4807 u8 8) u86 86),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1617,Z6578,Z1617,Z1617⟩,⟨(R u116 Z2571 116),(R (R Z7564 u55 55) u119 119),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1113,Z5362,Z1113,Z1113⟩,⟨(R u101 Z1889 101),Z6830,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2901⟩,⟨⟨(R u80 Z390 80),Z4232,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u74 Z1352 74),Z6062,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2145 108),Z7024,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z701 80),(R Z4528 u112 112),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1511,(R (R Z6393 u55 55) u119 119),Z1511,Z1511⟩,⟨(R Z2378 u112 112),(R (R Z7341 u55 55) u119 119),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3384⟩,⟨⟨Z906,(R (R Z4930 u76 76) u112 112),Z906,Z906⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6619,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R (R Z2616 u52 52) u55 55),Z7661,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3641⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3946 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1201,(R (R Z5470 u86 86) u124 124),Z1201,Z1201⟩,⟨(R u101 Z1937 101),(R (R Z6861 u55 55) u119 119),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z492 74),Z4300,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1380 91),Z6124,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2181,Z7087,Z2181,Z2181⟩,(R u128 Z3196 128)⟩,⟨⟨Z724,(R Z4612 u124 124),Z724,Z724⟩,⟨Z1533,Z6482,Z1533,Z1533⟩,⟨Z2427,(R (R Z7375 u55 55) u119 119),Z2427,Z2427⟩,Z3446⟩,⟨⟨(R u91 Z964 91),Z5075,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1761,(R (R Z6701 u55 55) u119 119),Z1761,Z1761⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7710 u55 55) u119 119),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R Z5218 u86 86),Z1018,Z1018⟩,⟨Z1831,Z6740,Z1831,Z1831⟩,⟨Z2764,Z7771,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),(R Z4044 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1244,Z5906,Z1244,Z1244⟩,⟨Z2016,Z6951,Z2016,Z2016⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4380,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z6248,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),Z7132,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u80 Z805 80),Z4716,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u91 Z1584 91),Z6540,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,Z7531,Z2537,Z2537⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3823,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z5316 u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u108 Z1859 108),Z6800,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2804 u86 86),(R (R Z7846 u55 55) u119 119),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4163 u112 112),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5999,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),Z6995,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z668 u69 69),Z4472,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1496,Z6364,Z1496,Z1496⟩,⟨Z2339,Z7308,Z2339,Z2339⟩,Z3343⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4861 u8 8) u112 112),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6590,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u116 Z2578 116),(R (R Z7641 u55 55) u119 119),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R Z5400 u112 112) u124 124),Z1148,Z1148⟩,⟨(R u101 Z1894 101),(R (R Z6837 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u80 Z397 80),Z4252,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u27 Z1363 27),Z6080,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2152 74),Z7054,(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3166⟩,⟨⟨Z705,(R Z4544 u124 124),Z705,Z705⟩,⟨Z1516,Z6454,Z1516,Z1516⟩,⟨Z2382,(R (R Z7351 u55 55) u119 119),Z2382,Z2382⟩,Z3401⟩,⟨⟨Z911,(R (R Z4945 u76 76) u112 112),Z911,Z911⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6623 u55 55) u119 119),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2630 116),Z7673,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3651⟩⟩,⟨⟨⟨Z174,(R Z3988 u8 8),Z174,Z174⟩,⟨Z1206,(R (R Z5503 u86 86) u124 124),Z1206,Z1206⟩,⟨(R u101 Z1941 101),Z6875,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R u74 Z507 74) u76 76),Z4308,(R (R u74 Z507 74) u76 76),(R (R u74 Z507 74) u76 76)⟩,⟨(R u91 Z1385 91),Z6130,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2197 108),(R (R Z7093 u55 55) u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3200 128)⟩,⟨⟨Z742,Z4648,Z742,Z742⟩,⟨(R Z1548 u86 86),(R (R Z6486 u55 55) u119 119),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2432 u112 112),(R (R Z7395 u55 55) u119 119),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3465⟩,⟨⟨(R u91 Z973 91),Z5086,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1773,Z6713,Z1773,Z1773⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7725 u55 55) u119 119),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1025 116),(R Z5251 u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1847 116),(R (R Z6746 u55 55) u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2774 u38 38),(R (R Z7785 u55 55) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4084 u76 76),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R Z1249 u86 86),Z5956,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6972,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z618,(R Z4412 u124 124),Z618,Z618⟩,⟨Z1450,Z6269,Z1450,Z1450⟩,⟨(R u101 Z2310 101),Z7139,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R (R Z4744 u8 8) u76 76) u112 112),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u91 Z1591 91),Z6558,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,Z7541,Z2558,Z2558⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5345 u112 112),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6818,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R (R (R Z2881 u52 52) u55 55) u64 64)⟩,⟨⟨Z382,(R Z4196 u86 86),Z382,Z382⟩,⟨Z1329,Z6020,Z1329,Z1329⟩,⟨(R u121 Z2096 121),Z7001,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3111 57)⟩,⟨⟨Z679,(R Z4488 u112 112),Z679,Z679⟩,⟨Z1503,Z6371,Z1503,Z1503⟩,⟨Z2348,Z7314,Z2348,Z2348⟩,Z3359⟩,⟨⟨Z887,(R (R (R Z4886 u8 8) u112 112) u124 124),Z887,Z887⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z6594 u55 55) u119 119),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u116 Z2582 116),Z7647,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1175 85),Z5417,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1899 101),(R (R Z6846 u55 55) u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z406,Z4268,Z406,Z406⟩,⟨(R u27 Z1368 27),(R (R Z6096 u55 55) u119 119),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2157 108),Z7059,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4564 u112 112),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1520,Z6461,Z1520,Z1520⟩,⟨Z2389,(R (R Z7360 u55 55) u119 119),Z2389,Z2389⟩,Z3433⟩,⟨⟨(R Z930 u86 86),(R (R Z5005 u76 76) u112 112),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1712,Z6663,Z1712,Z1712⟩,⟨(R u116 Z2677 116),(R (R Z7680 u55 55) u119 119),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3663⟩⟩,⟨⟨⟨Z190,(R Z4004 u8 8),Z190,Z190⟩,⟨Z1214,Z5703,Z1214,Z1214⟩,⟨(R u37 Z1960 37),Z6892,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R u74 Z511 74) u76 76),(R Z4324 u86 86),(R (R u74 Z511 74) u76 76),(R (R u74 Z511 74) u76 76)⟩,⟨(R u91 Z1393 91),Z6137,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2205 108),Z7110,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3209⟩,⟨⟨(R Z749 u16 16),(R Z4660 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1553,Z6494,Z1553,Z1553⟩,⟨(R (R Z2456 u44 44) u64 64),Z7504,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3495⟩,⟨⟨(R u91 Z982 91),(R Z5098 u86 86),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1789,Z6721,Z1789,Z1789⟩,⟨(R (R Z2722 u21 21) u55 55),Z7736,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31298 ok31298)
