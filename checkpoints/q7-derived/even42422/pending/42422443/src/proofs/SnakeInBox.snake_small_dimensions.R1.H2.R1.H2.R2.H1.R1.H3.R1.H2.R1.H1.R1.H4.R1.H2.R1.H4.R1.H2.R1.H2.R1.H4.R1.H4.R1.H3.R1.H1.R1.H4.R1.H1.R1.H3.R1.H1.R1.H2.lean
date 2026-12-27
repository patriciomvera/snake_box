import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304291885248) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 9297942725255005323292) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268019740704) (lf 8412670170690432434248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273482311) (lf 8191075029336124031002) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 5436088335) (lf 3408183) (lf 5436088335) (lf 5436088335)) (node (lf 26941189349391) (lf 7895981169550786134046) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399367) (lf 10738393120) (lf 14027399367) (lf 14027399367)) (node (lf 110016824881924623630630956) (lf 9445777921807710224476) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 101715631349909) (lf 3408231) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 9298122875837170237480) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482325) (lf 84672327663636) (lf 16443482325) (lf 16443482325)) (lf 2007157)) (node (node (lf 122606352326799) (lf 7516979267) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 95665028595758) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701915) (lf 17180917802) (lf 69825498701915) (lf 69825498701915)) (lf 139105067180221))) (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 9297996768450533867548) (lf 3288670245) (lf 3288670245)) (node (lf 7121298999747529801888) (lf 1035937872975020104) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129454243941) (lf 8191345248612301635616) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176731410574) (lf 1026907583976079390) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315529805) (lf 13288128563) (lf 7315529805) (lf 7315529805)) (lf 13503584177088541573222)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 90170288537626) (lf 14430134471) (lf 14430134471)) (lf 16443547861)) (node (node (lf 4362346525) (lf 6198817663272125448220) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187765) (lf 900818887963639860) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 127555966140476) (lf 70925010329633) (lf 70925010329633)) (lf 2089087))) (node (node (node (lf 2617368583) (lf 3326231) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468516) (lf 9150539909450900865052) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 97926681115941660810297348) (lf 1035953265466703968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 8117504237917893689392) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 83418980840616371656237074) (lf 3260747) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7583703085) (lf 9150359772062875484200) (lf 7583703085) (lf 7583703085)) (node (lf 6510223437) (lf 15570231400) (lf 6510223437) (lf 6510223437)) (lf 70926084186217)) (node (node (lf 88521223397525) (lf 3473785) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639529) (lf 8412616112101741101100) (lf 8120639529) (lf 8120639529)) (node (lf 136353804779672) (lf 103364830920736) (lf 136353804779672) (lf 136353804779672)) (lf 13872496543863466164280)) (node (node (lf 11208532131) (lf 7379454319987958022172) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 900822187572265018) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 55531981545509) (lf 129755660517446) (lf 55531981545509) (lf 55531981545509)) (lf 9445881521099734106302))) (node (node (node (lf 9740205152083657146372) (lf 3260709) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 33538393350187) (lf 9150611967044938924060) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503909063) (lf 1117019159479058534) (lf 15503909063) (lf 15503909063)) (node (lf 1117020816129196200) (lf 9445669822222513602628) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5838659603) (lf 3178845) (lf 5838659603) (lf 5838659603)) (node (lf 483379) (lf 864783494948585512) (lf 483379) (lf 483379)) (node (lf 117661972979858) (lf 81373390077966) (lf 117661972979858) (lf 117661972979858)) (lf 1007699)) (node (node (lf 34636831121435) (lf 3309953) (lf 34636831121435) (lf 34636831121435)) (node (lf 94902964506261946789871642) (lf 1035922479812231212) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555702301) (lf 120957285662756) (lf 53332555702301) (lf 53332555702301)) (lf 2072701)) (node (node (lf 99517413531813) (lf 7895981168451274506268) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 9298276008120105762874) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 130856782774366) (lf 130307766132933) (lf 130307766132933)) (lf 70926889590881)))) (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 7379508363183486566428) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744829) (lf 9298113886230101524552) (lf 141300197744829) (lf 141300197744829)) (node (lf 61029808136231) (lf 8191246166121964421146) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219425) (lf 3391803) (lf 5436219425) (lf 5436219425)) (node (lf 34637770743823) (lf 9371720695450234617886) (lf 34637770743823) (lf 34637770743823)) (node (lf 15638077641) (lf 1466410) (lf 15638077641) (lf 15638077641)) (lf 110016824881924623227781164)) (node (node (lf 828750302635278484) (lf 3309929) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759956) (lf 1144006672785342504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 96766955749396) (lf 16443416725) (lf 16443416725)) (lf 8121131061)) (node (node (lf 122606218076303) (lf 139646433361987) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860061) (lf 9371981913024715604014) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 114361021104176) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719037))) (node (node (node (lf 172037) (lf 3260687) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 900805693824106524) (lf 3825606697) (lf 3825606697)) (node (lf 9445602264933327044768) (lf 1135017065582559304) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66528037642343) (lf 936838887815594020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944596496403) (lf 3260741) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189365801) (lf 9298275992726942973982) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712327) (lf 13959299123) (lf 1712327) (lf 1712327)) (lf 140203773452463)) (node (node (lf 102265185853586) (lf 3457393) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564823) (lf 7379535393577343860780) (lf 1564823) (lf 1564823)) (node (lf 16711868629) (lf 107762474844186) (lf 16711868629) (lf 16711868629)) (lf 1040503)) (node (node (lf 106113677910173) (lf 7379409283991684235292) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 98963563479092) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010214945) (lf 108864805060676) (lf 70925010214945) (lf 70925010214945)) (lf 69826438225983))) (node (node (node (lf 11208351879) (lf 3244315) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 963856089681149980) (lf 32438747504683) (lf 32438747504683)) (node (lf 125358554284229) (lf 126451354222688) (lf 125358554284229) (lf 125358554284229)) (node (lf 108807751488355205487820872) (lf 8560280138883256778800) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 783718701655769128) (lf 97318524526761) (lf 97318524526761)) (node (lf 7584096337) (lf 15972810803) (lf 7584096337) (lf 7584096337)) (lf 70926084186161)) (node (node (lf 121506572230805) (lf 3219847) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 954857685445673004) (lf 16711622837) (lf 16711622837)) (node (lf 8255152219) (lf 120957017227296) (lf 8255152219) (lf 8255152219)) (lf 141303956185273)) (node (node (lf 55528357437477) (lf 8412471988117571960860) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 9298122885732774887482) (lf 4362592287) (lf 4362592287)) (node (lf 57731139018789) (lf 122059750096976) (lf 57731139018789) (lf 57731139018789)) (lf 2105473))) (node (node (node (lf 1171471) (lf 3457321) (lf 1171471) (lf 1171471)) (node (lf 59927477723179) (lf 9150620974244193681436) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120453701) (lf 1144052852273938544) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 8191291226307494019142) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429659287) (lf 3293533) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 900812290893873192) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 9529802766) (lf 46734814781461) (lf 46734814781461)) (lf 2007267)) (node (node (lf 52231030448159) (lf 1135002771931029550) (lf 52231030448159) (lf 52231030448159)) (node (lf 138001394393243) (lf 9372062976718496792620) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121531399715726983244) (lf 130852890460196) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 70926889492541)) (node (node (lf 125905424130181) (lf 774704905331245084) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 8486403099391829803072) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 140753058660456) (lf 128108474179749) (lf 128108474179749)) (lf 70926621089889)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 9150395794262824747036) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 109958679756872) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643271) (lf 8560280126788628873242) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5570207763) (lf 3244349) (lf 5570207763) (lf 5570207763)) (node (lf 91277957943850287122137102) (lf 900806794409476126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876621) (lf 11812134960) (lf 876621) (lf 876621)) (lf 15906668716)) (node (node (lf 50031738707987) (lf 3260781) (lf 50031738707987) (lf 50031738707987)) (node (lf 466967) (lf 1035920280788975656) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 114359142055956) (lf 1761367) (lf 1761367)) (lf 7852564565)) (node (node (lf 8191210140627843072142) (lf 810731503327019032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221912093) (lf 7379535397975390371892) (lf 35738221912093) (lf 35738221912093)) (node (lf 12913288357932669026334) (lf 129754184122416) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 139104664527069))) (node (node (node (lf 4630683653) (lf 3424531) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 9150485866255372320796) (lf 128104447402149) (lf 128104447402149)) (node (lf 680003) (lf 1026937269984690260) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 8117504231320823922724) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46731190509587) (lf 3211591) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719401) (lf 7084324435803647606824) (lf 3288719401) (lf 3288719401)) (node (lf 1827015) (lf 14765416540) (lf 1827015) (lf 1827015)) (lf 70926084202605)) (node (node (lf 51129505521691) (lf 3473779) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 9297996777246626889772) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 122056126218266) (lf 16711868569) (lf 16711868569)) (lf 2089207)) (node (node (lf 88521290514584) (lf 8412426952121298173980) (lf 88521290514584) (lf 88521290514584)) (node (lf 139101174472861) (lf 1144013269855240244) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 127556503011396) (lf 6913040483) (lf 6913040483)) (lf 141304358985951))) (node (node (node (lf 891803995751956615) (lf 3359007) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 32438747488291) (lf 1026906483659112476) (lf 32438747488291) (lf 32438747488291)) (node (lf 125358554259588) (lf 1135043453861691488) (lf 125358554259588) (lf 125358554259588)) (node (lf 108807751488355205353373736) (lf 9445615774628938547260) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7822122132367603810436) (lf 3342675) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 7379535391378320605224) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 17181335680) (lf 5839167571) (lf 5839167571)) (lf 62129454063665)) (node (node (lf 121508719763613) (lf 3506557) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416524441) (lf 9298122878036193493036) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 130852622024736) (lf 6376087579) (lf 6376087579)) (lf 2056315)) (node (node (lf 88255274378863047984037892) (lf 9297915703657241051164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 1026922977138868282) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 140751448047696) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023841345))) (node (node (node (lf 10671480967) (lf 3260715) (lf 10671480967) (lf 10671480967)) (node (lf 103915728511141) (lf 1144000075715706908) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 12013649934) (lf 5436416071) (lf 5436416071)) (node (lf 7181459499) (lf 9445669823322025230406) (lf 7181459499) (lf 7181459499))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 9150485872852442087464) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 108861181181966) (lf 64327135043605) (lf 64327135043605)) (lf 2023635)) (node (node (lf 86441664369572614550765582) (lf 98962489499700) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126003273486450842) (lf 900815589428756526) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105181121531399715324264476) (lf 13153894442) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 68726792364093)) (node (node (lf 6641602578041397330052) (lf 6862972507520915324956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 1135012667535917120) (lf 35738222010401) (lf 35738222010401)) (node (lf 134705543946405) (lf 7674638246268285353998) (lf 134705543946405) (lf 134705543946405)) (lf 116061638510497148659695712)))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 837755299040804892) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 8486529204579442917448) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 8560136014899087638560) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 1026907583170740254) (lf 131404458762415) (lf 131404458762415)) (node (lf 876635) (lf 12617441340) (lf 876635) (lf 876635)) (lf 69826572574827)) (node (node (lf 85232590957988797898440714) (lf 3211631) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564857) (lf 1144006672785473576) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 129752305074196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114357)) (node (node (lf 35736342749213) (lf 83570400690200) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570745373) (lf 864790090944610356) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329693) (lf 108864268189756) (lf 70925010329693) (lf 70925010329693)) (lf 9445872513900345000124))) (node (node (node (lf 13221798021) (lf 3227925) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 954848889352650780) (lf 128105521160357) (lf 128105521160357)) (node (lf 55531042086981) (lf 9298185951520720978006) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 936857579513495594) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46731190509573) (lf 3342663) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416605737) (lf 774711501327269928) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826959) (lf 14899142750) (lf 1826959) (lf 1826959)) (lf 62129856913489)) (node (node (lf 33537319477269) (lf 3375481) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825639449) (lf 9298023798844391161900) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 140747824168986) (lf 16711753881) (lf 16711753881)) (lf 70926621122665)) (node (node (lf 105563922071704) (lf 9371657643955939688476) (lf 105563922071704) (lf 105563922071704)) (node (lf 7084401006900703232156) (lf 864793390553235514) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 126459139874978) (lf 114362497499206) (lf 126459139874978) (lf 126459139874978)) (lf 141304358756543))) (node (node (node (lf 335897) (lf 3277089) (lf 335897) (lf 335897)) (node (lf 90068884532266470469812234) (lf 1134992876326617116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12027664485213765386246) (lf 9150621013826612281444) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108474212521) (lf 8191291225207982391364) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961000) (lf 9150422822457658785832) (lf 105564995961000) (lf 105564995961000)) (node (lf 102157552558725185994768402) (lf 1112503470323793988) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 111225898279995991730552880)) (node (node (lf 990895282651873428) (lf 3441023) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 33539064422427) (lf 1135001672419639340) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057755) (lf 103365099356196) (lf 68725987057755) (lf 68725987057755)) (lf 17114833147)) (node (node (lf 99517145063587) (lf 6862963500321660567580) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 9150620990736868098106) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 130856648556636) (lf 130307497681093) (lf 130307497681093)) (lf 70927023743073))) (node (node (node (lf 270351) (lf 3408175) (lf 270351) (lf 270351)) (node (lf 129754989985965) (lf 756691605259616286) (lf 129754989985965) (lf 129754989985965)) (node (lf 7047028805) (lf 12013748250) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930661) (lf 8781650092559614853200) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3825410069) (lf 3490145) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 9298113868637915480104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916693) (lf 127552879132686) (lf 14295916693) (lf 14295916693)) (lf 1859795)) (node (node (lf 122606352326811) (lf 1144019866924638272) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026797) (lf 9298113871936450363438) (lf 35738222026797) (lf 35738222026797)) (node (lf 16913244316) (lf 14898937898) (lf 16913244316) (lf 16913244316)) (lf 141304224768237)) (node (node (lf 8412526040113556504708) (lf 783712103512260636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96716463925156082222497824) (lf 9298276011418640646208) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9003056068993060733092) (lf 9445669792535699652622) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304359002305))))) (node (node (node (node (node (lf 155653) (lf 141304291852480) (lf 155653) (lf 155653)) (node (lf 3154436131) (lf 9371729701549977747484) (lf 3154436131) (lf 3154436131)) (node (lf 96718788228420168508112928) (lf 8486457146985404858440) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029942616135) (lf 8560009910810986151962) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 401441) (lf 3424567) (lf 401441) (lf 401441)) (node (lf 61026184060971) (lf 774706003769131038) (lf 61026184060971) (lf 61026184060971)) (node (lf 15638012103) (lf 16577200160) (lf 15638012103) (lf 15638012103)) (node (lf 110016382146554406048989228) (lf 9445795936206219739228) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10805780629) (lf 3424615) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 92366493712424) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803989) (lf 87970862596116) (lf 14832803989) (lf 14832803989)) (lf 8389599349)) (node (node (lf 122608365609119) (lf 139646433230915) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 1135002771931267118) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034719) (lf 103365904662576) (lf 53332690034719) (lf 53332690034719)) (lf 139105067049149))) (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 9371783744745506291740) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 9150620998433449492552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 8560280130087163756576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 3178821) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 9298185920734395400222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241755205) (lf 13289021510) (lf 6241755205) (lf 6241755205)) (lf 13503521126143666995246)) (node (node (lf 86871888846994) (lf 3342703) (lf 86871888846994) (lf 86871888846994)) (node (lf 1466535) (lf 8412526040109193527340) (lf 1466535) (lf 1466535)) (node (lf 14430134423) (lf 10335109146) (lf 14430134423) (lf 14430134423)) (lf 16443547829)) (node (node (lf 6509830173) (lf 6346391615862070296604) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472891) (lf 8486403092794760036404) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 129754989428796) (lf 70925010313297) (lf 70925010313297)) (lf 70927023726687))) (node (node (node (lf 4764852231) (lf 3424537) (lf 4764852231) (lf 4764852231)) (node (lf 1044936280432255142) (lf 9298113862040845713436) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 97926681115943859833552900) (lf 125351842578528) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 8560226095687728234544) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980840616371454885892) (lf 3293515) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446953) (lf 7084333443002902364200) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583965261) (lf 16577790056) (lf 7583965261) (lf 7583965261)) (lf 62129722695761)) (node (node (lf 103914654638235) (lf 3506553) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 8486403088396713525292) (lf 12953526453) (lf 12953526453)) (node (lf 136353670561944) (lf 107762877497376) (lf 136353670561944) (lf 136353670561944)) (lf 13872528070710259417144)) (node (node (lf 15235063971) (lf 7822176177757792567324) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 9150485882748046737466) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745951333) (lf 130855172161606) (lf 64328745951333) (lf 64328745951333)) (lf 9445881521099733975230))) (node (node (node (lf 122891) (lf 3309861) (lf 122891) (lf 122891)) (node (lf 59926672416811) (lf 9298185919634883772444) (lf 59926672416811) (lf 59926672416811)) (node (lf 127008023044231) (lf 1144040757645934694) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020815994978472) (lf 8560280149878373056580) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5838725143) (lf 3195229) (lf 5838725143) (lf 5838725143)) (node (lf 417811) (lf 9150449844055423057960) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 84671925010446) (lf 1744981) (lf 1744981)) (lf 111830139851395718072385586)) (node (node (lf 52229017165851) (lf 900805692213133323) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 9150620983040286703660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 122056797306916) (lf 68725987057693) (lf 68725987057693)) (lf 68727731888189)) (node (node (lf 125905692598437) (lf 774704904257503260) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 9372080998813587701818) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 140752387571806) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590849)))) (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 810733701276532764) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 9298122893429356281928) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 8117504225823265783834) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 61027123585067) (lf 9297942726354516951070) (lf 61027123585067) (lf 61027123585067)) (node (lf 1044949476249747652) (lf 2023466) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104127590573)) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 8486529186987256873000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 103364025614356) (lf 121510330671253) (lf 121510330671253)) (lf 8389566565)) (node (node (lf 122608365592731) (lf 6346382606463792283672) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977645) (lf 1116988373153480750) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909938719) (lf 120958090969136) (lf 52232909938719) (lf 52232909938719)) (lf 141304224653533))) (node (node (node (lf 303109) (lf 3293455) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 8412616103305648078876) (lf 7046832169) (lf 7046832169)) (node (lf 9445602263833815416992) (lf 1144024264971518024) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129454243913) (lf 7674638258362913259556) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 29138736029715) (lf 3293509) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 9372080983420424912926) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827025) (lf 13960110160) (lf 1827025) (lf 1827025)) (lf 17114718383)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 837764095133827116) (lf 2023615) (lf 2023615)) (node (lf 14430150809) (lf 108861986488346) (lf 14430150809) (lf 14430150809)) (lf 974951)) (node (node (lf 106113677910169) (lf 7822131141761518780444) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 1135006070466150452) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976450695200) (lf 114362363281476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 115457138711704186634747966))) (node (node (node (lf 13355835527) (lf 3277083) (lf 13355835527) (lf 13355835527)) (node (lf 58827026571307) (lf 9150548916650155622428) (lf 58827026571307) (lf 58827026571307)) (node (lf 116561655931012) (lf 136347495825504) (lf 116561655931012) (lf 116561655931012)) (node (lf 108807456308923179341512744) (lf 8781695110963702595632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516071190661) (lf 3244369) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 6862999535715749363752) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078755400) (lf 15973376110) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129722499121)) (node (node (lf 121508719730843) (lf 3375485) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526441) (lf 9298113870836938735660) (lf 12953526441) (lf 12953526441)) (node (lf 6241869851) (lf 122056528871456) (lf 6241869851) (lf 6241869851)) (lf 17249018041)) (node (node (lf 55528894308389) (lf 8486258964412544385052) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 1135009369001033786) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 127557308317776) (lf 64328745918533) (lf 64328745918533)) (lf 70927023841401))) (node (node (node (lf 3154370575) (lf 3162411) (lf 3154370575) (lf 3154370575)) (node (lf 59926672416805) (lf 9298194926834138529820) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 9372081032898448162936) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 8560226107782356140102) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 8412616109902717845544) (lf 1466515) (lf 1466515)) (node (lf 64327672045637) (lf 96766553096206) (lf 64327672045637) (lf 64327672045637)) (lf 2007251)) (node (node (lf 52228882915343) (lf 1144009971319988270) (lf 52228882915343) (lf 52228882915343)) (node (lf 855787295844221082) (lf 810743597954924590) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105180088500219139439820828) (lf 140748495257636) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 70926889361469)) (node (node (lf 99517413499013) (lf 9150359765465805717532) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 900825486107148352) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 130857722298476) (lf 134706081079493) (lf 134706081079493)) (lf 70926621089857)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 7084387479601361141788) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 1117002666804510792) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 9445777885523826507802) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 9150485867354883948574) (lf 97318524477583) (lf 97318524477583)) (node (lf 630795) (lf 16577331248) (lf 630795) (lf 630795)) (lf 16913375404)) (node (node (lf 85231410240267290920763402) (lf 3309933) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516135) (lf 9150620980841263448104) (lf 516135) (lf 516135)) (node (lf 52232641470535) (lf 120956211920916) (lf 52232641470535) (lf 52232641470535)) (lf 7852433461)) (node (node (lf 8191210140077751713934) (lf 7379535382582227583000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311917) (lf 837768493180338228) (lf 68723839311917) (lf 68723839311917)) (node (lf 17114587295) (lf 130853695766576) (lf 17114587295) (lf 17114587295)) (lf 139104664395965))) (node (node (node (lf 4630814725) (lf 3490067) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 9298059818845317169180) (lf 128104984289447) (lf 128104984289447)) (node (lf 811075) (lf 9298185950421209350228) (lf 811075) (lf 811075)) (node (lf 57731273269289) (lf 999895880608120874) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46732801122323) (lf 3227975) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 7379472340983537303592) (lf 62125695688745) (lf 62125695688745)) (node (lf 1958087) (lf 16577691740) (lf 1958087) (lf 1958087)) (lf 62129856946257)) (node (node (lf 33537051025429) (lf 3506547) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515577) (lf 9371783753541599313964) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 127553684439066) (lf 16711852233) (lf 16711852233)) (lf 2023655)) (node (node (lf 864779649745649816) (lf 711654510547943452) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103915996946589) (lf 9372062981116543303732) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 129755526299716) (lf 15504023779) (lf 15504023779)) (lf 141304358985919))) (node (node (node (lf 335879) (lf 3408159) (lf 335879) (lf 335879)) (node (lf 90067113590792198824411146) (lf 1035913683048071196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 1144050653250650208) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 8560280145480326545468) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230220957885309074) (lf 3375445) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 837761896110571560) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 17181892736) (lf 6107619411) (lf 6107619411)) (lf 70926083956785)) (node (node (lf 121508719730837) (lf 3359103) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711622825) (lf 9371909854331165917228) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 140748226822176) (lf 6107586587) (lf 6107586587)) (lf 8523849851)) (node (node (lf 88255274414891845003001860) (lf 9371702679952213475356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 9150611983537613340730) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 122060555403356) (lf 130307766132963) (lf 130307766132963)) (lf 70927023808625))) (node (node (node (lf 11745222791) (lf 3309867) (lf 11745222791) (lf 11745222791)) (node (lf 130304007577765) (lf 9298275991627431346204) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 9530433550) (lf 7047028807) (lf 7047028807)) (node (lf 8255266859) (lf 8191345275000580702288) (lf 8255266859) (lf 8255266859))) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 9371846801737359360040) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879316) (lf 114358739402766) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056419)) (node (node (lf 88521357615255) (lf 98963563118603) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126004372998078618) (lf 900815590502498350) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16913244372) (lf 13288128554) (lf 16913244372) (lf 16913244372)) (lf 114852675792889672658419772)) (node (node (lf 8412526040113757855906) (lf 7379481341585722294300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567473) (lf 1144019866924875840) (lf 70922862567473) (lf 70922862567473)) (node (lf 9003074085041039229124) (lf 8117360104038119899150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 116061638510497148122693696)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 8412553052910864777244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 1026930673720262728) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 8560172043696106668064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221903) (lf 86868935573534) (lf 131403519221903) (lf 131403519221903)) (node (lf 12175328519691929403402) (lf 16577429564) (lf 12175328519691929403402) (lf 12175328519691929403402)) (lf 69826572574823)) (node (node (lf 85232590957989897410068490) (lf 3244399) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515687) (lf 9372062974519473537064) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 130851816718356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549861)) (node (node (lf 2214846489) (lf 1116976278525575192) (lf 2214846489) (lf 2214846489)) (node (lf 95509714830349899919622172) (lf 864790092018352180) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051105) (lf 114361826410556) (lf 53332690051105) (lf 53332690051105)) (lf 9445872513899808129212))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 8412670146501176623132) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681115943860034904130) (lf 1117010363386036310) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66527500738633) (lf 1153035862406725674) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703017) (lf 8412490009113151242280) (lf 3288703017) (lf 3288703017)) (node (lf 1958031) (lf 16577708126) (lf 1958031) (lf 1958031)) (lf 62129856913457)) (node (node (lf 51129505521685) (lf 3408249) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639541) (lf 7822320301741961707564) (lf 8120639541) (lf 8120639541)) (node (lf 136353804878024) (lf 90170691190816) (lf 136353804878024) (lf 136353804878024)) (lf 13872528070710259515496)) (node (node (lf 1335331) (lf 6346436651858344083484) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 9298023806540972556346) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 120959567364166) (lf 1876069) (lf 1876069)) (lf 140204578824415))) (node (node (node (lf 598041) (lf 3178789) (lf 598041) (lf 598041)) (node (lf 90068884532267569981440010) (lf 1144000075715575836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12027736542807803314182) (lf 1117018059967430756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425608) (lf 8560226106682844512324) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 105564995944616) (lf 9297996775047603634216) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430150867) (lf 1112516666074136668) (lf 14430150867) (lf 14430150867)) (lf 111225898279994892218925104)) (node (node (lf 990895282853224596) (lf 3473791) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 67624059232299) (lf 1144008871808598060) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057749) (lf 107763145932836) (lf 68725987057749) (lf 68725987057749)) (lf 16980598971)) (node (node (lf 125905424130211) (lf 7084324429206577840156) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575599) (lf 9298194943326812946490) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 140752253354076) (lf 130307497681061) (lf 130307497681061)) (lf 70927023743041))) (node (node (node (lf 401423) (lf 3375413) (lf 401423) (lf 401423)) (node (lf 129754989961380) (lf 9150341752166807830558) (lf 129754989961380) (lf 129754989961380)) (node (lf 7047094345) (lf 16577151002) (lf 7047094345) (lf 7047094345)) (node (lf 62129722662957) (lf 9445732879214366670928) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10330428900450345598996) (lf 3514795) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568025198314593337364) (lf 963862685677174824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 129751902421006) (lf 121510330785941) (lf 121510330785941)) (lf 1859763)) (node (node (lf 88521357582479) (lf 109958679560203) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 8486466139891008454702) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297895580) (lf 15570108458) (lf 138553297895580) (lf 138553297895580)) (lf 141304224768221)) (node (node (lf 8412526040113757855876) (lf 8412499009715336232988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288241712) (lf 9372062987713613070400) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074083391570215076) (lf 8707854072781503954958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304358969537))))) (node (node (node (node (node (lf 286725) (lf 141304157634752) (lf 286725) (lf 286725)) (node (lf 3154436103) (lf 6862999529118679597084) (lf 3154436103) (lf 3154436103)) (node (lf 106115691421873) (lf 954873079682203720) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273252903) (lf 8560136011600552755226) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 663585) (lf 3522871) (lf 663585) (lf 663585)) (node (lf 61026184060943) (lf 9150359766565317345310) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399365) (lf 12013830180) (lf 14027399365) (lf 14027399365)) (node (lf 110016824881924623630434348) (lf 9445777922907221852254) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12416393365) (lf 3457383) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 1116985074618466344) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 90169885884436) (lf 16443416773) (lf 16443416773)) (lf 8121131109)) (node (node (lf 87421577519247) (lf 138546787516483) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 1026916380069101614) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 107763951239216) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719085))) (node (node (node (lf 89070240841860) (lf 3211535) (lf 89070240841860) (lf 89070240841860)) (node (lf 3825541157) (lf 864776896805077020) (lf 3825541157) (lf 3825541157)) (node (lf 9445602264933595545760) (lf 9371981927318366765128) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273498697) (lf 9445732852826087604256) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 9298194927933650157598) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315497029) (lf 13288529990) (lf 7315497029) (lf 7315497029)) (lf 13503584177088541573166)) (node (node (lf 102265185861787) (lf 3375473) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466519) (lf 9297969755648862617644) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 96767358402586) (lf 122609976631495) (lf 122609976631495)) (lf 16443416757)) (node (node (lf 87046201075363972919820312) (lf 6420178592157042720796) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100906021045) (lf 900818889037381684) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 130854501072956) (lf 53332555735073) (lf 53332555735073)) (lf 70927023595583))) (node (node (node (lf 4764917767) (lf 3162395) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432255140) (lf 9371900838335818137628) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 125908377215173) (lf 1135032458745249888) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129453998121) (lf 8781587024572645507120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840616371656237060) (lf 3342667) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583703081) (lf 7895990182247599030312) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 15839158380) (lf 6510223433) (lf 6510223433)) (lf 62129722695729)) (node (node (lf 121506840682651) (lf 3539321) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 900814490990870572) (lf 12416622761) (lf 12416622761)) (node (lf 6376104027) (lf 108862389141536) (lf 6376104027) (lf 6376104027)) (lf 141303956283625)) (node (node (lf 1017911383462019235) (lf 7895963154052764991516) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1564735) (lf 9298059835337991585850) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 140750776959046) (lf 59930430971973) (lf 59930430971973)) (lf 9445881518900173848766))) (node (node (node (lf 221195) (lf 3326245) (lf 221195) (lf 221195)) (node (lf 33538124898341) (lf 9371972895929856196636) (lf 33538124898341) (lf 33538124898341)) (node (lf 1035945575462789254) (lf 1135043453861691504) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449976939) (lf 8707854102468317904964) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517438318590189256710) (lf 3244381) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482931) (lf 9371810772940340330536) (lf 1482931) (lf 1482931)) (node (lf 51132995625029) (lf 87970459942926) (lf 51132995625029) (lf 51132995625029)) (lf 2023669)) (node (node (lf 52229017165847) (lf 1144001175226662923) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550665754) (lf 1116987273641852972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 127554355527716) (lf 68725718556701) (lf 68725718556701)) (lf 70926889558125)) (node (node (lf 99517145063557) (lf 8412490002516081475612) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325179) (lf 7822320312737077985344) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 129757942218856) (lf 134705812644037) (lf 134705812644037)) (lf 70926889525345)))) (node (node (node (node (lf 548871) (lf 3260675) (lf 548871) (lf 548871)) (node (lf 11342766215) (lf 8412526031313100505116) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 1026930672914923592) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214755541699262988326) (lf 8191291202118238208026) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (node (lf 61026049810447) (lf 9297996769550045495326) (lf 61026049810447) (lf 61026049810447)) (node (lf 630851) (lf 11811577904) (lf 630851) (lf 630851)) (lf 16913375460)) (node (node (lf 32437673631771) (lf 3195245) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857884217955877012) (lf 1026913081534218280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 107762072190996) (lf 134704470204565) (lf 134704470204565)) (lf 8389566549)) (node (node (lf 7010483411371519295630) (lf 6641584554839210524696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977629) (lf 1144009971320356910) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 122057602613296) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653501))) (node (node (node (lf 565253) (lf 3326223) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 8486403079600620503068) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 565315) (lf 9298276015816687157320) (lf 565315) (lf 565315)) (node (lf 62129454243881) (lf 7674728330355460833316) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719405) (lf 6641602578033813061672) (lf 3288719405) (lf 3288719405)) (node (lf 1958097) (lf 13959618640) (lf 1958097) (lf 1958097)) (lf 139654017630382)) (node (node (lf 18143888236565) (lf 3359091) (lf 18143888236565) (lf 18143888236565)) (node (lf 1368215) (lf 8412553061706957799468) (lf 1368215) (lf 1368215)) (node (lf 16711868617) (lf 114359544709146) (lf 16711868617) (lf 16711868617)) (lf 974935)) (node (node (lf 106113677893785) (lf 7895918118056491204636) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472885) (lf 1144013269855109172) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450596896) (lf 120959433146436) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 115457138711704186634616894))) (node (node (node (lf 13355901063) (lf 3293467) (lf 13355901063) (lf 13355901063)) (node (lf 58826892337187) (lf 9298122869240100470812) (lf 58826892337187) (lf 58826892337187)) (node (lf 125357748953220) (lf 138546787516512) (lf 125357748953220) (lf 125357748953220)) (node (lf 108807751456828358694338600) (lf 8117450201319434911804) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136316053) (lf 3260753) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 7379508369780556333096) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712328) (lf 15972884590) (lf 1712328) (lf 1712328)) (lf 70926084153425)) (node (node (lf 103914654638229) (lf 3391869) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526425) (lf 963864884700430380) (lf 12953526425) (lf 12953526425)) (node (lf 6376087635) (lf 127554087092256) (lf 6376087635) (lf 6376087635)) (lf 16712016057)) (node (node (lf 88253503491431971867082756) (lf 756690506821730332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 1144016568389992506) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 129756331606096) (lf 59930162274341) (lf 59930162274341)) (lf 70927023841393))) (node (node (node (lf 9961448981879698046982) (lf 3195179) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59927477755949) (lf 1116978477548830748) (lf 59927477755949) (lf 59927477755949)) (node (lf 4899528773) (lf 1466487) (lf 4899528773) (lf 4899528773)) (node (lf 8255299691) (lf 8707800060372300988486) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546503) (lf 3162463) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 8486403086197690269736) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 103363622961166) (lf 51132995510293) (lf 51132995510293)) (lf 2007219)) (node (node (lf 86440483642843358226989070) (lf 837768491234181172) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1126004373065261234) (lf 9297996778346138517550) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105181121531399715726917660) (lf 11811553322) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 68727329366109)) (node (node (lf 125906229502117) (lf 9297933718055750565916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 105560633245760) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 140753327095916) (lf 134706081079461) (lf 134706081079461)) (lf 70926620958785)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 11745419399) (lf 7379535384781250838556) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 1135017065582428232) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870068535266394310) (lf 846764694902751264) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570256915) (lf 3326269) (lf 5570256915) (lf 5570256915)) (node (lf 131403519221927) (lf 9298059819944828796958) (lf 131403519221927) (lf 131403519221927)) (node (lf 745539) (lf 12616958003) (lf 745539) (lf 745539)) (lf 1957999)) (node (node (lf 85232590831888008332066826) (lf 3342701) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123072213014) (lf 1116985074618597416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641372183) (lf 122055723565076) (lf 52232641372183) (lf 52232641372183)) (lf 16980582645)) (node (node (lf 1318945) (lf 837753101091291160) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 837768494254080052) (lf 33538661785629) (lf 33538661785629)) (node (lf 139652943757470) (lf 140749300564016) (lf 139652943757470) (lf 139652943757470)) (lf 139104127525053))) (node (node (node (lf 11074183301) (lf 3178773) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222821) (lf 9371846795140289593372) (lf 101716705222821) (lf 101716705222821)) (node (lf 1613893) (lf 1135023662652325972) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1044931877552914474) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004497941) (lf 3260743) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477615) (lf 7822194198753371848744) (lf 4362477615) (lf 4362477615)) (node (lf 1630351) (lf 14898937907) (lf 1630351) (lf 1630351)) (lf 62129856946225)) (node (node (lf 51129237069845) (lf 3539315) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543157) (lf 8412580083304722071596) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 129752707727386) (lf 14295834777) (lf 14295834777)) (lf 2023639)) (node (node (lf 105563922088092) (lf 9150296715071022415900) (lf 105563922088092) (lf 105563922088092)) (node (lf 139100905971885) (lf 7379562422871689527354) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 130855037943876) (lf 15369789603) (lf 15369789603)) (lf 141304358887647))) (node (node (node (lf 598023) (lf 3440927) (lf 598023) (lf 598023)) (node (lf 90068884478223274941366282) (lf 85769423945756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687899719) (lf 1144052852273938528) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915945) (lf 7674737355146901635140) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318457409704) (lf 8486340035802906968104) (lf 97318457409704) (lf 97318457409704)) (node (lf 5839151123) (lf 1112516661644951578) (lf 5839151123) (lf 5839151123)) (lf 111225344864161882050265136)) (node (node (lf 846764701413228692) (lf 3383707) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1531963) (lf 94565516967980) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 11006197796) (lf 8255135771) (lf 8255135771)) (lf 8389615675)) (node (node (lf 88255274414894044026257412) (lf 6420241642551826022428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 9298185936127558189114) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425541) (lf 127558113624156) (lf 128108474425541) (lf 128108474425541)) (lf 70927023808609))) (node (node (node (lf 11745353871) (lf 3326251) (lf 11745353871) (lf 11745353871)) (node (lf 130304812916909) (lf 9372062967922403770396) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874309) (lf 16577052686) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8560280156475442823248) (lf 1941613) (lf 1941613))) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (node (lf 64325524299813) (lf 954855486422417448) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832804051) (lf 120955809267726) (lf 14832804051) (lf 14832804051)) (lf 2056403)) (node (node (lf 88521357615247) (lf 1144013269854871604) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 9150485876150976970798) (lf 1548349) (lf 1548349)) (node (lf 14832795804) (lf 13959299114) (lf 14832795804) (lf 14832795804)) (lf 114852675792889672658288700)) (node (node (lf 8412490009117514285188) (lf 7822203199355556839452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567457) (lf 1116998268758130752) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074085041039229092) (lf 8560081961807954444302) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 116061638510494949099438144)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 837755300114546716) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 9150611991234194735176) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870067985174806694) (lf 8781587015776552484896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410598) (lf 1134993975838244894) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448837) (lf 13154803780) (lf 5436448837) (lf 5436448837)) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 3260783) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 783720899605282860) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248573974) (lf 140747421515796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549845)) (node (node (lf 35736342749209) (lf 1143997876692451352) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714816837451367415836) (lf 9298023803242437673012) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329681) (lf 120958896275516) (lf 70925010329681) (lf 70925010329681)) (lf 9335178535360133824700))) (node (node (node (lf 122887) (lf 3293461) (lf 122887) (lf 122887)) (node (lf 828759099802173604) (lf 8486457122796149047324) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 97926090784102505085681668) (lf 9298276023513268551766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 1153049056546455594) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83417800140907063963435012) (lf 3195211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 8486276985408123666472) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 15570108467) (lf 1712209) (lf 1712209)) (lf 70926084202577)) (node (node (lf 51131384602653) (lf 3424633) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543129) (lf 7896107278036934131756) (lf 4362543129) (lf 4362543129)) (node (lf 117661972889752) (lf 10737762336) (lf 117661972889752) (lf 117661972889752)) (lf 113643749955258445950943288)) (node (node (lf 2885984291) (lf 6420223628153316507676) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808194401697948) (lf 900822186498523194) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731139264581) (lf 122059079008326) (lf 57731139264581) (lf 57731139264581)) (lf 140203773386943))) (node (node (node (lf 598057) (lf 3195173) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 8486529180390187106332) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 1144039658134306916) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425576) (lf 8707800059272789360708) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2080579607) (lf 3424599) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 7379562412976084877352) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1112516666208354398) (lf 14295916691) (lf 14295916691)) (lf 1007733)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1026915280557473836) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332555767837) (lf 108862657576996) (lf 53332555767837) (lf 53332555767837)) (lf 17114816699)) (node (node (lf 99517413499043) (lf 7379472334386467536924) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 1116994970223247418) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 127558247841886) (lf 125909316706469) (lf 125909316706469)) (lf 70927023611969))) (node (node (node (lf 663567) (lf 3391797) (lf 663567) (lf 663567)) (node (lf 1062952877965025444) (lf 9297915704756752678942) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13490512069) (lf 10737836064) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429613) (lf 8781695128555888640080) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520954929301) (lf 3391845) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 963862686750916648) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 130851414065166) (lf 117112149942421) (lf 117112149942421)) (lf 1728691)) (node (node (lf 122606352326807) (lf 109958679560259) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311931) (lf 9298122879135705120814) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 15838576682) (lf 1826911) (lf 1826911)) (lf 141304224768189)) (node (node (lf 1368103) (lf 783712104586002460) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 9372081002112122585152) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074085041038983332) (lf 9445777882225291624468) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304224751809))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 7084360458003596869660) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 9150539933640156676168) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365639) (lf 8560172040397571784730) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 663601) (lf 3359035) (lf 663601) (lf 663601)) (node (lf 61026049810471) (lf 9297933719155262193694) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012101) (lf 16577232932) (lf 15638012101) (lf 15638012101)) (node (lf 110016824868412175078228012) (lf 9445795942803289505896) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12416458905) (lf 3211625) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 1134999473396383784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 9932455956) (lf 14295802005) (lf 14295802005)) (lf 8121131093)) (node (node (lf 105014032031887) (lf 139646433361931) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 9150611976940543574062) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 108863462883376) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719069))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 7822320292945868685340) (lf 7046766629) (lf 7046766629)) (node (lf 9445602264933595480224) (lf 1117002666804641864) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273498665) (lf 8781695102167609573408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1116979577060458526) (lf 1450033) (lf 1450033)) (node (lf 7315628109) (lf 16577511494) (lf 7315628109) (lf 7315628109)) (lf 13503584176538450182190)) (node (node (lf 102265051635858) (lf 3441009) (lf 102265051635858) (lf 102265051635858)) (node (lf 1564839) (lf 7084387488397454164012) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 103364428267546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991351)) (node (node (lf 88521357631641) (lf 6862900449926877265948) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021037) (lf 954862084565925940) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313249) (lf 140750105870396) (lf 70925010313249) (lf 70925010313249)) (lf 69827243663455))) (node (node (node (lf 10134610055) (lf 3195163) (lf 10134610055) (lf 10134610055)) (node (lf 25841543503907) (lf 963856088607408156) (lf 25841543503907) (lf 25841543503907)) (node (lf 125907571875973) (lf 1144039658134208608) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 8191345257408394657840) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583834161) (lf 783718700582027304) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 16577822828) (lf 7583965257) (lf 7583965257)) (lf 70926084186193)) (node (node (lf 103914386186389) (lf 3187075) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622745) (lf 9150485875051465343020) (lf 12416622745) (lf 12416622745)) (node (lf 6241869907) (lf 114359947362336) (lf 6241869907) (lf 6241869907)) (lf 17249018089)) (node (node (lf 1351717) (lf 756690505747988508) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9371846811632964010042) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 120960238452816) (lf 59930430971941) (lf 59930430971941)) (lf 9408965512754617893054))) (node (node (node (lf 352267) (lf 3375401) (lf 352267) (lf 352267)) (node (lf 59926403964965) (lf 1035913683719208988) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 1144050653250650224) (lf 1646665) (lf 1646665)) (node (lf 7315742819) (lf 8781641078763290329156) (lf 7315742819) (lf 7315742819))) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 7822320299542938452008) (lf 1532083) (lf 1532083)) (node (lf 51132995624981) (lf 90169483231246) (lf 51132995624981) (lf 51132995624981)) (lf 2056437)) (node (node (lf 52229017165839) (lf 95665028358190) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559963) (lf 1144008871808729132) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718491165) (lf 129753378816036) (lf 68725718491165) (lf 68725718491165)) (lf 70926889492573)) (node (node (lf 125906229469349) (lf 8486276978811053899804) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 900825485033406528) (lf 12819226783) (lf 12819226783)) (node (lf 134705812644005) (lf 130857453863016) (lf 134705812644005) (lf 134705812644005)) (lf 70926889525313)))) (node (node (node (node (lf 286731) (lf 3293443) (lf 286731) (lf 286731)) (node (lf 15503532199) (lf 810733702350274588) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 1035937872303882312) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777123) (lf 9445669799132769419290) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 8486403080700132130846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 745549) (lf 12013928496) (lf 745549) (lf 745549)) (lf 138554371768492)) (node (node (lf 32437539397651) (lf 3244397) (lf 32437539397651) (lf 32437539397651)) (node (lf 516153) (lf 9150611973642008690728) (lf 516153) (lf 516153)) (node (lf 9003002017000365523092) (lf 108861583835156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566517)) (node (node (lf 8191210140627843104918) (lf 783709905562746904) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 7084387492795500675124) (lf 68723839311925) (lf 68723839311925)) (node (lf 12913288357932669026390) (lf 127555160834096) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 141304224522429))) (node (node (node (lf 2483200005) (lf 3391763) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 900805694897848348) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 9372062992111659581512) (lf 581699) (lf 581699)) (node (lf 66527500755017) (lf 7674737337554715590692) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29139004465171) (lf 3162439) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695688749) (lf 6862963506918730334248) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712271) (lf 16577593424) (lf 1712271) (lf 1712271)) (lf 62129856946281)) (node (node (lf 33537319477275) (lf 3391859) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 837764096207568940) (lf 2023591) (lf 2023591)) (node (lf 14430052505) (lf 120956614574106) (lf 14430052505) (lf 14430052505)) (lf 2040055)) (node (node (lf 864779649745649816) (lf 711654509474201628) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472877) (lf 1116991671688364084) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976316379168) (lf 122058944790596) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304358985967))) (node (node (node (lf 13356032135) (lf 3326235) (lf 13356032135) (lf 13356032135)) (node (lf 58827831877675) (lf 9371909845535072895004) (lf 58827831877675) (lf 58827831877675)) (node (lf 1026937276696404100) (lf 139646433362016) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108807751488355205487591464) (lf 8560172059089269456956) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 9371756729744811786280) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 16577839214) (lf 1728595) (lf 1728595)) (lf 70926084153393)) (node (node (lf 121506840682645) (lf 3416479) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 9150548925446248644652) (lf 16711688377) (lf 16711688377)) (node (lf 8255168603) (lf 129753110380576) (lf 8255168603) (lf 8255168603)) (lf 9445854497302812360888)) (node (node (lf 88255274414894044227608610) (lf 9150341751067296202780) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 8486529196882861523002) (lf 4228341791) (lf 4228341791)) (node (lf 64328208785445) (lf 130855843250256) (lf 64328208785445) (lf 64328208785445)) (lf 70927023841377))) (node (node (node (lf 96217938911367) (lf 3244331) (lf 96217938911367) (lf 96217938911367)) (node (lf 59927477723173) (lf 1134992876326748188) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 9529876494) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960491) (lf 8781587036667273412678) (lf 7449960491) (lf 7449960491))) (node (node (lf 14429708439) (lf 3211615) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286629) (lf 900812291967615016) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045589) (lf 107761669537806) (lf 64327672045589) (lf 64327672045589)) (lf 2056439)) (node (node (lf 86441664369572614550798358) (lf 900818886352863243) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224227824150620029082) (lf 864786793483468846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121517887267174711324) (lf 12616957994) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 68727329235005)) (node (node (lf 125906229436549) (lf 9371720694350722990108) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356260897) (lf 1116998268757999680) (lf 35738356260897) (lf 35738356260897)) (node (lf 130307497435301) (lf 140753461313646) (lf 130307497435301) (lf 130307497435301)) (lf 70926084087873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 7822257242551085383708) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 1144024264971386952) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266394278) (lf 999887084515049504) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015240155279) (lf 9298122870339612098590) (lf 105015240155279) (lf 105015240155279)) (node (lf 876611) (lf 12617932860) (lf 876611) (lf 876611)) (lf 62129856929895)) (node (node (lf 85232590957989897477251082) (lf 3162479) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515699) (lf 1134999473396514856) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672326) (lf 127553281785876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16712114405)) (node (node (lf 2214846493) (lf 900803494800850968) (lf 2214846493) (lf 2214846493)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 107764756545596) (lf 53332690051153) (lf 53332690051153)) (lf 9445872513900345131228))) (node (node (node (lf 13221666949) (lf 3195157) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289445) (lf 7896161312436369653788) (lf 128104984289445) (lf 128104984289445)) (node (lf 55531042054213) (lf 1135024762163822678) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 1044942872669356074) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46731190542357) (lf 3293511) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703087) (lf 7895981175048344272936) (lf 7583703087) (lf 7583703087)) (node (lf 1958111) (lf 14899634270) (lf 1958111) (lf 1958111)) (lf 70926084202601)) (node (node (lf 51131384569883) (lf 3252619) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639465) (lf 864785693971841068) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 130852219371546) (lf 16711852185) (lf 16711852185)) (lf 2039929)) (node (node (lf 105563922088088) (lf 9297870667660967264284) (lf 105563922088088) (lf 105563922088088)) (node (lf 139100905906333) (lf 864793389479493690) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 140750642741316) (lf 15504007331) (lf 15504007331)) (lf 141304358887615))) (node (node (node (lf 2751668231) (lf 3490079) (lf 2751668231) (lf 2751668231)) (node (lf 90068884532267570048622602) (lf 1116978477548699676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12027736550504451858498) (lf 1035953266137808996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136904835899561) (lf 8560181070686570725444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961004) (lf 837761897184313384) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586579) (lf 1112516663926652988) (lf 6107586579) (lf 6107586579)) (lf 111225898279995991998988336)) (node (node (lf 990895282853224602) (lf 3408255) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 34638710399019) (lf 1116987273641721900) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 96768029491236) (lf 1810525) (lf 1810525)) (lf 8523833403)) (node (node (lf 88255274414894044227608580) (lf 6641602571436743295004) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 1035930176393625658) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425509) (lf 129757136912476) (lf 128108474425509) (lf 128108474425509)) (lf 70927023808577))) (node (node (node (lf 95668115988614) (lf 3359023) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812884133) (lf 9372080982320913285148) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416069) (lf 12013699092) (lf 5436416069) (lf 5436416069)) (node (lf 68727060930667) (lf 8560289163674697580624) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2214797333) (lf 3440993) (lf 2214797333) (lf 2214797333)) (node (lf 64325524299797) (lf 954855487496159272) (lf 64325524299797) (lf 64325524299797)) (node (lf 14295916741) (lf 122055320911886) (lf 14295916741) (lf 14295916741)) (lf 2056371)) (node (node (lf 105014166282395) (lf 105559559266368) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026805) (lf 954858784957300782) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553297895580) (lf 14764703786) (lf 138553297895580) (lf 138553297895580)) (lf 114852565098911132447113276)) (node (node (lf 8412526037914533249156) (lf 7895990175650529263644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862534689) (lf 1144019866925006912) (lf 70922862534689) (lf 70922862534689)) (node (lf 8707908163813707907236) (lf 8560172033800502018062) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304359002361)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 9150422815860589019164) (lf 2751782949) (lf 2751782949)) (node (lf 141300197630113) (lf 9298185943824139583560) (lf 141300197630113) (lf 141300197630113)) (node (lf 1908841) (lf 9445669802431304302624) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082833550) (lf 1144001175227203614) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241787981) (lf 16577495108) (lf 6241787981) (lf 6241787981)) (lf 69826572574767)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023609) (lf 6862999537914772619308) (lf 2023609) (lf 2023609)) (node (lf 14967038163) (lf 87971265249306) (lf 14967038163) (lf 14967038163)) (lf 16980549813)) (node (node (lf 6509830175) (lf 9372062965723380514840) (lf 6509830175) (lf 6509830175)) (node (lf 95509714830349899516968988) (lf 7822320306140008218676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332689952801) (lf 122058407919676) (lf 53332689952801) (lf 53332689952801)) (lf 9445872510601273245884))) (node (node (node (lf 581639) (lf 3326229) (lf 581639) (lf 581639)) (node (lf 1044931881915957412) (lf 954848890426392604) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 97926681079912863791333380) (lf 9372081014206750490710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 7674737344151785357360) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83418980732527781374738436) (lf 3244363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 774711502401011752) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 15570722920) (lf 62128917192781) (lf 62128917192781)) (lf 70926084202545)) (node (node (lf 51131384569877) (lf 3449251) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120705081) (lf 900814489917128748) (lf 8120705081) (lf 8120705081)) (node (lf 136353804877976) (lf 96767761055776) (lf 136353804877976) (lf 136353804877976)) (lf 13872528070710259515448)) (node (node (lf 2886000675) (lf 6862945485923151052828) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808194401632412) (lf 8486403096093294919738) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162520133) (lf 127556637229126) (lf 59930162520133) (lf 59930162520133)) (lf 9445881521099734106334))) (node (node (node (lf 4899282969) (lf 3227941) (lf 4899282969) (lf 4899282969)) (node (lf 26941055131685) (lf 1026906484464451612) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007083520135) (lf 9298276031209849946212) (lf 127007083520135) (lf 127007083520135)) (node (lf 1049465172316979368) (lf 8781587035567761784900) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838675991) (lf 3490135) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 864783493874843688) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 1153057309863182440) (lf 14430134419) (lf 14430134419)) (lf 958563)) (node (node (lf 18144022454287) (lf 3277185) (lf 18144022454287) (lf 18144022454287)) (node (lf 67623924883483) (lf 9150611975841031946284) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057741) (lf 114360215797796) (lf 68725987057741) (lf 68725987057741)) (lf 139654890217658)) (node (node (lf 125906229436579) (lf 7822194192156302082076) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114341567) (lf 1144016568390123578) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 129757271130206) (lf 134706081112293) (lf 134706081112293)) (lf 70926889590897))) (node (node (node (lf 3288604687) (lf 3359031) (lf 3288604687) (lf 3288604687)) (node (lf 1433647) (lf 7379472335485979164702) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 12013797408) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630988) (lf 9445777915210640457808) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10805780631) (lf 3359079) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 9150548923247225389096) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804037) (lf 140747018862606) (lf 14832804037) (lf 14832804037)) (lf 9224480056518695862450)) (node (node (lf 105014166282383) (lf 7516979211) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 1035923578652721198) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 15972810794) (lf 53332690034775) (lf 53332690034775)) (lf 139105067180253)) (node (node (lf 3154452519) (lf 9150368772665060474908) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288176160) (lf 954873078608461896) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 6936696432321592819738) (lf 1892455) (lf 1892455)) (lf 141304291885304))))))
set_option maxRecDepth 524288 in
private def p30998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ca403c947100d23064a38916917f251c47646e3926a1b8a45ec9330dc522ee49886e289b3234426c449b9182126a441c8bf0935220645e849a9083230c24d48339176126a18ac883062920c6440831481cb210407240979062025a417c833012d20364178096802f203400b48099012005a409c813002d203e40780169017202c00b4807900e005a7c4c42d08f217140168f77894a3dda750c7311d413c1e1a98f069de7194c7794ef18e663bc2762c7331d89091639982449d7f11e475f47bf8e621efa1b9c2e706e50dc617383708f8f1cc43e347c18e621f023a7c72f0e9d1f1639887c4814b0bac052430985ca0c2230cc7330c311876399861c8c2b1ccc30a4e8f8e663a3a30bc7330c2d186e399861a838b0ba40e245278e6a149a478c91f11e10bfe198810105fe033a7c3c47d1e493e160ba8123036a007c04f840b083201dc1498330924323cc4904f838baa179437f4f8189fe11427bfc7a30d493df601a81f49ef7102c14c82d89ef319943524f77887e3dd676486829043225c4104ea989fe00e42254239862a1b8c754888083f708e419841f383f600740f94f738e361e727b8c18506613d6e7ad8d46914321cc4264885862a22844424f6f8e8e150a423c949108d3b0e2a186631d86196a3a2c74510093db66a08d2702623672728c0390899393672687671ca13dae1318d6e91cf239c48f88a89ed301440124f679ba604dc6984f6582ea3cd27b1c7710d093d3624484cc90d73d344354f519ea204227b0cf61025e04f46974f619a9204dc68f4f5f8b4e15b21b7c2e706dd0db6173836c908b0bb406a4835908a02fc4a38834920724fc4814e3b89b61bfa497c92f0dc5383e70783591c753d7601081f490af23ec42b4f5b825e34b27acc3591ae93d5e2b58f5591c62322486c90d1292232241bc949106d3d4e07981b69ea30ca42104839926e20e247bc93d11ed3d3e4228f4d928e228a46ec93f11b91d2620e83310e9220127a5c14f0ae93d2637486f30f393d1e3ad836c9e8b16642b64f4386b235ca7a0c2ff01a93cfe20e81b69e7b138c2b74893923e224a79dc4ff0ae93ce6281857490b3247c42c48e39292238a79bc74710053cd604d81229e6700b42e482271213242421f4f3182a206e2425c91f10951e263be87890dfd3cbe081850701a13cb613882d09e57040c283809b006e0342794c747100923a6342891311d11076207841d06613c9e17582e900493c9601b850b08953c8e0bd817f0661244e47989129e4300e42274eed8e620f9477647c38e621f0a78fc2e501920d1c184436b85ce0daa78ec10303713c6e18e831903252316462849a92a72294464436b87c60daa40ec937103924ae49589529e332524486436585c204341b24f1785c20d92777c95512a50fee77783fa9e2b1cbc1a9874e9e2715440b58114914b25244524f11915e242a787c8ed128e231a443c955110d0fe644d83f89e1b040c0684f0b884a0ca40844f098ba61bfa28dc0e309a2146a775c72f06a63baa783c72f0cae1d3a782c72f1dd53c0e27a86fe9e031c7c1854eff827e34ba17dc2df05f53bf639887590f7d23564a788d49df701f467a4ef985ca0eb41a1871f061124ae4aa893890d324ac434489d913a24f649f893c861b0b941864ef790d224ac4a04ef585ca0d0c1844e1790fa24ea700c50301ad227e70083591c2d205640a889e908724fc421490592562412779c72f0e2e3bc418d874e925b1cbc38c83490e9d205e40b892d0dc53bc62d986189ddf226c43ec94f10f93bb63ae87c290ff205c43f831491ff255447f4eeb8e2a1d3a494c92b12513ba637b83309dcf1c8c1854ee585ce1cc43ae86fe9dc711c46d442a18e5616c4150430785ca0c1a185c2e506153b866ab8edf9ada099c6c8436385c20d8a765cecb1dbb01f403d8d889db7339c76cc07d1abd23664aa88d89d431d643e042a188aa183214fc29f064e0a82572c103029e06e210dc1c1043520ee48f883a8f3f0b9c1b686ef06610c1617283048f371e7c373879a91330b9c3ad83708e3b0b9c1b545fd8e3a1e72200cce5010a33ca1e3c3c708020c5475088988bef1ccc10985b70c2d10ae2fb86e90bf9109e2158319084d2b8e5728adf0faa2b8a76bcbf3189e1fac6294c6597ea31943e88c669dab053c769c50b0ae93b4639085f29d9f0d441214ecd8836103419849099156192c408c81112113b2e679808719d53b2648788a7926e229a1a5c34b04863b1e19384228a3b1cb428e4245841e186a11fc23f06360912762c2170b66185a761c3511d29095603382549d83251c4354ebf885a12942e2802d087d3af625285c50d053aee48f88e69d7310b42e6843e9d6f10b425285cd006610fa439c81110e53ad6019842d087e0754759c8ab10c723cc4314eb1895a12bc152486d929221b274cce9910d93abe337828304a93ab628c8eab8dc6236c754c94f125d3a9e42d88af928e22ba752c6b50d053a8e33586829d43255443f4e9f84e61a42411c94710453a764a388449d37211c74cc9491049217e49b885e91f323ec47c4e9789a2146274ac733041e0cc20edc1db03d20092749ce9318c218e45894e938c42189c58a4e918c4218946134e8f841e185a746c52701d2150a620ce8d188218a46214e8d8c6a188c6244e8b847608cc1984e898b62182a39dc7270e75) (ReplayFast.packedGroup 6 0x41ae047854b1f3d41a613384a10d8619ac2e386830e72419e4328914920f2584332904a8ca3203441844478916119c6cd8651004e00dc01c84471a1635bc6ac81bd1b42089c0338d99007e10bc483825d04ce1a446d146519b42122c328850708a216ec83484671b3635bc6d180670bde35640de9067010a3502833c2270056366401f842f0a0e366c0818845116241d2422c85d1012074c04588448ca341ac32850198f1615ca801c5ef203132662f78f808ca319446d04c95912e04a2483c07d19da12ec6d28961116222e442e880910423f6c0e64739837a0742328d0690916119c6cd8d411a1635bc6d186510d7241ca328cd99007e00a40338d9b085e326464a8c971936419c247849f1b3a3e0427f85bb0bde356479d8573037a089c09581450f161dfc6938da7206e023c26788091016206c45889071092018422c845b0ca2046407c80df0c02181439c9002a0cf366401f806700fa33b425d8da50cde419c4b084cb20ef22cc465506988ce41a283ac96120e7369403e84bb19d941c62a58880a0df12ec6d25067885e180c4b088b1116e220449090670d413f560478fd4a0db232c265506b810a366a834cd9b1b4201f46b786c30942019c3358ced1b3212ec217803f1b4a258430188b1116e22bc7fd8921118e1a8426590678b02419625c8d9ea0c700cc4358eb9894a3ae2830c825114a10f282fc1891e6941263919048a0bb3a5c420505b9fb2046282cc6c51f1140b6135902ca0af141c243844aa05b1994827902ca0ab3acc0e850539f9210fa828c8a5087d413e4898840a09b19ac419504b9166220a824c1ed060d411e3358880a063141c81850458cd6098c12a50438cd60952820c4a309da3f9c4739026a07f0cec39e4f778b8a3dda81ec86b087d40ee252843ca043023c81050398eba0f943e04fe780623f9a74cc28d1d3140de2ec85eb0dfd40d675d849a84730f4c1038607047120ae490882aa06713fc818c47d089540be2f481f6a05b1734752c6651d4940ae1a38308a053079c06950278b363f32812c1490136049a811c44b089a17547e741df83be0092810c1631e83154408a4105820a3d0280fc66f04a93dc60c38f70a03b049c0c38896a037154c2aa84f311ae22f280cc27303e5405e268851909e6235446d501587ca1d741b65013806e4046283844aa01f00d4183500d89c6035a49ac1491269402e28f84e0a013199434e8682a00f17bc74f50058b3215a2801c35d06be08e2800c50301a5115e30184569fff07c40fa85ed06113ff63c586929f2719bc0de8f929ff719bc4404ff98b7610fa7fbc03501a13fd601181f49efb17bc72840d99efa0c22069c0d90036034a7f8c5ed0bb63fc2476c77f0dfd174648088ed0ba13fce2ef85d31fe315e42ba877f1e053fbe1f088969e5f00dc797483d90e620f27f3c4a31fcd3fb63c286fe9fd71e2c3464fe98b9210fa7f3c4ed08793f9601c85ef08a13f8e40288031fc31d643e34fdf87ca1d743e34f098bbe3c227eec50708a13f6e05580609fb3212c24d4fd7846a0b6a7eac5511fa7231442781149fa316ec3484fcf89ee141437f4fcd8a8a15aa7e5c4591f9210f27e2c5c908d63f127e4c8af11453f1e2e48479087d3f1621f8603114622bc22d4fc383ea3f0620581c105493efe2f186909f7b1d6c205841f06de05143cc4fbb8bde1a427dcc8af10313ede2f086909f573eac7d94fb59226203a7d9c08f026a0452076c0eb01da00927d8c08f02293ebe0bb81271f5b225c2bc4e9980da3a6412a4fab9e9e3cca7d4c1bd04a93e9e4518fa58a9620ca7d1c0ab03993e8674d806c9f3f19ac0de881311893e76236843c9f3709547ccc8751189251e0e189469f2f107c0db4f9582823cd27c9c28d04a93e462a288c49f1f07040124f8d8a96045a27ec4fd0dfd3e2e20f82d89ecb00dc2284f47828224d22f8c5dd0be21bfa799c4ed088513662738513012213622fac6530b6617d2789c8150dc53abe3da880085ff00d417f4e9792421a8a748ce9d0a96046400988329d1b152c744c08f02312586301845a92bf116c4aac6a3129f248445b494d806e142c22849499d160b62080c0fd02020cc24a3c5d7127f183c2dc4937883e06d249ac09b01a124ce1408256926308dc16d4909885a2422497c4791e65247e39a8e8c8a371cb428d491780ca3c4a129c06704a5096603382588e571cac744460d8e561832305c72b0c1510f6216843c84b7019c12d425780ce095a3d6c0671d5d11062168440888710b4221443b885a10ea21fc42d087d0d8617083608a2f1cb428b45198e5a146239fc72d1d2d1c9e393873e8e871c9c3a1473d8e4e1cf23a0c7270e811ca639487ac8f571ca43d5411b80ca046a089c065022504660328118822f019408b4457885e115a22dc42f08b50be63118e90822b019408a42df85be0be2036c06300d91166217845891f705047b2489785ce3d1a18ac93f0629025e49f809681cb225c0724813912e204a44ac897112921d644b887490cb225c432484f912e213a41fc897107d20b644b882c9103252444048099292202242ec94910b920be47d882e91bf23ec46f48d791f6235a47ec94f125d20364a7880c91e7253c4a648ed929e23f2444c94f111121de4aa887690a3255442848d191e62582461c91f12bd202e49b880a916724dc4594833928e)) (q (ReplayFast.packedGroup 6 0xefa3b9c7550ee91c2e38587550cf21dca7b0cf611ed91cfe2c3873ea0571c94066902a8e7b0d0439e516b91b2252a8b4c0ef0325459e431880e8e131c2416f51658686458e38f830682ab03240aa51619a7a099c6a7515f80fa33b27dac66b037a3ed4341475387d21f12394c7530e5145761f08372a0d700bc83542539d823a7412b82530932004408c515b8f1e15e2196c32d054945663ab8728a2af0d1439181e7061545561a48308a2a70d2438c8306a2a31e34349514f921a1a128a6c7950d25452e45388829ea30d340d68f50a293120426648f5905a23d274dc16b122e3a6c87647ad837a1eb23c9c7930dfd024e04980dd0229451e0258024a15f19bc85751458ef61bfa8a1c3470609411e24f9046a283010c4b04e9180ca0d643378e909eab3d542b65073a0e6132a89fc29721153d7600c8f5c92ab255488d513d90ea248a89dc5b30c293ee67dc8060a27303cc0d74f3188263cc224ac4950026125c8998359226f213489ac87304b144ce1ac8137023144c604f8173024544be18081f0a25b051c82f512b829a105c1e1510d8cde4432894c5ed0bb61bfa324c737125a193c324821d0b7607ca893c03d007e33bc892c4b51b51448e24e8fe712a6425a306c2010b6218321d7c3af0f3541663359058a2430194335826906b2126c420884b10e6046400890b89d7300cc75c88ab10e6244c2e684a5037a099c3358eb521721a1c17683550ec20f0285dc02d08ee42ea88fc48709fe112288ec2970526422c79181b6a23700fc22d51198ec219fa88bc43d11ce15a288ad08b036d444e2f1868ea2231e343474fd788223f5a39fc0e30e7d443e3a38540a01f034c04d87190692403c068510d8f461a82885c22d1dee1d02884c63b0e81441e26884f2884b0d3421241c98392072c1cf4f0b869a3c2a882c12702460f8c1b65103804607da873c08f122d2c863ca87930be50fae1f587c4963f00e422849db87220e541c28b8e87032c7c1bd89d706ee276a1bdcb1f06f60e045904af1a1ce2bc43148aeca20309cc3494b41968a2d0431a8b469673129424e8dcc963f276458f838d164d0ef617382e507792cc61348d6c8f0f1e1c5aa84c7167d1e1e26284c916891d163c38744964b440459c8b2506ee2cc2880d101164e0e0c590510186fa0e3c58f50f3819a43ca344c15d03691a0634084910d11142e0a7850b006e035a72ac47b1ca943fe0a8878f0aed0ef60a884170f1e0ef287ec223161943ee25285c508ea10fa87cc863039943de21f8eb39d66075a87acce3011e3382497c42d125d43ce392830aa1e335942e68de4a1df372c24e8db0a1db010c0364e5588f211cc72a50eb981a2ba431c8c10a1bb161461550dba1ba436a81fc709207d43a63188a66a1cf190c3168c22a1cb18ac32086451625438e01a80cea1c3026406750df978228bc0868a90a1bb437486f86450c6e2c3a86fd0dd162a18fc62d50dd8c82191c31d8b0ca1b7436c86e8c1b0c7a309a86ec6390c86307286dcaef15e218d457550d98cca20ca86bc8a51fcd411e2a2888090ef019c823486790ee219a86ac04308b5434e75d8570a1a3049c7e98122a19f1e8c2c850cd86a20902865c41305ad43260a2812288b3010c22c50c79d1a030c1c1856ea18b1dc42b74fb38a963eca861c8e70add430620b81b8a17f0d64462887504ad42f621e88e70ad53ebe7d78122a177127421e50b98cd6096285bc03f08b13ec62a88fb0a16b1c1439d50b3842e185a858c0251e4e08441985031806e40c21eac3d50f5542be1418256a15b151424f8840a1571d5c78b50a981c6161c28e43fd87920ff2853d0a715e22bb43118aeaa14f429c31e86311831429e611862718393c3e2658f0f0b1d42963a3853ea1471d643e14f458a8a3d12850c77f0ae5326601c8c98920f10bc483509f8b2e132a84ec6032137192c223c811116d06066cd8447086a0604245509987d61f1a84bc5a30d7a132a84ac7610ae542463b086929f9b165c7e645598996156433f5089906641964858684830302140c04fd387c6225a0c0cd831b32127421684671fa601f46768d6f1a82367403390651a16040c8488181099623248448ffb20dd42262a585451a4e42246cf4181a12a12ec6d18da50d7a369c20f8747100a06dc401877902fe06043e350918b2e168c6cf8da703023e5a832c067093a10b47f388a30976369433788330a8a41927e9cfd31a823ce60a78f389fa700fc016849d085a119c03e8ced1936325c6b78d411a163f4c452843f212e42446938f85828a3e1284bc49d114a10f42718067085a19ac4408575028a349c2a890649fa7127445888c908b611642ff8fd31b4612ec6d2908f1b4e1af4265859d20c93f4e0338c9719361274216866b1fa64254265909702fe06040bd8d9f1d1616742bf8da711061d1c4538ff90cb9425e25c81b51b3e107c2ce8da6a12b1acc8374fd3893a10b409581451a4e12ec0478da50d66132c25c8d9f0b0e15fc7e95093828a15d2848cda30b76019c0478809037a3a7c6ac508f883e1d1c3c58804a11b011c766450d825615b227ec50d09f9422e08380ff066142260a0905ea10f126c75d8568a10b05040bc8f34a10705d40d850818e5e197283fc23704e60b6a223c447090e365a83ec181036941ee20f81b8a0f306f44045075883e0b6a839c833118d) (ReplayFast.packedGroup 6 0x1942a891c71216228c21e84e30436371c8fd8fe71b3634440a68f0c843715d42b981510ec224546cd417b92ca36246e691e9005a12ec6e78b390eea12d46dc89091b96199435a81651abe32bc655842d02fe05ec0ba81fb1a5a01942a891c7242a228c458843f223616ec2ff874d0092086a3a6cf230e9a19723bac4b91b91027e4b284bb1b9e36e46e686651b121ad48f4827f12aa181c0b28d5f195e32ac91b8145013e47641f081fb0aae09fc6e68d891b9e199435a81651abe32bc6548cad167235d414e8263208a1dd418d91f0a4af366c35a86651fce3b248fd5059a0b235d2284c50906060352354c6a90cb91a8e33286a28f6b1acc3da525591463ada929cfe711ce493a928c535037115664658558a49f152c27681350ad5493648684caa4971cd43988594a4931d842718576a48b0a0c33781bd1f35259623b8964a487220448c4965810e36448f489651b16491424e842d248e15149215247897236324b2cd9112ca491635984bb1b254136033904c92cb259425a8d8692cb364425d8d930cca12e46c6849d085a49142659247114622bc8e390b71a4a16142c3857f02ea05148ec88331fbe2592923c4b91b1a12743329245099616746ca842d2176138c87f8d830aea04ac0a28d250aa244846b65245893a10b446488c7114a471c85d8d2509c6424a921d09f119221dc6b652418c06192a91fc14d0602034a91ec771026e15b291dc74d066148e62718511214948de0ba90c8922b09b448a5235a0560c2438f8576a4671e3c40252319fce345a917c3db084548b61ed829ca457129421f8ec90d0d485633288809d5b13ac2728eaca3d348548f4522987be1f12912c4f9244947e6335826923f1489e13f86aca1a7434c4545225813a402a911c7470cb905a60b48590a44319ac1318684a38b019c8e24ffb80ca3fea909c34124261d0290fc6650d0948760fb802301ad486e2dd843aa433035c01181f88ba316c42e8860aa42f021c6495215810e021469f5213902e24e2831d06324013a5e12988a29213180c2e286b50cca129421f8f75121222ac1548e969ff7152c7fd42318462132a822c66b1d463dd448580051d8241127eac0651fa948462e69022a41f15447c747b58b9a47fa0b2c0330b9a09ac7ba40f58f6a200a072c0331fd10116046804501ea059428a80e4a41b0d5412d520b87da0efa904c147024d481e25c8d4aa40b039c19851e78c063082075c0eb23cd480e3d08f78a40319ac1338fa8a3ff19947ba51fd8a9604dc890459f8b3e132a8fdc26d1ec547e63b486849d47098c75150898cd61ce48338686922b199435a9088912b225448a51f780ce19ac0de883310b607528fac46d1b7147c62dd827923e140b6216902ca3e70bb40624775850619ac13180670d6a10b41ba814b024a0d5485788731d8221b4420890b123215342a786830d0a3dfc2e5877484633fec46341fb846207ea8f8cff502520f84858483581ee4084096808f106947be03285511fb24082007c85f001e07428f6c12f224147ae04d814721c547a66a380831b11471e03291c6a3cf0f8c08f818ea3cb11dc6e5846b1b71077e0f781dea3c707cc77c82da9feb006c7fa51e185ca0ba40fc415782b646ec0ab51df803e04a28eec301029a476e20983c2a3b305d40924fad82ea05140918125003e3eb48ebc29702fe01da8eacfe71e9e3eca8e9c413083e369a8e8c41904760b6a8e7c2750f2a1a3a8e6c5c9037a408a8e5c2752299407e0de901ea3931ae4265501d8136407479a51c78aa220ca73bc4791ced47162a2866f1065470e01f91a685fb08d417e4e0d8a96151470651c18aa2058c08b51bf85d60b9c0934ff782063fda8dec795077d0bf617e81f2a377026c09451b98e460c1a8dbc3bb02860dca2fcc6e70de617e2840c733210146d68c081cca367053408081aea363061474551af8f2a05442bc51658c0644ce35b87a318c5415618081f2a04700cc82a4e91826e3a427d5c48720453bb60188faa93b73bf4776437b93b60dea7fdc4a121b13f160338ffa9f7b00cc7e2470988263ef226cc42f09b10cee19d8708a213152c8994495802a1252872c70522114166131905895e343945784fc780563f1a171c2731f7d025e1718096905f0b8c417480d85c62032799c0311e6540fe1ee903ea2b30f448ac460d8c4e183282bc03720ad42ae1e890aa9d1b04d47464f75894a3dd421f50f3875a4592783c34721e51c5e38b8f06a35b246435251ab8cde09628d4c41305b5036606c81f2a34f11ac4b051a592a610fa8d1c46d087d46860a28578a33f242c343519d8b32433a8cdc14102ee3db41ec81b2a33305dc20581b4a25f00d489751978bd23c828cac83b002d464e0a48f34a32311c488d518f92a6132a820c13b208146360a1836702ee04828c5c1790286048a8c4c27f00d9461e3018908a30b24f4445518388d23ada8c0c85f10dd45fe0638024a2fb15142b64775902e252c3ba5021825a4082834c02b20d145ee217916ea2f311cc48351778b761122834c22720d13f7601b8fdca2eb178488f5173828a3cea82ad055087d45c62368458a2df15144194f77885a3dda8b6c46f12c1416e2398960a07f06ac21243a7874e3fba70bc4b1096e1852384c7091c2e40fa7c7c06506b219bc82d4f6d81360482027c04f1f1d3bb63e28eed07be))) (q (q (ReplayFast.packedGroup 6 0xa1c0484187a32a4c0a048c08b0122023409488fd030a061c4188e8b06660894182810913194176070905ca3630b5c16a807707ba46c28ddc355031246ea94ed29d25ee4c946af52f7a53a4bdc2368fc926423ada995c09b24114ca61ac92fea5ef4a742368eb7114622bc88d92f51d6e22ac48985cd094a402497b5179807e45e2944c4a725114c9e7a68d4c9f933afc7e491c2a64b00fc7a68d65234e3f2475f53238ece49fa990c8a3115e446c9908267263d4c8675b88ab12261734252900920c64c7e7a68d7aa63b004412d531b882a201298cc6030d5e11cc11385c72136446a94ec4af1b553ee6239803f044e3ee44b04895a53a225434049d79e9a36c24c5c98b2286275a835c4a700ce41aa98bc34104594c561349292a6274714470917ca11b012484653118e3e0c32987c88b1e2d4c368338682a6170bcc1ac8a04a61305d409448a191423a228dec41304ea46f2983c4a11b554c168a18ba8a48311bc9205303805e04e417980bca6034a4c44a929ca5ff06f48d551378aa204cc1ac81bd0cde099489b8e88a5fb0bcc0ea52fb84ce1ce294fc269253d4be63358d7ea5ef418c6ba47b580661ed297ac2671ae931ee63d8c7906614bce6458c8906614bc60478133241d4bbe6b982651b314bb66ba82651b354bae42388ef0b214ba66448265192d461e2e49186a07b00cc81e901ea5cf352c2a28d48a5cb16942cb8d4aa083351c6888dc92082371a971c49d0946371a2d4c6cd1bdd167e26592e30b3e16a46f152e39aa64a2c6a54eb381ca172475952e18d9a4a2a94dc17525354b7e1798eb4a5bb1e8c35e859d189d4aae13a92aa80eb01d409452db92421a8296cc50320314b5e094812302860db296ac6b923cd497e3ca925e8f271e0c3c94ee98dde3ba2969c9e31346161c4f052d1829a0c041dc52cf89f60274068521986024862966caf1184e30843188aeea43300d490c52cb8226045c008849904b13e360358f8c87670ecc06a4f1d829a3c72964c4f509c10e960f98ff507494b1e11a822f0661486621f843d0b76138c90c52c58a9615ba961c179036d47567f388a9107613b48ea808f02ba3d4c05f52ad8f1a4ab28f1c27323c54b0685882150661015e0e6800900ae02f28f1c2370bc6478c88952bd86364af295fc68d22c6035295ec31905494aee04d8141024d046608c801104b14ae619782a4a56f09d434852b5829a104c0dc51938ed63d121f1d02523260f8c8e788970d19444613a9110a5670f6416c52b18ed615c2067c09b0282033a43ec14d10f94abe2f19054913b227420150cf8aa205ac8674adf96062c243ed8adea5331e8c2c743f183e20b5416d83db1d9a10921f7c3ed07e20fbc16c883104fe4a62913c5ff244d4aa614a92a89eef0bac7bb52ad882a3ca2955c41505b507c617282e903e124c620a8930a5530a6419852a5887e10f42dd84e325494a9e2718572a54b00d4138830102a6486292dc2270e71104620882d89fa7464c8128fd324b520661728818a54709c40a58ff502454a861e3839ea53f0d6485c801102254a763b483f5073d4a6e0a181aea53306fc82152978cca17143578f749cff1acc73f5295883e0b5a17fc14105fd4a4e3b4927685fb09c417e4ff78282026c7fb510b8682442a88ec413251a3cc4083911ca52323847a2528f8b9a48aa946c4131e594a2e2ce84ca90fb104c78e43f990fa0fe2944c76724ed4a1e11b9264a50b22a441d80c49cff1abc3588e7ea507126c75d856e9f4f3e9c7f352818ec215e293fc6650d6219fa93ec14f23e149ee33286af0cfd49e62a28568874b0e9409342ff81360bfa93bc6b1243d49d60798f30a0ab09c482a527389c63d1a932c41324c949c639787311005039e0dc80e70369477613891dc9d7b19ac75e526f8cca1acc342526d8cca1acc341526b8e8e3f8a934c897202a2002933c15d21d9499613882daa4c7179c38f81f2a4c3085c1524f038a023c0a92fc14b0af149763a38662a3d70c048f5525b829215ea92ccf070785495e0ba81b4a3ff1acc8ff517d8b3645f28fdc35904a5406e2a5901aa3eb051409250c589da151486251f18a0615da8ecc1b522730f641d18896a0bb20bc45e5059829e15da822c103029e15dc0d990f301a540b60a291d8820b00d40824f7785ca0352786c66d0a9e20ca776c5551d5503d63a380f492cb167460849158bfe4642484c1510aed20661a183308d6b172481142298d863dda10dc54b1dd905ee02d80be80e701cc4b284b523e9059689c8060813f0d64857407392ca47a42168b391b9a3624039801b02f609fc04f821b0976373c33286b502ca357c01a8d11045234b486488191b8d086e4b2877482f7006403b809f89723724013842d02ba05d469680650aa212ec6e7902d21b2357c4518035087a344427191d50436371a039c17b00e625948f48dcd1b1212ec6e78b390eea05ec13f82291a5a05d482c8dcb096a10b404f8dc711f6344440ccfe711461d368e28d7484531ad4332802d195232b421680650aa2471c25a88831102417440c88a31b7222cc48c86030c12181c21e843f007e42dc7bc8f7f1b96138c2e585110a2614543d487a71ba21b8c852888501e608a4030417ba3d2259459c8dcd1b1212ec6e78775005a05ec03b801f0e9a34b447d90c9024634446e3814324ad1d3635a8665085a) (ReplayFast.packedGroup 6 0x26363b087a10ffd2256681889108d212746a48fe7114e232c4c68d4f0d662254265498da3c602ca4c5c61b0c2a17dc18d86e901b1224604280b31a8611c44488d4d0d7210e445888b31e32232c8038d4f0cca12848e488951a9222f627f889d807211442dd90950cfd225625c92e49123350c8f18d4f094234f433780670bd208dc01c842f090e135c2278d4909c649746a987670b46421c41ec4b925cd20c6138893089af17a488f44d5890e198a059c4d7016610d426a882f995e0242406c83b0179135604280b309aa458426a880d1a7a09948e58d40901b135424e803f1f7a353468184691a92448c6a98747101a1e3498d44d5893a00fc7de8d4d1a0611a4019842f08a61a543da8d4f0cbe20f46a48d3d00ce20bc6a986bd2396350426a82f3174a224485d8ba7115614d443188311321224625c8d531a06352c2cf859d11924c1440480ad132120be7f5882f0b764b7c6a0483d8f6a353c24e8033224613b47f38d53115622a4431883b105e3504179813f018a20c602c81cc905f444495585bb043a408a32fc1bd1a79192e20a9232816702cc26bcd5f010a34ea059c21f016611c4042865f09ae353430186b9044e4c6421c8d4f116e22cc40888cb0c9616ec4178d530f52352427f8d3d04ca35043ca8572905f4444406cd4104ca34f226bc0850cbe114c34a84d722c1197e0428471005600fc2178d030cbe35341138fb9087222c445c885d1a7a019c0de8fa310251ea624f90968cbf114c34a848709ae353c35984a10cbe354c3a68d49223e16ec93687a79226233c3b1c4b90b3d197e681865f1a8213541798ba48e9b128484b890d2511197e1ba861f054e1f243a38415184e2fac328c33f113a1d0a26bcd0307c60fdc27f8d4102b63524179813f09ad1826243865e8bcb13fc80c45df8e8e196a26fc5e1222102ce0598d46887300fc82d40b3805600fc10f84531a2203dc7dc8dcb0872371c2ef83f71b9a4bd41fb8dcd094e04ec0598dd125121d9c4888ebb22fa1dd2059c3f71b9a129c05984e30eea04ec21790270e9a2382059c747082a32ac65783f71b9a121c22485bb0baa02cc6e48493100a14ec26f8788816735d42a284a7027610bc03391c523ee3e7c47080b3204d177e9768d111b360bcc0ad8dc70276372c4c585df1ba21dac1fa839f1122224c41c8911018a4a2427183e31b99177e6888d9b05e6056c6e3813b1b961a5415387c90e8e13545088a0f0bbe373436d85e1124e283449e90b48bbf19d413d4439890e34446558caf0d2a13fc88f83e3089616ec2f285d51b9a006c2ef8dd10d6218246cd84391b921e8c2d081631a5a052c79d416382c640842a892ea8c1304e4179826f0ed222522efc7470ae6150c29d877b01d21bfc084900b06320d347f144d5861a1c8c26a44d7890e178426a8a09098e283a26ad153061a0c141a2865d0dd20c6c30e4493a0161e2440244398ae6402c3c943f78bc24ada1f1c48707471784224435b92424432199c0851a850bbe66c8090843f350c0428daa830f023c1ac880b10de4bfa0b4c265265102466d5929d0122087c6e682871aea09d49718dc71a8e11b4019842f00ce19bc0b4854b026220cc45188e1087e16ec888868f030e37420b4c1bd0cde019c13a803f25c6371c6568ca91a8e11b40538033085e1a54696809b028e417c6e4859b0a8a47147e28883114622c4477880b087e446c85b80e109aa20bc2dd85cf0b821824888868f117a05a44ed8dd124121e9c1fb83a317e505a626a880d11b620c428c87a90b3615140b442879b36371c9718d47014e10bc6ba92ed00ce19bc14388a305de152c1ac88c510ea4bfa177c46d006610f4272843f0b82173c0de866f00ce32b4654842f05de220c17ac5450ee90bbe033813d007e10bc459880b216e0384406882f11b622f428c876326250a1e6ba92ed1b36371c2178ec1238a3a4497f8dc91a5a055e1aa818902ae417a10fc0911b564a7404a91cb1b99058623685c90c06089c84d91c2812b37346a3846d0066114c04a848b1b961724301822723863ee445b80f31022193428187370a8502566cd8d75037a4bb41438493091e32ac6568ca9007e11b4019842f066616ec2e985df06ae34b47ad835925fe21bc438885f114e22cc405884b03aa0744220911b216e022c0708095022e0bd4177821f09c6181c28881611062138447e87510dfd0d5e2818fd286674bb46ba8d9b07c634b47ad835925fe21c442591c10ee90a1e0538d9b195a32a401f846d006610bc6ba92ed00ce19bc0de8333087e40f481188ab11460a2c143822510e622bc403883325fe42dc08884d701c21942199c66f00ce029c6568ca908da00cc21785bb0b9e17041f18d2d06b24bfc4378873114e210480d843c812336ac04881c988da12e482041878ec23d7a048cdab253a37348e58d471b3600fc2368033085e35d403381bd04ca34446548cad195603dc09c82f31f72372c0c3808f1a5a072419981d510b6218476088af10764bfc80f911b018a0d541ab835b050e181c278809086670bcc01985cf0b8210e4199883d018907266ba8d11085e00cc01f8d9b00ce06f407b8187011e34b47dc8dcb05e604e46558cad195209942368eb50b9e1704199886f10e2207441c889300c2031427190191ba215cc1fa876103910cce179826525fe407c1aa835706b6)) (q (ReplayFast.packedGroup 6 0x35d404a8091008a03840c2803700ce00fc2178d5f005606f414583f71b963f7411384391f7216ec45880f30a0e2112145c045012202540708d5f030a4bb47ee802b0b7617846e584391d4e496a070cdab012f17bc7ee40958122011404a8357030a37346af93191b9606846e384a72632372c13381bd005632ac657803700ce00fc217809708ce0174283844f0b76175497d908910b61d9c8e288071ba2372404584150e8e124a04bc03f0056099c2538513116206f41ba866f00ce029c21790b70a9a3b044198807203e4bfc2a385490a96038404b828b261d153601f802b04ce129c28988b108b617fc98c8dcb1216216c9448dd1006e141c2438747089e19842dd821d25f5144e0de8067085e21b47e2880925fe152c0458355241234b21abc06706ad106e06b8023225d0d5e6d58dcd028e371c25383571b9645e42a2854b1b9244b46964357846e17a482a414782a63b4a04ac091012a06146e68d5f2632372c6cd842f028e01140d0c4871e4902560488045012a0682143c2370bd249720d0cd9b085e37340a3cdc7094e1dc409e8894812b366c22986951b5637344a682690bd244ec6e581a10c061abc5b04091810a35d40428095086a01140a38caf0122357a0a3c66f00ce0a1c1ab92e3083609c46e3802d08da10bc6e584391162229444092190a96051c696441b846e4aba1abcb391b8e3734138802d08da3f246e58237126241546e885bb087e3b249914287a39600b42368b39254a228c45791c302a60c0413880351b9608dc89780231c010256022809506ae021414341c984ca12743378067005a0722143c2871abd0d5e0428d9b012a4b8c6e3813d08360d5c3ba842f0a8a4c4c7e287611162444c8e18dca86af371c09e92e3085e0d5a20dcd9b1b8e04f4971842f04e60d5e6e6877111290256042809483930d6497f886f10e6229c42090bb039210fa04ac357086a01146578d5f253a02521abcd9b0836011428983571a5a3d6c1ac8775167210d48e088491166470c7df90ee8a27366c02283571eb60d5c6cd866f00ce10bc69683590a261dd220dc0850835144e2a88fd92381106e20d8dcd04e6357c21a882e883702142528045085e366c1ab8d2d23da15443ba43a58bfe488a17ec5bb22210bd64518ff885df127c82388c9213d07262e785c12035061e0de8067030d069627f8572830b0bbc71640b3a50a10f2022c0b3074a351c68880f7007e00a40228dcb08e610e445888b9106e22944108061043a06146e3813b1fce36ac0e48dcd034a35d20e4cfe50ec6400a0d2c06708e600fc25382f5120d06161d280451b9611cc6888d4701ee00a401f843911722084030821d0166372c21c88b1114a11cc30184530d2a06142dd913b034a37342f7848b1b56110427190191ba21adc61041a59b96068423986030cca1abc4aa827f05a906862dd843911623c6412e82731b9a3f243578dab0d0213fc84a41859b9611cc22986951122122c6d58fc91b9a09cc7f581f3125a473c4c590a6808b0e946888029007e351c07b8cab195a32a465780b30c3e07241718dcd09ae36ac2368b39008a16ec2eb85e7087e22ac45188ad122623444578821223642dc03086070a22061409c812d0342068c6cd8d2d04e224c425c83ef1ba2372437f86b10f4649fc3fa85130ea21d9490941858eea03dc014846d087e228c457911b030a42dc28888a910b232bc6558665085e47bc69683ef0dfe35d403382fd21b2366c2bf858b02961e4c1b4920b03490fbe05192c885fb10fc4548859115621cc48988a30cca10bc033826921b248ac804857f0b16095c1be81a4830b10fc454883b115621cc489866504ba09c491590091b3635d4821825700220e0c05e4045874a02cc0e48d111a8e32ac6578045027204b46cd8d2d04e20bf2022c4b9074a02cc4c88d7504e2366c12e81c905c6135c6d58b391b9a199411b8d11195632b46548d47195e10bc6e491ef1a5a01146e886b10b421e8c1fa876925261fcc4618910808b0974236861f005203dc21786950f921d1c91185ff223622c445a88b910da229443b8859008a10fc21e854f0a9a172c2df84e311fa24ec1f790b508360b64846818488370a5c1658fe2830b01dc16c815d030a106c2b981a502121fe42c0899e932302cc0e482e3074a135c6d58b3908da351c25c8990941b0d1c91a4991846e07cc1768f5d05c637343328d1101ee32ac657842f1b9247bc6968d7505fa366c1348991260237424c8c029244617fc88d88b1106e21b405e801104aa09fc8d842fd846e3fd40f9814b05fa049c14983a105a507261d28991039236aa4c8c3a51b8e02cc8f18dcd1a8e34446ba85e9046e26443d38dd09323129c09d842f0ece22569898774912300e47c047a7890e49723b1c4e323e50e9644883a5010a00b4234849d1a06353435c91c31f9222c44598d4f114a232c21f8fe70b7635247f5876285fb0bf47b892a2874b0214448802d016611a424e889523c6353c35983a50b7647fc21f88a711961d8c12e89310b3f35041348d3c874b08dc69e86b308d212743258d5313220e946a082690f4d0e96359866508d2127421784b91a96167c46488c7114a471c85d8d1f09c6052c1d2857a9323354c359825d04e235043d3c7a72525192e35986650e8e192c32e8d410bfe09a48c888b1116e3c6449086850d42) (ReplayFast.packedGroup 6 0x31aa4b6c7eb0fae1f8c63449318f961f545f8492f90c6074248ac89521e124362e38d5a912b17142e48d6690d7121480841498a0605242ba48598f1615e2417cae5029e096487991f08feb17e4346479782f243221fec25f248906760ce83fc870329c453687d514a90dee1c0837b0f2e28141bc8a068f2f0e2c1bf8a128f271e4c3cb8bef0fb6314a3cbc7d90fde2fea3c9c7eb0fd21f4c5f941f9806a0c040fc45599b3a342c09a8d268a9b35346ea813b1a2d0b1e3ab8362856b0ad416382b715850ad656482b515c104664278875023107ce02986750bae1bdc37682e705ca104c3b2827102a21e5c1dd41c9807208dc2a6405380fa31c425a879306420c5c1928323198a0f049798053193a11dc03e8c710df60b9c1728ca3007e072464281f304e632fc30c84bb199619bc30186b916862efc1248954839307240298c9d005a0f0403e8c71198a15642eb47938392014c64e802d078201f46388cc50bae12f4172854f1946122c01f81f3190a156642c85588a9f01f425a8c70839301f463881c905bb12e465b41c98bae31dc17282590392165c65841c98bae01f463887f518ee219c63c8cc5078220bc64b8321062e0c9419192f300a63274016847718da127421682dd05ca040c12c8cb1026e42f42718f77097600d466581c9190909660a781032001014e029807d198a31dc2eb832306420c5c19282e505d6142c01b8cb118e20f0424f8793105e153c65192f3192e4ba40de842f00ce219c63c854b06b221ac7cc825890d719bc422486785ce0bac0ba8141024120be0a6882e80a733141e0807d00a50f060438c8e80a731c4029854f00723212029c5d700520c8418b832506464bcc17382e5038e15643ba83c118f2325c179835910b200fc02a805319462e44565847f048121661e08c9705e60b9c1728321062e0c9419192f30eea31e41ac896d25d2061c422c4bb199515662eb82e705d64c24658849f06420c5c192832325e6019c2eb82e705ca31e42a58135108a104c13a83bb0ab212ec3b08cd11996168c337856d11c220cc21784b5194521166588c79026a029c17382e5192e0564985483d9d3a3e34129482f85ce0b94209827507710f0613a83c080af0b9c17580568feb0c8c1908317064a0b9c2a28551196240b463d47f3915e43520f9c273046e178c0f942e98f2a24220fbc2e905ca00d40fb479385d20bac8a34775828a46fa3b2c2e705ca104c13883b88a9f153c642455985ce0b9413a85588ec7178423f844c80af05e4094400b8016015a32fc2e705d605d40a1812087830b9c172879502a20f02325c2e705d64c22304c5e10c11181e2f0868c8bcf0c8c1908317064a4bcc1308c968baf021463f45cf837a167e01792fc8a9f09cc2a745598f1a0eea2a7c2e905ca17bc0fc454d85d20b9481743a388fe0e8a289c7610ad9124e01c903286af230447042fd8bd23942070c08501c10b262588dc8845b129498341578a420fba0a3c8670459038602284b51b7101160ab80e1012201146a38d4d08e210e445988cb06ae353c25082c92392051c6a482fd25ca45e489680651a3d0d5e6a68439116e20446a386b9200e3f7469d85bb044e4902164c0911a82055c6a6843911623c646a386b9008a038433284a10b3e1a0c34285bb0ee225346a4415781c2415c02240e181220114229849301c2122c23884530d2a35346a186030d723f2424e892f1a9e34ec01a827306ae3082070c49301220114070851302ae11c46a78d431a9200b417e82c91a790bf66a492e70a9644b468f42c98cde019c24e842f1f8a20cc46488a3212e10fc17e8d5282af055c0488d411a7a124c0488d43093a144c6a480e11a9e10bc1328d3b0bc608dc2a7883d1f89055e0488d3d01c2024402284931a9e114c2898d490a9a34ec32f8d43093a00b46a08471085e0b2421f81571fa10b2645588a310e63a448e291ab1a3e46ec6a5415781c2024402280a70926353c22985131a92153469d865f1a8612740168c8318fa320463f8d4108e200fc21790bb087e072427185bb1a3e026c0ab881b0a9e0874119823b059201847b880f300ee006495f4157885e21b47e291ab02ae4b9a2a7cd43093a11c445888c92322425c2ff92231aa5153634a803504e6178c11b81f50386070430e92231aa61af42d18b548a27038404885132396353a289c0e10926024402285131a82353c69e82e304ca34ea289c471014e10bc6a08c8118fa353c6a18d3d05c634ec28981c91a3d144e8128fd306aa138c97f886b217503862498091008a038428984710a9a12843598665085e350c69e8d49005a019c1338d3b046e41542dd843f1156228c45389130ab24362289c59f094219942388d411a8635243b8802d0f6a1d34937922b1a76354c48585bb046e22bc0a9c91524450386249847101220114289854d02a634f413380e11a75153635986651a8600b43da8f751a7616ec11b90548a2702442cf85128a8f414c85b45138122124c6a18d41008a029c69e85131a3e019c23887b51a7608dc3598665005a3dd42df85cb0b7631f464084a1085e192c6a992931216243c86c88a7203642ea289c149203a47c2249c0911a8d106e486929281c3140c0704357848a44ec2fb81f481230214048428b806e141c243844e830b09947d440e1806a09c411b83010835025696d88b68123)))) (q (q (q (ReplayFast.packedGroup 6 0x2d745e88a5f0dd70e1464d42f9838a0d1c375822f05f2102c1988a938dca18fe081830885f31bac16780eb059a07140ec822f03ca16ec815834705ca042406380c9163e308c25a82f90a5e120431f8e950662049c398818d152618dc3108a6916c62c345ec463f890212d41ee83df081a3db425985950c6e16a46cd8f5b135a18fc73d45a98d7216a2549c6350c6f165431b89b3135a295450e8d9f1523067c44f463796163d6c31b807d19c918de0d1819715350be62dd82f91d2a0f747b686370c7618d45a08bc121be28bc5488385032e37fa31bc5bb152618dc5b28a6d154e2f745c5819718392a4e5a08a3116ea2f0c5498249070a065c70a4c23868e0424063861f18ae0be412284bb1ed10be617c8e93184618d46104c57868e0424063848b095e3da2375c5bb038a40ac58f8c570b76071430f8c5903ba2bac37588790426117c02884af09151bae375902698b31bac0e28c59006a409a62cc1c50b7607d40e086eb18b2109419583f09dd3365c1348d7098b316ec1728ecd0e662baa62bc5bb21b530761248d3c9837306c68081371a25306e0998efe962707141a381dd03d62bac39988190432084c0528024961f2c3c4df89d1070e26ea587c5951ece2a041cc838515b52c361c28b0ba2be366a312c625214d1bae0d681ab081616ec0e280eb068e2bac3998819042e070410c82d503d6084c0128125014b0c2437580a48c7f0e0435b86cd1cf1071658681c48c4b2c2c312863f0c762c4a585cb0b0c5e18cc5874b0b9616191c62c4c199832306c62b864118b1306e317862b18b5306660e8c190c52306a749c6370c7631820e2c3470c3e09048a18347060e1ba48a991b90c3e2bac30c90db08be071443c4b0d868e450c06380cb22a646e4104821315d5288e5348627139d1e7e50c8a1f0faa288a1ecca6314360e1c4f2421384261e7a075c34707b203ac825830695d72c347498c5b1f7231623cfc21910f11bbe03c8d42823f01e46a640818102372a075c3d9068e0b9482784250842417c79a8897202a0db438e86ef0dce3ba408f92c70612032c02790670f3e08640758aeb0ffe1d1c846c4ab1a9a41be0428dca9def4c5c3818ef695d740ac1a3830901961ffc29c84ab08960b540f6863915d62bb4588862515dd2bb6313863f18412bae31c8e55183518e631c8aeb0c5a191460c4aeb8c722bac3158b0a8c73188431c863715d91e7e1a383d906da1b9c184879f10f13bde77b873aa0cf0d1c1ec836d1dd21b9c184879f042a21e282fd04b1e3d3cd61a383d906da1c743738f350611413e081904ea0b701ec6c64a4f9b1601ec67a49ad935a293c523858d14b5293e2c48587149d26b64d789ad0b0a26e282ac049052601da827c34707b20c24825c6e706d941166c2807b19dd41060248076a07b1dc409f84ed148540be4f189ed0ab6277a813c347021103ae1ec879f035606440758049004a00d4084479f83821e7a812c1df237121e6065917e84130834104436382063502163c757110e3bbc163828307a90a3e1e682ad04920a3c1b1888910f108c62508230a0432ba402c8996a03b28340d84a8f8b062a3a497c92f101d406e0de91670e7119de2a28597094613b47f388a31152229c8bd8ebb119615a433b8ea6a0231d9c7a250098b92089c811500384ba1d8479250018b3a41ca34bc697223503d620f80f49ff3365c6cd8da11b3200b487d88a3115e01f4676843920dd10ee42090731066244c451867f0ab610ea5c7c1e1171d082610480249fc319ac89a4fd9885a128c8e241d7826a281a0e7c78b0aed00160eb8005039d3a663378e989faf0a344a74e379c6e0d647034bab97560ddc5f84fd38056496a7e2c033251d3efe1ef84ad0f8d17ee37386f30bf53ee63168b0e961b3ee47df8b0d0c462c427dfc63d0c62315a7d1c63d1f453ee632186290c6a2c2a7dac2330c39256e193831904820b623d5c7570d3e1b663d586d91252256a709cda71c260d6471e45b78e3a0f8495941c5842616dc0e24fa383963592508c66f0d762842751d2fb20ce3a8a3b1c0370ec53e7e015822703ad3e6e49685428c23099c7c945b98c2216e2632c4a524212e3e1a2916286630b941a2833096a70fa47f044038fee3bf21ffc403061e0ffa544c7db18a90e5e1cb8387171d2a065408b4d150616345ad4a8196a62a042c28a8896a7161c2c48b52972f0de41c9838b172d25b64988c6512da2fda7c6c22104563592498c7a11261067619e819c9f03129c9914091832a02427b8c42f238d3d7e251924e9e6712849364f25894249ba284c0350a113c0625192529da7140c8224ea7893e427a41ac029106938b61388fd68f5b10bc7e2421b8946086a26cc54509b10f4612f87ac858f0f441634e0184e6444a66cc4a31e6533160338fb49903019c7cf4c7d80ce3e6a324c61f0c912636337904b08710d6e21c860306b622da2c7c98d0b1d31b62428ea898d700ac7dc4c69851a3a6a613c0370206141c7a34bf9885e43625dfc41f10012e4621f88e70ad92b2e3a384870cc11ed623b87b4958716ec88f4a138cca413c7524a118c060a0c4aa486b806e21aa507c7670ee2369a503c03123a9281678083be929f45044a786a38d5e180c351499f87b60f9c0db499192da31944c5c96d131524c64c88c6512da24c24c8c7d30fb61f345fc498b8fce) (ReplayFast.packedGroup 6 0x4c64e8805d146504be5148a310fc228ca090d02b02621c7c0909143019215dc09741ed93be285c1c38a4283d724546d8412f8242450c081812e838b3a2c331412f8242450c06480c7019604c439187190e3e0144075902b05ca07142068ec303d6049c09741eb82621c8c38c902b05ca03ac028871f0242450c06580c7019207142068ec3089e13340f6812703d507b62668a29144e28bc2648e7483d72bc425a8a2c838b10940e282cf0cc610941ef8aa7070237a20e2c3db07be0f1422782a70d1e2a9c58683811b4e2af421b83d8824304c4372871f0e321c8c18182e5068e1bac3308b1f20563c84028810908164b1c0908ff504e637946d88dd51b4240f468b412185ca0d1c81580eb00a204c4372871f0e321c8c1818b1f0cc204240d5840b10324b1c20f84cd0dd63c84373812105f207b40f582cb052a1a3c0e28381168236c20e2c1c5158226a20f5c1c105aa07ac01241ed899a1f0414a82d503d607b217cc2e5068e03ac09886e50e460c0c38f87190dd640ac0288b1f0cc204240d5812108162064963841f099a1ba400c821505f23d7413981ed16252d066fe8da71d0e40f47404b1f868e1bac5064131868e0c24081813083db07740f68dd51a66368409b8a2696271e6c33086ad135207b440c8cdf19b6335466b8137070107b6117804f05aa2bc40f6844e935334cc6f28de71cfe437a330c2370cc619840f689a8945b06345168ac188ee372a516ce071c9e386c6fb8e37158126a61b182d4826304c478f902b0ae918de39787310ffd04c64d48637084a0f6c1a38307145a04c433181ed05a92c465898387143e27c458889be962726ec4ea89eb162307fc77b4b0d8f3636dc5868b111c9a368a588c76b0ed23992586ca6f14e61f4c53b438187022c343f287cd14b52c3653987e914b104c60758f1f135210941a3830907be0f6c31b8aa7207e0c1c29889ad070a16540988aeb84e60b52098c79b0261289e5138a330ab628a2098cdd31a96378c3b585a714b104be0978e191c0a04c4729412f825e380c09b8e22945b0d1c3a7842507be03ac1848f1f207e3db40288aa71bd21e7c6998da10f570d646bd4637884a0f6c1ef83c501d60d1c1848f1f207e3db41838051054e40ac16781e7046e2c7c78a8aa71b6218dc21b8a2f142a28c45168a34886f10dc52089f5147e291450b84c70fa61eaa31bc63714be286c5328a2d8fa6384a4d4c347060e40ac172840d13521cd496349a9a05626a439ac72f0e6a14ea4d4c34706120c1c1728ecd038226a40248878935303ac1a38309018e3c7c0c68a2d060e032c1728ecd009e01448158aeb03da0b2c790925d099a2bc44f989a900d633e2578d1e51cae11c472d4aeb83820b540fa821520492b561ac8ac182be269a516c3470612031c78f80eb158107167038e63026e393a097c13d025e3842028c0eb20560d1c172861f038a01443978719125a14e41848f1f081a107c76687fd0aee031c9638a2d1583049c7b04a2d958228bc4e0862d042628b2560cac1139a084c3198a6695831914315821313952af65198a15070e2772314cb0d259a2bc431786471621118e2318abd139618a44e64abd8c8643a2231c9cf14da18b4534418d87ba06321c2c595135a367a166c2cd0c5e191c4e542f984321864231853a859b27043188a2c83bf13843af86fe83bb1cc41ef881880a3077c16681c5068e0b540ee81ed21b62bac028821910f20e1417c86eb835a04221c2c1ab02110be616681c503be0b540f68aeb03ba436c0288327162603ac09240518e66187c17288191d9a102c02888791e15077e0ef82cd01d60d1c16583db06c62bac39183091e3e031c812821510320be4321863117ae2d843758a6685f30be431489cb157a1bac56a42f9939a2b5c3758abe83bf0b3417c836315d61c8c78f81de86c70f6c39982171031077e0e282f907b60b2c166861f01d60d1c17287230612031c5a081df042a20641b18b63158218b45b2436386c60e143168a690dd62f621c2ca6d0dd62f721b1c9cf15b22c141c281a306c52d0639992a91d892c369668af118c218cc58a42f9859a0cc417c82d4831b049c0c64aa787ba102c7b68f60954328c44e7863314d12a6e02e89ce8c6f2f4c5c38b5f049218da17cc2cd05f2071430f81dd03da09cc53090db15d6316c54d821308bf21e4028c45f0c3612ec0284a9b85f203ac5e983471df2317c1c48da30d82369c20f810886630d1c54d42cd85f207140758347059a0b3c0f3833117a62e1c5af82490c6e2a6e0d680c9021118de53083851add0cc60e2822f03b207940f382cf05f2187c075902b068e0b941988109163e032431b903f07ba3b3474a8c1918ae31048a48a9a8c6f07141a383310212032481580eb03ce0b341678b1f03b208bc0f282f905ca3db431b87331d9a2a9c5ae8aa1170a2f4452f810d0492348a553c347021203247b6861f0c820d1c0848aa7181a21e422f8c56954f0d1c08480c90fd213246d38aa718ae13347ad8a2a954f12d48a48df900f2387a31bc0eb038a0d1c198810901923db481581e7059e2c7c0ec822f03ca0be430f82e5183214bc62b8c41096a452454d92c71d9a0f7c25986370c5216a43f48bcf1c1e366a54dca9b099232ba198c1c5045e079c16782f901d60d1c172840b035a107c74a833118822a6c3f48cd29537)) (q (ReplayFast.packedGroup 6 0xadc15889cc8d370ac44e98655139d0f6653b88df14b2195453942c7868e0cc40aa842504260f740ee80210e320c244df85d0856727d44d289f1140628044fd89f90e2216243e787290caa25644ff88dd0e7e14c44fb407186620554212821307ba08640ee802101d60acc16383d9205607b43888a0d0aee01c434d855b1b151a6e5108a7711be27b432a824914e638cc298859487b303ac10c84250662055401081dd05660b1c50682ad07b119563ea86de870f29bc1c38a1c87b30acc07584250662055401081dd04320b1c50682b713d10b1e2dd8d8307b219544f689ef13b227544f587cb058e252c38589e88cab1a3c6c18f6b1b450f666c185bb07b23dac3478da28ba3040c21343d9a2a6071c1a3902b13da277c4f789d50e1a0ac44dd82430caa279c4f4869b040e19e42e842b386620554212821903ba008407583d91b0625748a98a3303ce28b415989d492bb360c815834712ba28ce4fd82ad13c925768dc81e712ba28b67b58da30bc636824aec9ed13be27bc4ec89d513d626ec38687cb058e24e439e43d98662055421280eb068e0f64391830902060d1c8dc81e7084a0cc40aa821307ba0774010842712ba26fe3a38531009525760108427038e40ac0758425066205540f6821913fa28344df8a7313a225744f649bf8f922c444df82b393760acc4f449bf870e0aa44df4a0d93e228041c389d493fb1c1c3868a7292bb0aa451649578c861cf2495c69f0db3132436c49038fc21f3c53a48df94b226dc2c48a76913f391c0418e2080e328640388a588e032724515864514bd0b361668aa08b6326d403589fe86630cc42d846e594ae286452d86df8e7624ac8ac460b94ae294431e89c68b6303ac10983dd0249120e3ff8426884b04ac10983dd01d640ac21284831eda28ca2d3c5a70aba158c61945a7986215946224483a04e109610983dd01d6040c095812515a90fc66c583af80f6021c67a84af1b8d0e066c181371a490c1e57a8565160d0c0e6d38d9f0b3a366a109c3470042084a10cc021068e0f6c109c421152620620c7c1ab07ba063a0c6c3db042a2062052c347018e0292090c1ab031901c61c389e280a31f2c52d4021868e00841838051081a1b9c380902b23723d94879915302421ffc03882130f8e12cc7df848a84271c041a3802100e2048481591b91eca080625581c18962122a038c05100420d1c18386e505ca3b3420691b90e023a2c109922280a31c0401090f322a62c7c553812100a240fc2978103084a0f7c1c089ad0b2a389474284890b4d008638080c7163e0324075810300420f740c6806f8972063a010c0210e02048429782010e6e2c7c0648aa7054e03ac172806f0912120c0c08879038207744d685951a6235e465d83591d9a1e7c6f1406f80a22a9c58f81210e020084297887903820774025c9ad0b2a3772010c7010206031c0658b1f01922a9c090805101d640ac010806f03ce08dc1178f651a9a315c025818d06063682037c7010206080439b80c7163e03ac0378f5d04e60864038818c84331c048158103163e0324553812100a203ac1d781dd0092086432e8da1060635321d7c1030a5e0b944d6859507e23774244865d04263b342ba83af070238942d3c0851cf50fc68408cdc80df1c0408181210a5e031c0658b1f154e03ac1a390490b4e08541f881dd0b6201bc0c645b1a49626b465d45a7868e412416a42018e022c7c0648aa702420144075902b0a5e040c29c8a571496290450f89fd03ba29d42c285a70dbe1c4453081e7139e16c421288190f921ccc8ac8a6d14d2256434d82011206182a2d8ca57149629d42c28a1f07ba26d41c285951521169e58f8aa7024214e452b852f149627f40ee8a750b0a03ac50f902b1482040c05380c90b620f744da83850b2a038c39f889f202e237c2d3895d22b116c655380eb163e048429c8a1f13fa077453a875714ae14bc525858505c240ac52084d10e5a040c0638347084a20643e4873322b229a44ab895911fa23742d8873f14c226d4824902503ce063403782d493fb2a9c0758b1f024214e450f902b148214bc5258a570206031c05383270382109443c87c9009206344da80e30e7e161c46f895d22b229d43fc8a730e1a156c80b4701963e2a9c0908051054e03ac815834705ca450c1848ef9141a071c37287010e321c8c084840b0356107c297908b258e07f482a89fd16822d7c53989b5149627ac5308a57143e19f43aa873f070e156c8b5877696bf442c4df89d11376271c1c387e11b4d2d0651c8a411386290c3f08ef693fb071c15382cb04e627f452089f5145a270a4fec9fd14da27fc53989b514c2295c03586790ab637ea4fecb41145a27f450087df1ded2d064e689c913a2271c33c87df0ab63a0a58fc0c902ab06b40aa40c981d62c7c06380c9024d2c7e1a38b1f021102060408d4c963f03ac0d581ad02492c4e6998da1026e375256ac12b141a15620fac1c103e92a9e0958aa715aa040c5064b0d8206450a56ac0eb154e06ac56a81030ab3306c2ac4ad582560492553cad51ec22a9c095902b0aed2b561a38109025603ac0638126954f04ac0758ef9018e049c095902b146715d47b04a2d83fe442a4d4c6610e3f12d437580850cc203846e746eb9aa201146a24661880210de03e80791a8d0c0e67c8d3315aa35ea17cc07d19d1) (ReplayFast.packedGroup 6 0x63a0cbc19f032d0ade6e380851a91068e02580710196113c0108301042607b46eb8dad0b9a3582038c34700e204220cfc19f034626c20cbca51032e2a62038c307009607b401083a907560eb41a382e50826101c1c282b700e109e609a8d2480e30854038867d04f20e1c6c28d09192617142768d8f181207ec108438784c60aec1568d071ae24bcc10c84ed04162de213ccee104d609e21c2c02108260d9610983f0860f084c0f6802107520eac1d69027056e0c1c10a8dd6860f101c20983ab075a0c1a198c3310aca157460a43319812158c5ff4307998e375c6d98d191b22206427682bb055a0864105830913e90ade02584488423017410c41eb88260422025c53903da00841d583ad068e012c209821100e20424180806f0912121448a81eb121a36ca037c02108260d1c08480c7080a0eac1d0866100de20646418085195d01be093806f20a90846025802107561014209821307420d1c08480c719662064093806f20aa352403c8cf4841b375c1338d7680df01bc090404b856e084c0f6802107520eac1d083ad068e0b9410881ab080e105c1d782150576086474a82ad041a0c1c767820b00960c261848b830aba2de2184c5650ac62dda183c487091207ec7658073193d083611f823d0912082c10680771d95084615b821300420ea41d583ad068e084408480c706020b1410a82bb0432082411e42c58106352215bc21303da008415b8d8b058a0d1c08483011aad0b1601083ab07520eb476f821484230d1c10842b7842607b401083a907560eb420b8d8b1b2a08540388d910ece19ec6268a6f0aba30d2159c0731d9501c62d38070842b40bc159821516b10ace2b285631691086615982190ac6156c4e142b395f22c1c2ae89d084f3098c6aa4219860e271a10ac55d1695084e01083ab075a15e2108c0cb021107b601083ad07521a3a0f0cd8f044e355a025d02f009601c20e1c7e101930aec6ca40a59bb604d468e407194c628ec2ad8a50809701c4052855b14ae28644fc804b14a5029650b8a41090627d451e82490c4638f2038ca0114d62884539804b8492188c1568e34804300841a3804b064e108403881032286079406480a5041105561e7836480e32a9c03840eb87121dca038c3470042012c19384230f9210840d680eb205601c40aa81c30ec2078451c8a4113861c0c39e8941125228fc16284c91b061b6c0f68679209228ea0f0c3470042012c1938421035a40ac0e187610aee055403884230f9206ac0ca89fd0422156c0f0821314da273c16284c91c923d3472042138ab61cec4a188f90b5e132426289b3145e161c2978a48842307f452b8a55138e255c162894110d24c5c0e38b0c83c31d844fe87c9032a156c0f08a6d139e0b146c541e18e7623dc2d541c382aa01c41a3802100960c9c21081ad0356108c075902b038629bc3fc8a3f14da28744d98a5514e21c1c2c486548387055403883470042012c1938421035a07840e181fd205628045218a7313a2085410889fd10f20b148a181c7221507861a38327084206b40d5827f2082070c4db89d114b201ac15884c91bea3d346f84155868e0084025832702aa1082038c3470042012c193842100e2055638c863e80e301c41a3802100960c9c21081ad035640ac1598363208205540e1c1031df10556305857706120adc4e48635139901c61a3802100960c9c21087230c7d014647b85ac80970084075902b068e077410c821307ba109419881550096187c028871922a624b429887fd0a720e142bb824300e241241e28b0f0c8a0e1c4f440718c3e090c0f0807103860364346827883c31c0431c8aed13990146025802103c201421e2c9c1157a27cc4ee82a91b050ade31e8a6313f626c451d855b00d60ada184ca4114e627fc2d889cf0ab60ade1588df285670acc5118a6085670acc4e4862313950ace318863d14b90146212833102aa012c231861f00420d1c02883090dd2186425a84a91d95014602881dd00421ffc2e84051884a0cc40aa804b068e458c77c802100a2078486d84630c3e01c40e1845e83c3187c76740718c2e12cc30c40518c3e079c2318ef10b6612cc30b404b866205542128213078a08640ee80212056014477c8071009607843e482b314721c1c52b42b38dba0adc3838a7513fe0acc53642b793ea291451f82b38d3e0adc36c40718ffa1742025c02100a23be41988155084a084c1ee832b0432077407582e500e2078420e87c92056012c053873b127224ec77788d5056615f44d68ecb096a149c26782c707b227e450c8a5b14aa1d5c34f83d487b3166c0cf84f313550b1e69f80871a8d0ace37282b3240e3b2a025c4cd0a5e3d3402542b3833e269c32a89b883c3008402885d11df101c6212833102aa014477c802114ae01c43e485d080e3109410983dd066205540ee8a7501d6287c3ab821913fe01441e28071125629b2038ca1f13fe01c44f582af14d901c64da8a750b1227fc5c7869a80a30cc40aa842504260f740ee80eb20560d1c0389049058e014450d89b114ca28ec5308a510b1227f432a4051858e0cc40aa842504260f740ee80eb20560acc0f0879f07b2240c0288a56890728e43f08a4085671c143888a4083c300840ee82c7090640ac075802103ba084c1e283dd084a0cc40aa807104320d1c82482b3081e040c6ca914303c2))) (q (q (ReplayFast.packedGroup 6 0x8441f8404980a2012c0819157068e3b9c01084170356104c109804907520eac1d680f3014a032410c89c7139e03ac4e840c98a760bb42dd80c9057636546848d8b03f636147f284851b2208246c486c714dd032610a89e313d603ac4f640a5a2ae104c1d483ab07420eb4052812f057608541d740a584320fc2028c04b0206455c01084170356104c0ca821300920ea41d583a1075a0dd429a805101920294065810d0241032e53c8a7d019629ea090c375079e048457d8b0701c61d540aa888d10ae05bc0b6857d061e01a44ed84ad1d9504861e781971602032c57f40eb8fc2376a052c0a501d60d04098818d0c8e063c543810d0241063e3aa87e10e062a0c3a0918502a9063653f8b3f03462cf2098c2bb025f34246c58135024a3492075c0eb0576362c02e8c130ac630b2075cb57169e068c54240a59b2a029415d812101d62d5c5a7818d150903ae1a080ea82432d645a8818d150d03ae3aa87030e4e24e449d888711e60554075856315050326064812105760174594412195a62b6456d80cb8fc2158c6ed40c99b2a032402e8ad315b21f8456d40c9977a2f0c3f08bc480a301444db89b5135e26840e189a280a301444ee89c1025e0322028c1311536032c02889c5148e070c4f040cb859a04841b187e101963652028c70300ba271c26287e10b0e014439d418d879e065a090ca57138e191c51440cb819626ec15689bc81970ac415d89d4818f0c240f640498042012c29c83a9031a012409084cd1d95012601083ad03ca03340c7818d01960c241d583a9042a012c3978301068e083406385b510f2012440c823d0812086449682a90ba63b82063c34703ca040c10681fd00420eb40668531018e012c391872f07420b940ef420d809600841d4818d0243105438b82d4819700840f280c707560e8409080210096079406683010a62032c29c83ab075a15dc1d48693089617ec2158747041a0a3c6e9859507be0a8625b87c0851f15f40ee8a80841b08346b041dd87be1f0a0c6c72f03ca031c06583470319063e010872f03ca033406385310206032c29c8347031e0a3c0c6872f099a19841d583ad0aee41040ee8819097226b4202889e851f00841d683a10756012c391853903ca033418082a107521cbc06385310206032c1ba8347011213340c68661096a0b84147418d87b6063485842e18ca6404c038428f898e085416082e114b228644fc8a530eaa1a74103828e85c30b8418384550c5638fc735865705a90c1e51e855b14d50b8651b855b1499063e01083a107560794063812182424cac25c818e854314c4053837503da28bc51f8a5514de2874524870d0eaa134488388d311ae23644a8873f0eee26cc9958675031e17d42be8a6708aa145a0f2c34703ca04220fec3df0ff610a20fdc03119b213b494241ed947e29542ad8a6e83cb14c429b804b068e3b9c29c8021082606ac20b84cd125a178c2f481e503d712e476541e5899a104c1d583ad0aee0e840f28ecb00e604946948dad026a34320f2c41708260ea41d581e51d9601cc6d741e5935a276c0cfc4bb1d95012e025853700960334010834703d6012c78380cd042607b401083a907560e841d68375068e0d9408485350a5606540d58407082e067c0f281fb03fa0a8452c8a570fbe2952150c2a11b1a12e415bc4ab1d950a8615d82ad05421f8448189cf13fe082c0ee42a194e6274450087d50416077453b41fd9b2a37b41318d8083f70eac392857d135a1f0c37a82a083cb4b4c4f189e513da27744f587e10c76131402890b4833f06540fd8563056e07f40cf8a8316562d345ab810d079e0b843aa872d01c60554445888d062a215c1a0816d157201ac1058b1c833f158c392820905760b041838e51033e143c37a84ab0f85067e104859503ca067a104cd950ece36420f2c7250576394428784dd061e0794104430f94f22bec2c68b08860f3b2c820820b16050ade39288190de20a86728850e8493485c65741fb85ca09245ac8c45182a2a7461b8c510e0a18ec0fd81dd1032165462a858d197507ee0e3832f03fa0a846c7910b03f62c1a150c2bb055a2c1c1058b8284930a841248135014a34242d1807b1a2212bc67042a1861e0a841e783d707a62f145f08bc917aa2f8c5b690e503ba0d8c49c820b17b623fc56d84550c190a86189830f15462aa454a8a8d152e439431d83cd12722a2c47f836305422a92124c2e5060e2a8c5548a87152a2a3454b863b0622222c8558f1706c22aac3a8824903ba1f0415b8a8a862318ec49e88dd21ca42d418883410b3229f428e8e9508aa2a92183c2e5060e2f145f08bc917aa038c2c3816f10aa24f446e90e521520d0422a8adb1d2a2f6a183c19716a230f461c8c0b0c760c1c445888d127a215c87290b5062216640b7430782aa42ac1b08751187e09243e081dd16fa0ade092820b0d5234ca0cbc0e30b0e065a0d1c587021a0f3c071819782de215442988dd11121464370815481130cc451340719caa2bc2025c197060e068c03880cb0096113c0f6806f056e36140448daa856f19840378072832f0c1c0d18071019600841d581970096113c18081ed075a350c15b8d4708ee28ac6008565183d0c1e0818070856f353c6a185cd1a75068e02584cc833f377c3b38de2832f01c4010821307560e840d181031a920adc99581970956) (ReplayFast.packedGroup 6 0x36820eec4ad054207bc0f485db0bde178c34581dd096601c215bc2a10eb21cc40f781e90bb617bc2f1868b0f860c84894831703b90a8625b81e90bb6178c3458e17067618a41508ea107be0fa425c82d3056d0cee3fb8f0506323a82150c7b90ff21e2c3c687590bc6368493482a086470b6c76542a183de00d400d868b06f605640ad817925ad07763ac80350036071c0ee84031dfa42643e38fdf0f921e343c587f902520f040ac85590c520a820eec4ad03ba1fe43558322854328c41bd833b141107763ac82a103ba0fa4191c4bb05a63b2a18bc019062e07b425984ad00e10c5e23383270f7a12ac30b80710a4a1192155c7810d1607a41158abf03de178c38d831707622b84155824315920fa41504317862e2b841048b1506462c641ef82a18542428a191c7d516050c5e55f83ed05560ee456483e104861aac3e0424387da2c643ee8ade83e30a9c37e83170646090c0f88035197e31dc64e822b079a179c8a6878d0a1e32c466884ed0d9e2bda1e6cc9d18ee1bf455f86cf19a23ff42878cb109da2ad215fcaef15660afc56e430b9e5a0c2c3ce434181aa0d048a943c58c3e43ac77883ae87830c9c3db861686a32c0c3238c4a840b00a427684a308f242f2101c2050406202a17dc42d093a23120fdc35103f509e613c8d8a83330bec0cc83f8877b1a2c7b943b38e2e1a3a010c0fd00410ebe6088ae90c5a303a1d6c41f100a3ca45df84cd095614e42568693036e09cc34685f921310eae5f58c2906fa2f021d4c7790d190e863c59100871300cc39c438780f2347a1c2c78d060209dc89541fb841607ea098c1030a0e04c21b2cc4b189a1f8c5f6436389fe24221b0c223230d0d6e3d180958c06025421c434f882e1e3479443499f06447a17dc0bb05f50d1e7bb92cf11da15ea1a0c3b301a10cc6229860322763182192c27703f10c562a2876720090c4e047854b09da3f9c45188a91d3a20ec75d90c68623128c34986910ec216ec5c8430f8aa63a220b7c3cf1e2e05bc42b888c83230f740c8430b84e60b4a184cb3f17420e2c5f34307a46e05d400f807685cf1514843422988ea08a2172c8e3212215b2170c54504190b76216849f08750b362719176858b17a42438f2085831ec43af42bb9d1a3d3c66c42b1890a3df2156cb730ea630aa154c49f1eae132a147c57f0995086633582691ec5084e01f8fbc84231b0c8c78ebe841b018c4194209869e1d3a0fec301006a48720fdc3e7240907de38c9154823b04741b541f38e320d2418541ed9dfa1a4a0f2c7711e49077e13090ae8393187c34a87c90d6e1e8c77e8c2b18c618bc3198c671e2a2c620e1c06f193906ae20f8eae82ab01bc0aa8c9c834711b488d411180ce19bc462406f80de04440c7c053195504467a691490df60c8c30c86f706421bf41928cbf194612bc25584ad1d6232246388527196e1f1c665828d0c062dfc5bd85851711033635b835a80df03340378c7f00f212bc63840cd834619d40aa8c8f0df61bb41918321062e0c940c785f3197e11e42e2811123c200d463b80cd08261d940958151028632c45038c7a819b325c06682e705ca2cb45ae8b230d820ddc668841f1669044665f86ed02aa19d437d85f3191e0c8c18b8241190a46a411381111575068e0c7806f005a097465f8479252e12b466541978cca23120c7cf4d00dd03ae134818e80df32ac03780eb1995063e0de85cd0cd6129475b8fc51d6a22ac1c18fe0819309bc3da406f86460c8418b832500de32143da826725e501be64785d708ee01bc33284a5085a0c8c1908317064a322403380c90cbe1d940f983bd029a31ec6588fa718ed032664785d700de322423b802d0d661994252842d02aa0c8c1908317064a033464b80c91eea08dc2dd81f718ee12e43258cb725e231ea0c6c2670f6905b6234867682ab015c6474131890e3dba097c5331009015e02b8cab090a015c2668caa821f1214266405780ae153c651405780de015c2388039190a10bc02984a10bae1bdc1918321062e0c9425d864b0972332c3e38c7b196e4c64359866500ca154465f888120e622c424390dd216d015e21780530bae0b9402b806f1e4e00ec6428471025e32c40878c790972219c32f8cb718ee12ec64b85970a8a332c17986b312e608c2087c02b0bae10bc02984a105ca0bac032854b1912099c33581bd20d63204462883318ee21d447090b909720d640878cb7192e165c0a6900d0ad504be0378057190a3c9c01d85d706460c8418b832505ca0bac285877518ee31ec04792f3005610bc02984a10262320202bc06f1e4e00ec2eb81c9197e11bc029832309420c8418b83251912019c02b8cb10eea31ec09781318aa20b7202bc5d7026215142a58cb700ae31e2098c05300ce11bc250812f920e2112090c93113222ff2066c0cd19110446642826f192d03ae25d806e819b09a464b40cb95863cca064c665193a3e2465f40c78b8e3a8a052c4e3210d02269458f71118d01be03e8c7080a31544839404b878232aa024c1112171008601083ad0752012c1a3804902120c04028806f10d61a4c7a6842a80a300841d483ab068e01240848301019a084c1d68051042a022415d82ad0582086411e820b018d022669f808500f236242578cea80a30b146c540498042104c109804b07560eb40819157009214ac29783f10112)) (q (ReplayFast.packedGroup 6 0x33dc6c6829b1bc10abe9718de31ba2347415a8dda838317bc02f85e30381085e3668d948403128c88b41098872346a02fc5e300be04242668dca8213017c0748035004e17bc2f1810900fa063e25c8cf882131d8425e90ef1baa345c6d88ddd09da11dc157405f83d21a2c02f84bd0212063c25b84b308f601f404382010b2e363414d8cf684030ebc1e282170976080215ac4ed055f15142cb911685370a6c16a418f80be11ec084805f097a07740f781e90032176c2f181c70d161c6c3c3818f227618a41d782a30b4613245f582db174a2bbc15c838b1b061e346ca418f831e42cc25a820185aa3b2a084c05f01d207a401385ef0bc60424157807d096a33d20c7c62908ca0ebc15185290402063c3898ba5159a18b45d142af8b7611ec89d83af1b760abc3018dd8855f30848c886b9097e22c48288e668213017c07481e9004e17bc2f1868b0e3616ec08485ff096611ec6d6849d087e228c45791911b75042625e8629054612ec191405f80be03a42668dc680bf017c26680351a21017e0f485ef0bc61a2c02f81091b5612ac6d74109899a042425b8dc8821316ec66c88a3115e042425a84b91cf210e4734410985921c6c89d82c30c5102d66de8de1228233da02fc05f0e3617bc08481dd03de07a401385e30d1616ec266854509c61d8405a85991ba21e346cd813f1b56055e25190c319b102d65748ba11822305c3218c130a6e0a8c4cb8be7061202d43ed8d9b06221e34730405f806a1c6c2f780e90212143c37a84db03ba07a400c85db0bc61a2c15a832f02ae01c425984b521660af402f82bf0c8a190455c8b0516120abc56342bf85860d4202fc2bf0616191c1a6858518ce14dc02f899c869b0b0c61d430b9632161457e42bf8c8a190415f8b1b05870a8c19142bf8b0a2bfc55b8ac5055f0a8c34f82af0616391215ece771cb10ad623282b4821313340844201857a2e945a28aef18562fac19b82b90fba080215ec2bf0c5a2d0c5d18c2517d20af419b82c2857f2acc5668add057e2bcc19a82c38fde08061c583cb07f60b7a0c7cc0315ce18b4602410983de07a4345834d09da11e40c78ae7180a04243168c0305863bcc3c687fd0402366a161c72f03d2178c345871b066244a43bc820905850d362f78daa8663006c29084e0858712d419142a38ffa0822100cb3b173e0e2c5f241578bb6178c70b410995ce30143218c0681d3178c0ab81e905460b0c314832f0e6608043bf80350bb61a2c0c78f031fe2150c29d80e908c2186418d8109035a0c8a197c4a9064312b489d42c38402055c2f184cd1b960a8603e8cf88487090c1508b5b0fa62d5a151c20102ae07a42f1868b0e360a8a15ac4cd00e10a8e3c58209099a0c8a100c157095e1dfc0f485db0bc612ec25a913b031e0804781872f0c52330a0c7c675031d080625d85e3096a44ec2f78157095e01c425c877f0f1607a438d82010c523c1418d83c5054637446e292d51bdd0a8e1518dc91b7a378436691e6854707242ce8dce8403178c2f78071004e006c2dd90ef198644a427085111b7e151c6d841578bde178c14f85e30bde0adc2ed8157216609fc00d871b0d1607c419084670efe1e2c0ee81e9040244a4781900b09c2144429082b5054633e46df8ddd007a42dc45c882d00f201b46a6816b212634ca15acde11b8633f401e8459117220b403c806d1aa205ac8498d3685470a8c6e28dbd0d6e1e8c8998b190c62319a151c60308ae22e441682a30d6e318c19887d518910a8e6f18cff21da01e40b58d53212634e2100c32b257106a663a807d195d055e2f185ef056e055c3c5868b03d20b546ca87951b06006c38d803503de07c419081dd040206a2150c7d90fd22da2121cb6516ce1f545aa42018bc6363c6758d6d1926364c7f886b7051a3d445648059131d06a63c982a119d635b46c9828d16de0e2c5b5415780361c6c34585e30bde07c4190878b0f2a07740f482a703520a7c0ab90d1028a109c1218200853f12bc25a848a82af055c2f185ef03520adc153801b0e361a2c0f883210efe1e2c3ca81dd03d2176c151832f06363c0c21190930486354c03c8cfe82af178c2f781a9056e0a9c00d871b0d1607c4190877f0f161e540ee81e90bb60cac8948f0302ae122c84984af084e090c14f8201856a37a20d4c2a700361c6c34585e30bde07c419084670efe1e2c3ca80190bb606a444c832b06320804894922f07ba0adc78182c309c10c863bf872f053b14cc894852d09c106a63ca877f06de1a2c153871b0bc617bc0f884670f1600642ed8201084e108c18f831b069a44a415b8f03053a3fc429f81a90587148403b807b19f233a46788a1119f908063ca868b0bc617bc0f7878b03ba07a41008da704871e4c12182a105722fd45f687d517ed0a865b28b370fda2d52121c79304862b8a100c2b7040209846bf8d811af61aec1f9822b15c1080610082a11c2608ac556837715610a865978aaf05862c9a100c79307e62cda0f8cc9d03e201ba0eec1dd03de07a42ed85ef0bc61a2c10082b705410c5e2408eca856b08ac15a42ab8d9e0aaa15bc4b3095a122a150c759006a006c19d8efd21321f1c7ef878d0f161fe409483c102b215641bd84631b4107763ac81ef006a07a400d85db0bc61a2c15082b70f1a1e2c3fc87f703ba3f8c84c8fdf078204a4314815906f6) (ReplayFast.packedGroup 6 0x22fc7ec8de70ebe151427684a30f421ebc6f485991ebe15ac699812b024a05742c840e984ee453206ec7811a2e36c41aa83691a660aec6ea80dd1a9a03a46ee92a7095604b40478db1006243bc22188a311523a7441d8113033602fa074d2a7106a353206ec15102c502062f181051a2e17bc6d885bb1b42020406e8dd5094613b466c813f114622a44578ebb032234cc07490151af603bc6ee85451fb215ac6f38597095a372a077c179027103a62f185bb0bde36c40828d171b4203746ea80e919b222a475d813f09da128c0778ddd03821d7c3d88de9031607c20e0c7610ef215c42558de90b46372a077c5e31af616ec2f78db1020a345c6d080dd1baa03a466c88a91d76228c09f84a31fb2464c0778de71bd21a2c3d7875e81d3178c66185bb0bde36c40828d171b4203746ea81911a6602d466c88a91d76228c09f84ed094602040e08dcb01d204a40bc8fcd1bb903a62f18da101ba37542f78db10946041468b84ed027e16ec66c88a91d76228c66181c11b96062c6f48d7b197e44a41aa836d202a0c9c1f080e91bce1ab42598ef081d316ec2f181051a2e17bc6d880dd1baa336445588731b42077c6c7827301d107066bd84ad1bce3f6414e41918f560aea0c5c5a3256103be09f84ed0a8a42440ab40dd8102178c66180dd028a03bc0b1c77f0af103be05a910481bb178c2ed85ed1b42041468b85ef0b7634cc04781330f5603bc37a877f0316228c74e811302ba058c77280dd1af5062e68b92a71af61eac0998db10062110c247849121de3a2488084af109a363c67c887304c224ca0b1ce9d115e3a242a88ddd027312e42558595096233e42888dbf15e2116206ec0ef0efe1d442f18da11a661eac0828d170266023c2f78db10062330465e85bb0ebe1e8409c90ef1b96058c45588a31152248474e883b1d12044c18784990aa2377416087bb0ae637a46f384e30d7a02fc06184b10d421a9406e82f705e208e46df416380624a9c22141398bc603bc3bf8da11a661eac0828d17026617bc6d880310b7644042b98d8f09c6098425781c119f211041408e9681df178c6d08d330f56041468b8133011e330c2ed8cbf0bde16ec8948d7b01de12ac6ee84a91b7e12bc2568cf918d2379a077ccbf1986345c04780ef11463a7474481130aa205746ee8f030962147c2b98595096e0cec245853a81df43bc6d88031158210fa040c5e3053e33e404085e3053e33e40c5868b1b42041468b8d4d198632fc09c8dd50f161dfc6f4912907ea12ac2568ddd03da379c0b385a10f46058c6998a9f17e60fbc077819082731d842f181051a2e04e42f78db10b7613b40ab854505390a7e2f18d4d095e41ba0c5c5e31a9a062c837429d895637720c5c5e31a9a44046c784af031504162f181051a9a41bc2f181051a9a12bc03c8cf883d3021c6c741dd80f6363a082c5ef0bc636c42f685db198600d40ee8dd50946040c0168cbf0b7604146f481c103d210fc6c788a311523a7475d829d09c613e4894829f0f02477214fcdd5094636843b582af1bba42146998b1325890a766ea80351e8e34cc2a5829d01a2034c04583011b4244246bd429d825605346d0876b232615b46ee85a303e312ac6e541dd8206140c0a7834683832b0423684a91b7d041608185e3006a330c65f8385038244a404e84f901aa041482481e720ea07746c741c18bc607046ee85ef1b6200b421685bb0ef249f46ea84a303d2363c1d68bbf15821ebc21f8de7114647146bd41e98bc607760438dcb095e01ec67c41c1870a178c6618cbf244a421489487790f621d7c400840f0e39062e03f8cf881d316ec074869282773f646bd40e989da1d843c68da1027e055c2a2854b1bba34cc28f818b0f72165205ac2eb014644a202fc0e90e361a2c2f185ef00be07c405a877903ba006c4019271053903a609d80b50f1a017c23380e9006a07a401385ef0bc61a2c3b085bb056e0a7c0e0812b02b641d418b848b149e12ac1558cfd056b01ec6c942aba08a128c21f88a3115222bc75d829b0a8a15bc27684391a1d0a6e21c8dbc8383178c2ed805f016a17bc15b81c10ffa03a409d878d006a07a400d846321a215620f7c07b1b15070622e8614827702d43c680e9006a17bc2f187610b76375468b8db11b4213b409f81570a8a04ea05ac05f08ce03a401a80270bde178c3b080b51baa345c6d88de909da0abc09dcddd09560702084c043234d02d60f784ab0bc617bc14d81ef03ba02d46d784ad095244ec6da91651b5102d614d81ef00be119c07481dd004e17bc2f187610b760adc254829f227604ec2518109016904ee6e98dd922ca36ea05ac4a3087e228c45488af1d763d1405a4109a0a607bc01a813b095212b40848d0e82770a6c02f846703d2009c345876109da04ec09f82af1a96367c15591a91b190abe25185450b32445a14dc1ef00be119c07480350bde36dc68e8ddb085a128c7f388a30956378c2a284af19fe08346c0866f095a37ba0f7c5ef053636dc2f78dab03821a2c2f7805f08ce03a40f780350ec21b346868daf1b5a15142ce849f1d4e2ea446488e305ca02ec2b4429b8382017c23380e9006a07a4013868b0ec216ec971843f114e232c15782b9056a1b342d18b0304560a6a15cd2e31b92371c68885450b3213b488b429b85360ad69708dd285371b3475387a900fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371c23681d68307219447540b39fce02cc455805921f105f603486610a323b74034817d1b56415c65782a702aa366c13b83f51a5905f628c8dc71b363b7497185251abe05f48428dc90a8a0504085846d014e00cc6548cad054e018c30f842f0cea1a540818d75037a099483d8dd10ed60abc27184eb09ca403c06982ed1d6a16ec2e0818310b6073410e8059044a19742ff911b11620f5c40b892512721b543a0899a8307010c031842f115e20cc40391710ce641720bec46d006632bc15381551b3601a46968d750a9604dc1ac8265107a223c45188e1087a10fc27181030a4e03d46e8876b073a0e6c2b682ed03960fb43f780d3036e04740be81831d162b5a293cd2d026e37248c98dd1083e3cdc85281b70f6e45a2292cd5f0066344409f84ed05e611b47f380b3115622a402c88631076030c00881cd04ca35d228cc0690cc220bc28c451f89c616ec22045199dba01a465783fd1b3613c613b8d2c87eb181c2f0848709e20fd40b981771d16071428c860889e3181c2f09057090e056c226801b21a10fd62f083e3090e113400d801d127e3f3c3ad812884ef01942178d5f1a2235d4679802f011e0d640de826507e9062e09b8d2c82cf059c0c54259a4fa096408185030f163e6a0fcc27709ea008c0fc44e989d213c447e451d841e08f228cc6132475145e2a281f10b0e1162287c5991ba1009604d80248a173e3472182271c5507867c681e0897f040c25f4287890e0a1a27cc10323d513d6180814d21c513ce3bd857289bb1db42e1867e89b7108467b44d1897633a2267c1451e3507f60a681fc898b127c2cb9278897f141c91f43258602053487180d30046138c90d8324892f2d4c16c448f8a9648f2241c14306d20492232c28d1aed118e24e849f1b59118600d910288bf435c458445d9162446a22bc4871ef911560998d5887af15241eb444f8b761142223d1111b3910ee3f68b9a8853168c3638c108847108c67744038942127c6eb43fd854e0554201814521263fcc2bc84f50a020ff2213c6b30d7a37b2212cefd0d19108e25d8db4884312ec6f0441d897637ba20ac5fd0a75104613a90ca881f107c93544098bc23faa202c42f0809101e08190a4880b20cc457869688071e540a88ff30d190ff63bf90d10dfe008c49f43fb8a4e443a1fcc13322410fd602183e107e3203c24c913487df169416343e9805e41e21f3c1bd102604421f0c133011e01940de83591016212474440ef81de474c0eb43b584b20ed493e43df91463f9a0e0c439088e07021edc10324e50cbe09b832e830f00bc0c342df8d960b7a1ecc40d0f723cda0f2c26f03c90f5e339888080070bcc00143d580ca41c21e9c69d04ca407a1e7c4751fd10ec602183b0879b09d43c08692879712ec33043c58b46229c366906c8783028489443b1851a19bc4af43ad84ca3e4a1cbc0e50d6a228c31687f2871b3b044578fa9244e4352024c03300910dbe2a282a885f7046417d436d8af21dec781857486c311a4780435d802a125c98681d086a315142cb856c869b23347534347892a47f219dc03306c108ee11d841086733c4444e42c7897a0b1c33084bb0dd50cbe337854b06b20464088431b84ca173a18bc3df0ff2428a18ac02d1a8503163b884a1249a1a12060c5430a821c8471d4049894a19ac0de8eb71156228c43988330092201a001c0c500060302189c34503ce46e2048c6eb1b9e02446dc431188ee11b4734430f894a487a0ccc38d03310c2e0e58d5e8613369417bcd6904ca35fa175c155054e012a172c4bd1d950b7e3598d928593107c79442c39b2e1dc46d641df827e077a04fc261013d0b060a8915a857f129c18a4219894e086215ec27522a104462178110857711cc50842b7894e4042155c393072d0a8e3ed898a853f1c54151429d826a4752140c2671989002e033898c80030004005418784ca061a11cc4a31f4d086e03383fc816700c4059420780663aca0f8c4a32179077e25390c483831ae492040e1832a03820dfc42f2429066e3ba8f84832301e469d418f80fa33ea0c5c16b1a3d0626103872a81f7210c07d41719dd236ca0b1c31b1d8d057e03e8cee82af211c436929e8273083c30e412d80fa33fa082c0871ba103be09984a300620c4a06ec2672111024e6968d11026a371a040c4ff08fa1122020c5e3008237742f78db10b76041468b80931baa3364251808109da22a475d80dd04ee1a4a06ec5450ec21e342b485991bd1024e2f780810bb6178c5908cc3197e16ec08280dd1e0615ca020c5e3008234cc0408cc30b7617bc08280dd016a462c846404180820d5404085e3020a345c2f78db10b7604b415d8d4d235e3752020c57d01020dd42f785e31b62041468b8031085a330465e81c70b7635ec03380ef1a66023c0968d4d235e37542768cd90576086c2a58135114622a41ae81571d3a20ec05f80c301260ce438782df10f6214443f8171008206fc403412d8bc604b40af818e825b178c6618cbf0b7617bc2ed8105010203748948d171b62086c6ea8b2109ea15ca077c5e3198616ec2f781050102037405a81390252062408f8cf881bb36c468b80310f0235ec03380dd01d237542768cd9114622a441d8ebb01de37743af87bb1bce19bc0968d33027235342a685930252022c07b80be8273050c0bc8124825b128c2168fa481df) (ReplayFast.packedGroup 6 0xb46e38fe703ae0594456409980a6005c8038dab005a371c657827301f205f4229848b00e20a9c0aa8d9b01aa00d40538dd10ed6036c696871d1eb22f045e281031326016456892c71dd602645e185090fa61e643ac8bc681f30a6420582d681b742146e483db055d029e0538d9b195e0a9c0aa8273032a19d434a87c9083e41d407c82d7046a08bc696829925523d64080871d01b62f044c98bb50dae0cf407d892681ab371c6888fe7027e13b44518823115e03546e8876b096e0ae206ac043083e12dc16b80d51b91014e25d8052819f021c6c2405380a6005c7658e9f0b7609cc7fe817d08a6401c038804100fa33bc67f849d005a10fc25b88a719ee232c970405382fa114c00b8ecb200e01c433a8053019e38b4209841124ca0a6414a821d00fa31d46778cf5255205cc0cf8ce082e700b401f8fe7053a22b467181659042050c0b98164833f00d4180814d02024382067c0171d96401c0be8453091601c4139867500a601f467c8cef19ea33a4676802d033e33840d78ce306b2152c09b810303a2033c67f41d1883e06dc1b58bc109922ef20d7c03519ea33bc63a8463210a03e467b8cff0b2e15143b583db222d067e09f84b719ee165c2a2820481f3050420f907505ae08bc14c810120f5035628b918881a7254c97040cf8b4609da035c4ed006207c200bc4bb002d009e3ca8362802f3b2c0be8453002e01c4035819f239609d42098411029a0c8c13f8299052a09048668345035e034c06a83c307720574271878106e6033c01380f919e636ac87692e320c103e6229807101f23b6a0cfc06b002e05f40cf8d9b1db6114c0388dab1b9635d42e4822704ca06f4811882f25c5067e0be801700d620bc229807100fa3b6c6778cf919d233b4231822707f901ae0be801700d6472c13a841308220c8c13f8299052a0904866834501aa114c0388edb01f233cc6888dcb1b56075c97180e50286228c0d7882324cd03e6231807d005633bc67c8cf519fe0f141e740d5882609d4888878d0bf202b68db91da80d705f4229801700e210bc0358d9b19e6018c0218dab1a2200c476d8dcb1aea13c417985c9044e099487b901b25c6022c1fa406b82fa114c00b848b00e201ac26084c3182101ae76d807d19de33b46708cf919d20bcc1138265040d005e153815502fa005c7ee85d900d609d42098411029a0f3419182950482433418f834509fa034a035c17d002e3f742dd803700d6366c417850702063d1c76d8dcb1aea33cc6e38d2d0056089c13281bd06b204dc0e8883d10b501ae0be8453002e3f7415384b72026119c0c08103006e141c7a3882f0b7610bc76d807d007e00ac67c8ce919ea33dc671822700ce09940de85450b2e04dc0e8901b04ee216c0458cff23f6035420f827f06260b6200bc2a702aa05f403591cb04ea104c20882bd079a0c8c3488693052a0874120831f015a02342ec8fcf0bd61bfc2dd842f1db634446ba8cf31b8e00fc0158067037a12dc6e4801709c2144422c88b11172217440488211fb6074a00bc08b0146005c696884b02d63eca056c47102fa3b6c15087610b7610bc03e8ce119d233d467f803f0056019c0de849f033e12dc4648cf711c621744048351015e074a035c17d054e0894035808d88e6372a035cd9b032a10bc76d8cad1952372c6888d7519e613c401f822700560bcc0338265037a12dc8b981cd1b92371c42d886110c621942a284d9027e3b0445788bf100e224c75d881f216e446c04680610c02181407c80ad051212441c681850f4201ac2c8855f0b324a82144c8230a8a019c8bd856b0ade19cc2c3876f00da1b8c1448884844b11c40be842f1db601f46768ce119f233a401f822700560bcc0338265037a08940e68ce310b6218443184b722e6201c75d881f19ee33d403085450b2e127c09f80ad0ad50d061a0853e87fb09948e641d79a5a36ac6e3846b03ad0fd60a28fae879701ac9654277893e1dac7aa819f8b461b34265417d897609dc1e5819f054e055425d817d0a4e3b6c1fa8275082247440158c7525520ff4671814322610ff6208827523a212ec63a92a9239633d434a8fb70846104c14e8ce1029a039a1fac17d033e0a9c0aa852907fa136c25d8c7507e9136e1fe85290a4e067c25d817d0d2a11c476d846319da108c67a802b19d206f413280b319c2421426d85970a621d843b5852c8a6312ec67a8695210a136c2a2809b028233b46748265037a445c271810301a60bb475a85bb21a21a32059c02b05e602ca1fec529033e12ec0be8c7507f914a6293819f097605f421785290a6200fc76d8ce919da338c033822520ae3382298c4bb0d2a11c476d8ce908c633b4671842319ea00ac1328531096e33da298c359026e019c2a582fb0ce219cc6398c6f0c3e165c0f884eb09ca23f448081890ada464c297c7610a5b0b2467f418991c2239445791fb114e46440c4843e8a5312ec0be842f007e3b6c6748ced19c6019c112882f19c1149e25d817d19e5149604282c68a33021c68443f1992a1a3a059c13f09da02ca1ebc06704490a76234829c82fb05f4034827785c63b2a0bec07d02f9089601781bd06b209941f0808f07e105f621b817d1dba0a9c8e58275082610440aa8fb723a236ac13b82251a22053465780e7255109de13a91d1054e05542088143195e44c495442259a5a)) (q (ReplayFast.packedGroup 6 0x21c00b80a11b9d076e00b8dce8313104414b827508260b6c96380470d221a4c0ed87810781028604c8017014206241578db5093a071c04c80171b4a11dc17d882f1a350bee6bf81bd04ca00cc21682f31d6a16ec0008d37060e40b434882f7874e1a32000c2f304ca15441f0835902663a24426800110910abe00b8db51b26127400b8d6904e60b8c01684771bce4b8446488a503f33f4421f4189802e07e46da849d0066034c0e384771bb235fc6d282f70ed60abc2768d1b031223ec69b418988ee1dac15784e509d6019c2a28ccd199212741ac813705f6464c33886731176241425a81891b8507e600b8db51b2611dc016859d1bb235a46d2876b05c60abc6f384e309da040468d8ff71a6d02868d7809902aa005c19581f91b6a00cc0698d93002e09d4209841105b60a4c14b8ccf1bce47447458f23008e1a4c348878101423c220fcc32b002e0c146c98017063211d497088c9114a37646b4802d1fce10fc68d85bb03f10c666b482e31bcd0c1600b8db485732e349148b6e839319bc0e483d0846b313c9148bec8133026476541ab8cde35b204cc0991e721f241538155004202648d781ab19e600f46af8d111b5600cc2168063002e373c6cd8d75037a09941eb8f931a5a21bc1fa808b101506ae11a815f0356005c15087a30d7a1674019849d0f920a8e23b928b1192229421f85bb084a313a150c07d19f904866cb8d0d05e62ec4186830522a61e441a18120840f36bc6da87a3040d08d63e482a702aa008476d42078f92081c627420b83da313a103c7bf1dfa1fd20e4d13d0d49034e23a80d3071d026619587c9054e05540108017013236ac2168edb0512371c6798dcf1b9215140e48d9b01ae35d20e4ccf3007a36ac0198017085a09d420984110646082c0e441e782d6433c47a806c8393373c67980631aea0a940de866f110223144778813219e022c8c68d2c8133057c77d81ab002e02620d4d0472359026603e847719fa1ea404c88c681af06f4337828d04ca31f204ccfd905f1017e04c83db00be390a053c2750d2502763c98225013a1fb43ee8c66813b08943c98bf70faa2fd202fc6bf1cf90086765801706323bf415c823500be1e545858017057209cc1e781a90d2200d43c8877f04e60dcc05391290392053c967809d09f6008406b41c985b6079c150405f84e61a4400b8319057208d464c83cf0f2a2c2c3c8877f04e63bf402f85db06e6081c05382a108320ff415180411b9e372465781c88547005c15c85bb19320f94020815f08ea1274016843f114e232c94581aa83930a8c0e442b984e6178c11b91d120fe498c93282d51f82036211ac2731f760c6415c83cf0656005c77e848f08262c2c89c92bb087608d4205448f84e6005c16d82d7045e118e081899f054910ee6ba8dcf1b96372469683590d6e1e8c5ef440b87ca057c20588c708ee132a205c07d19d233f467a8e9119c50ae618c80170ec20f3c20582b88847050c092440b82be01f423b8cfd19ea448c67043fd8bee3a3c7ff42b99b56372c016847905710c4e6088be70fb6305a151d1290bb6122c7818ff10a4206b429f42a184861e4c15040a78f2a1dfc44c80a7112d0a8618982a105450fa653687d514e107e608181f887cb1b3435e8de686574b8c2318daa814f0cac05343db8d6e1b3c72240998da6026435e8e4a879f04b46e843198d2609cc76540f18f8a1efc18c86e70e9d0286050908b01e10f3625384dc878b019c1f44347894e0d1a108c49d042108e6032823885ff1f9c17f43c3894e123a1c7c49d079d0e3631b8748839315f40e4438b8e5a3ab21bec03321ed084623c821084631acc118400b885e002a11cc42d0471065e0318196832711e480440ed81da064a1bdc0f91b7103c629180f083af079c0eb41359b76343c09a8d2a86f336f42ce8db881fb03f46dc437384120daa19ecc4b067a31321b5c71705b50d960ba812286c7165c6f14351989e31343e88bec815b104c1dd83e50eba104c056434586f6366a19ec7cb189d0c7e14e8d9a86030d941808c510fd62fc2189cbaf08762ea2180c7e70fca1f7c5f742ff8f9a1f945f942bd846a0a22027c0350136013c17f42ab85562eac5e542ab85560e3c1c18bb685572e4c1be8b9885470dfc5dc42a187160de45ca418b8316366a14ecdc7027e34420c5c18b1b8d0a266e3850f1b9108d62ce85a31ba508963c98ed718961f5c5f642179bd216746ee41d783ae2c941558b9d06fe2eea090c931024225b415187df17f5081e13985ed03ce3bd416d41d787da2e5c59241d188f23f9a000c86310720002035c13f00d502ce0de8265016503ee24f8350802f12cc07d80171b7106be25a8eca8013046c004806c835701f467b419f810e36320bec78d100105ce0ae8f5281f712cc07d4165827e464a080c54b026e09da07dc4bb01f503f60438d8681f7005c07cc07d19e1036e9778d5c816b33e46738cef19ee33fc01985c9093a11d48d292e081331b4410b4053835633fa00bc4bb0cc212ec00b8ecb0132472c13980f922023a7c7fe817d08a6401c245807100a6374465788970efe366c0538d2d1eb22f0425b90a3177a1f645e340a7816a0fd204cc17d08a6005c765900700e20a9c0aa805319e6372c6578043013238b4209841124ca4aa410e80a71a22035601a8301029a03f487040a79b56) (ReplayFast.packedGroup 6 0x3f3c7b740f1894e06246558d5f1ba232bc68880f10442366c18f877105e615bc0c18004834b1ecc401418984d6357a074c0e91b1903c620b80f08243105c1db8f2881e31e2479440e9810e372204ec90f114e3afa02fc09100be45d40e4809d002e1f24048805f0312016c07887a3040e313a04ec09100be45d43e4805b0512024402d805f03b61e8c00b87c9031217840748c47024209d41398d9b013a0b3c8798b0906162eb204ec7c9013a2fcc38a91530f322eb43ad83771799048602f8fb7012103a6700868f04ea366c0ed87a3189e311c62a81210fbe1dac1678c531c622c248a981cb1759017e02d80910f92005c074805f044a08d43d181a51dfa326411f850b163108d611280170f9203a402f805b0122391473e82350b42387427f8fe505d215cc115823f1b363bf458c83f30faa2b8414f8b14846b005c73e8e450f92017c04882a30f2a366c1f98bed069608ac58141c98f920af2074c05b01221f2400b822501e21e8c11a8efd0f2a1e440e485a101d209cc345894d061a372c35b8bb118ba090c0e58b191dd60b3c04e42439c5202040668e2e81d302440e487951b361e4400b87c91dfa03a414f8243193243cc6e586b717620e541bf83e917be1c246a34235844a06960d28090844b016c3e4828901e21e8c02d81c9802e029c35b8dca81e3016c0ed40e98f92072404e405b81d2016c04887c9002e03c40c4859d189e1e8c0ff40f181d2167411287a301e1089602d801703ff021c6c940e980b6005c36986bd1b25016e2ce80910f92005c02d81ff031203a462787a3014103a602d80e883ff167400b81ff044a1e8c053422580b609120ffc05b002e1af4366823480b7167404887c9002e016c3d186bd03fe062462741ff80b61af43d1859d01e3005c053c7c9189e48a477e80f080b7024405387c9002e0a74157818900b5051e015800080b70a84171830900d2178430f859d16aa313c62187a50d1a051c02d8224828f0a9c16582cf21e62e045818ba903fe0a4419b81cb028d016e2ce83e3090e14dc608805b13310abe14e80a70b3a1f2400b82af05723bf434582730f92310c17f8eeb1e0a2c0c083805913310bfe625809d059e43cc5818fa317510ae62ce829d0122005c151c7c9054648a419e82090bd61a32151c7c905450abe04880171f760c245aa42a386a203c60788300853b005c04887c90d9a379c14e81890d9a379c2f084c70b3a0a8c16784d507c6121c29b90208547121c189429d8122005c3668fb71bcd062677e860682430bfc5448bf0814f167400b8275031204840538245802e02820e4ceeb05b5029e0c4801704ea167405381218f460722053c091002e029c30f8120814f104c13a82db002e1f240f680a71dd6027211ac0851c4d062635e86cd0122005c090c3f71bcd0246048807123d102460c48071002e024409042078d7e36220e4c7c9046a313c1f68efd0ea60c041d982d2812312d4048419f854e47a20c4c0710242058e0428098824301c433040e9802e1af4050c0851aa1026625a82c680e301c46e480a100e2026407491af1f5a067a074c08700e2363400b80710142378435e8daf085a02648d78d9f1af234c423b84b51b7a00fc07482e31ac60f5c4178d1481d336f46cf8d311af20d646ee848b0c0630845e082450b6d02860388dc9013202840388daf1ba6005c6f084b50622448c47d8d14814301c46e48071002e0cac6e98d311b5e37842d180650a961af42168d790cde11dc83940718f92005c05087a3024201c435f818901d2366c1f981631ae903a66ba8283039203a46af4163854e0a0c15c875317ee058c103420b850607220c4c071024202841958dc71b5615142168d7500ce0622103c2a7050648b45c641898d7e19bc141820680e304846c4820b0312048405087a301321f2400b91af1b3612d4038861f054636aa105c1211b12082c0c4812101421e8c04c87c9002e36ac21682af1b3601c46ba82e31b36019c3378305065636e46e388fb22f61dac14e9290860b366c216818b06324b8c18243199c1a154470543058cde019c420849b10e63aec8c98e0b02d238c2038c48b00e230ac7ef92291dfa0eaa157c411065635d46e3827f00ce19bc2a28207a4863dfa0c4c1210142026435b8207031246bc6c482a39b3610b47d68dcb1aea34b401682e31abe00044178d108313081c09080a1041606246c486b71b960b8c6e38d9b094615142168db91aea357c23681bd04ca07e63378c7d0f5a1a7422e41898416081c0508155024202641958caf1b8e36246dc818904ea357c6ba802b1fb211b445181f8841712d404c42079b560486043820b01421af42ce87a30f92005c01582071b0a082c01580a10d7a16743d187c9002e0484103c49d0545048600b809901421e8c2ce86bd04160abc0e387c9060a081c6cb81211fbe48a477e875305b21a3425a86591b5211c41d54121838e1e8c4178120860b005c18287c51fbe48a43a9817f23ae0b5c25a801f04ba36a40948d971ae20cac6d6832f1a510c164c489871ae236b433782ef05f712d477142af81421af42ce87a30f92005c2088753189d082e10580a10d7a16743d187c9002e356c24e802d0545082e05086bd0f92005c1058d85093a00b423b928b1192229421f85bb084a4b72105c0a10d7a16743d187c9002e09cc10540a183b6))) (q (q (ReplayFast.packedGroup 6 0x19c17790870d86138c1628de6818b4be4238842f018a34dc03282ef0d86499411b8de6818b104c0ba827c809f11c42cb85571ad20b4469b83131b4a1dc41378137009e03146f386c7083a121c098815914510c4e24f8d7f005600fc2178545190241ac18942d19ad211c42178545093e0b446b48da504de151433a849f1afe09ec033866b037a0bbc63e86c704fe4a5420e42d182ea4154209929b1afe00ac01f842f199e3204045918d2115011e25a8047200e37aa023c04704ef12e46f04047808e15142cb8dc3007e11c4217849f1bd635a469b8d7f005601940de82771bce089c1688da5061204dc08083d71bde346c20f80371fba16ec7e9892f10b62184431808b115e47ec75d881f216e09fc2b580610a220b5c27180f306810b466b482771bce06f401585450b2e00fc238842f093e0b440ae831d119223bc97085911bde1e84191c78d177d0c76032884710123ecc189c08b011a346a168c413199e41542088297222909de2be803f085e12f42f0805b083a44446d283d720ae346a023cdc31bd611c40ba9055199e15142cb83131bce0b446d28047052e3e5468d813f04ee422c7cb8dee808f333c1688da502ea41542a2859700ee007c0238365025609dc6f78f3f083e433416c42d182ea415420982752536433489f82d0862705d42be84bd0bc2016c20e83a906260a5c2074313999e01dc188c0191f55060e361847b1d4e231c24f866b20d245ec6ae40cf80fa033a07fc4bd1b4e016c6cf40c1883e49c424387471e6e1edc3d781830baa030407f908b1d16184c5654183883e3cdc3d787b70e8e121c93881c50cb603fc3078182819f05c418882a1097a0c7467b8597019e33e400b8cfb032a12cc2438cf108e20c4c76d83230d8e04b420f874717ce304c19f8743128a20541ff837504de09ec59f432388e210bc67b85450b2e12f400b8cfb093e25ec839866b19d10c4e24384bd002e33ec2f4823706261e9c363812c863b033c67c84bd002e33ec259848701ea33c409684710851033e25e801719f61b0c23d849f096e33dc2a28ea711920c74678842f019d0c7625e801719f61b0c23d847d06250c6676d906919d10c4e67b8ea7118e151425e801719f6127c674897d2099014e3b0876700a50c4625e8660861709a467442ff91260e7215ec54b0cde019c0b4826510e612544204055893e220c405805505dd09b6134834682e305c417f815f04da356c24f8545096a36a423882bd093e165c1828db1085e151426587a90d6636dc6d98d71037a07e413292ad1b2d0c1621c907723910bfe6da84bb02bd0b3e3b082c88587475c2074171859e057c6b88067097636d4337817105c60bfc6d841719ae212ec6da866f00ce127c2ab8db302e20b0c792890b096a36a48bd826c809f11ec36180c4809b01340274301892e3cda167c15f1ae212ec0338db50cde0bfc6d882e31062109c25a8da9085e11c416742ffa24a11ec35c842f059f0bbc136c4b91b5d027e099809f0aa209b2165c59706dd00262a8816b00110aa614282a90086180c248895e857b23243d68d708573168c1b142af8a9634c2111c5cd06f9082e3d1820a818f088c06342a988d60cea062c4a1018a12647aa84ca85471284234918f23050a7e826890b24410a762e2866505b90a467f6868c851305e413ec143036909b61ac88a084d7152c2a28e088493165c8e442439a1e3664695808f0266483c6b942358b2e151403540cb905a43b2007c00f01963642074d04d1145032e8f481af046a03a4065800f1b0e11c41598ecb1b0a365420b83751e3a34241608d95191a32440ca8d8b0b2e09141218d8f090e1d1c5f386511825090e2cb86c312fe090a122c12b24ae09e2121c5970a8a10bc361846f17da0bbc15483ff0cd2199c27784e71e2508d60078d888197003c07482b323d2362411a8d851d9609148b98d250aa2360c59891731a4a019425084bb03fe2fe48bc890b0196363a11acd89046a36147658243048b12d407e42439b16165c2388487182212ec16f42359b12360c6c58d8f0d8611ec75388c91e3208646b6422588e642da110c1df11ce3f9a067c87719d1003e110800f0566033a110c00f0441069e36281a684430acc6d541c989fe13cc39a8348831311f4608400f810e003a046c14d1e5d003e6e6800f039202348f4800f044a08d40c48d9b1b9636e4136803909fe11442dd85730ec21a0448588af00f610e41108cf2846b0894249808c844b06bc074800f1b96072c6e38ecb0a8a36e46ba800b044312ec6e7408d801e02340e4c6c51b95062627f90ff1ba102360d7800f0a1608fc8f48189157e09f404684ff21fe0412046c00f047e142c0c48abf04fa372c0e48db91b8e357c0468221034e2bbc2228af6844315742ad89cd076e2c5a103c1752081076e0bb83670845072e2538dc6839308fc2858b02834f171c87e40f187720d12007c1af23d2003c0988104801f121c17e800e809717a4226400f890e47a40748ecb00960414124800f09fe447c2258f6f0baa00641b684bb0ae6069c0d6807716a63cda007c1050e8e3444243800f09c613dc09c8dc70a8a03c432d851d0cc504e618e810707f5003e3a38ecb031214ec48f84bb0df2371c0148545094e357c6dc8dcf044210bc00785bb0cb604e4331400f9d4a284c007890e81e316ec2ea80f08307) (ReplayFast.packedGroup 6 0x415c2718077059615ac20288e0817707fc25e80fd23d2309c28c80bb019f364433286b3248e11c4217849f0b2e0bbc1828d8f090e25ea05dd247184e11c424f85970a8a0c146c7848708ae0f8c2f0844d1aae138c282801b06ca04ac0a182cb0ad6360c18688e105e625bc20240ad896a013a03bc55704f2342202ac4170f120efa027c00705c9011e4c48efd1309007e209828880330a347bf400782e2011c00c84b5000d006625e86610032001c00f86b300fa33b43b88ce9043209b44888ce31d7612c467b80fb025604fc7958ce0803f0064003801f00fa33e435c847b096233dc2cb8188803f01f467d8ce900ce19bc3b18ce119da11fc7be8ce705e60e8c271849f0962141467b8607061a165c3b0897105cd006625e8661003e006400382f908fa1acc3328067015900ee2588cf6803f006400382f900ce1acc3328695097a12c403e8cf70b2e007c76d8237050e4a3467f827f0ea61e8c4c181a8803f01f467b80670d66199434a802b04ce06f400f8ce1007633fc3a6805d009d00ee67b85450b2e00ec4c090f500a9013e944890f1222217c75d81cd056e02ec15f401f8262013c67f801f19c5006600c800705f211f4033866f00ee02b603e8cf9096211ec67b897d05dd01de23e84130d7a1ae46f48de50f1a40c413a8f7d100a20040f980ac809f026c046403b83b6103a00cc3f7031d001e00c80cf009e001c01d84b900ee05f2070cddd2632358a03bc471085e1acc332806705de37746cf84391e22086201dcdbf1b3211ec01d84b91b7900ee3598ea711923c6410c8d72800f033c25e8155009e038416380190d661994003842f093e12e401d8077021a3774698843907aa22c2086c471085e127c2cb82ef060a0194699403b897211c4217849f00ce0bbc6ee8cbb001601d41574007897a0554067804f01c20b1c00c86b30cca36fc23d8ca7093e12e403a8dbd1a5609ac2cb8ea700ca41cc46488e31e3220dc42383cd1ae610c40098433000e34ac0328597194a32842098375093e155c0c18271097e343c09a8fb31d1a15b415b835506be1d841dd88fd05da226c4bb819d0179006600c8471019e10bc027803b02b61acc3328487097225ec086415b897a011421786b30cca019c17786b30972367c10c826d04d2242c698874d1d8205d46f1813d050e358a01dc01908e2033c25e8045085e055402786b30cca00ec25c80771a460194086c2ef1af101de6458074807700fc23884bd008a10bc33286b300ce0bbc20984b9197601d4698854b04620ae478e82871a2a41ac6b14019819e013c0aa8d73097a038416384b91b7a121c35980191b321dc410c826d04d2242c4888d2b1d823aec0ba84c5027a138c8cb8d5c8033121c00c82fd1ab9006665384bd01c20b1c03a8d2b082612e46de86b30d2a127c015801f1b8a0b2479b8b530031007e0de82670a8a165c3b392890f46242c4888ec1117e3aec85c8591021a03ea00cc267194e01d46958413090e0b6411d821d04663c8c03b801f003200ec046844d1a1e16ec1ae906a80eb104c0ba929b20aa422c8eb801f2319013e03a804f02b212e40be815b007e11c425e8045085e127c033866f030a1ae418286030016025417782b912be152c3d0841f04fe34c44019007040e0b643a58240830b19bc0338471085e36846ee90ad208e0bbc43988b12322401c34e81851ac9056e0ad817d88e2127c6bd8d7902c7165c182415b897a01142098471085e19bc0b1900702b5058e238849f0d720c1404a82b90f4205f20adc66f00ce09d420986951bba0bbc35e841105b637a4149829704820d4c7f1415988e2127c6f283050b2e12e46ef4075809e36fc23d84b91ae636fc35c8dbd1d4e231c2cb849f13024712027c04f097a011425c848702c611c42178695093e155c0ad905707c6178422b84e30a0a1134186801b0032475c20787c500ea03fc15c81590ab21c745178963146a282450a86bd0d320e0c1738de282b712f402284b9090e377c6be8471085e019c337815b05de107c2134163897a0114209848709720fdc6ef8d7d02b715142cb8471085e1a5424f80670cde1eb417788b1084e46441648f370d3a2d4c5b8404f8aae079416383ef02c6013c6e08d9920ae0f8c22b8d0f02b614146ae82f3061a282a0f2c4870d2a12f425c8dc11b7a1784226805b00320b0c6e2416387ee370209ec66f1f524bfc13f835501f3477c03b407582ea01dc1f882f700e9033e0678525097a03e41bd8471085e01f43598665093e33e418284390b46165c458812d19ee3c641ea841f19c60a24676821919d103e625e837b08e203e409e807d097a33b476d828706161d34096413d890e11c403e86b30cea155c676826f03ca1d344858913025a22bc467841f05921d1c85b8ea71e6e144467b87b1082903e624384bd01f20bf476d40f980fa104c25e837b007e11c42178ce90d661994033826705de1d3467b812d051204c4671906b19c1033e29280cf093e155c25e80f908e201f467d8cf9060a168c2cb812d19ee107c8038edb18d6089c07981c1036e41ec2dd81791fba44440ac40cf890e12f407c847100fa33ec82b83e308ae0fdc76d8ce10a0a33b418682f3174a13245d0404782e2011c067404f827a3662023c16302aa12ec02384b504ee15142cb849f1b8610bc238804f25f203146d287711afe)) (q (ReplayFast.packedGroup 6 0x370c13b8eb70b2e0b4445482a31a6e3aec36383610786474c68d8f1d1b49060623b842d0cca1acc0c18d61097206020c1c6b308ee10b43da8eb704de099c45188a7119635bc6bb8c8b00ea3fec75384b91a6103f625a80fc830335546b1815f80ce0bba07ec001000f12f476d807d05421ed41338ce8800300046c2815f0976001c0af8001097a06040c191e903fe03f40c38c991b21061e21784a10d66199425c8d8d09fe45cc44e81891a49060e25a815e8303001c0af8001097a06048f481ff1aae364476a85190972363427f917305d234946c191371ad9060625e84a123d207fc6ab82df0cca12d46c393191b1e12e46c684ff223e45cc2dd8d251ee215cc4859118800f00040038d8a82bf000417240e1828a05e4060c12523b215e200cc66f003102ee467828f216d01de0b485511f31000600084bb0002001c0af84bb097a05542598661097a005c0c784a11df613fc8b984b700fa33dc6788ce3085e11c42a8807719f21b0c05d8ce90cd64134485889c817733e425e831880ef0304243812d0d8e259202dcd071a1647e468e4001800e055400080771b5a0ccc6da8c9f00b636c405d8db3097236bc0cd8d29096a36a479c842f007e10e468688b1011e35c406683c51b6e0e846ad40bb9b62327c25084b91b5e066c69480650aa245e4892405b897a016c25c908f00e236da02dcc9f1b66128402d841302a202ec6d7807515ca3cc40da80e71a523434083817f0aa200a404784b51e463a2c6d48293224e10bc9468d711902356a05dc151082641f202dcdb3193e365c0cd8d2905f612e46d7855100ca36d433284a1096a36a42178f710462242c2ce805b1b6e356c20f82c91e6e08dc24b40778002057a02dc4a104de4a4c79282cf1b6d000600380770306055405d80e10a4a326402d8dc31ad210bc01584b909fe20bc8b98de105d2346c69b8da5000235fa02dcc9900b610bc01f84b909fe45d4417917305d2036c0c281811aaa17940668d6a830310e445a88f1116e2044458886d0d72180c27f8471097a31ac11380f30382193c2dd87370bca112429f81810a22061c69180cd1a71061e2a881691b02167494c41859aca345c6bd8d33030e368206dcd9f1a2a358c6bc81871a61016e64c8d5d0056016c6df822709fe20bc8b982e91a1e34ac6cc82f31ae6036c0de91b502d1016e25e84090972371402d8dbc81c314940aa80bb030a03846f58dc31bce1284361819d25f212e427f91731bc222740e48d36833b379c6f58d6920d235fa070c18502aa02ec0708ed5097245cc7548467033a35f46f28dc11a32377c69a80670cde10e430186b9085e00fc0148551011e22c445c89551e762024095824704a204620cec4ff22e612f425c84a10cca1acc0ce81ad035234cc44e81c99ee2242a0d6c6651bba06a619c8438833b13fc754917309723b546de8d0f1a5622742a88f3b121604ac0a88e9d03023d0c74440e1897220bc8b980e11bca37046b38d191a6a10e4217803f011e22c41e28d7c81c345cc41784a1033a10bc01f80e10352359468b8d33005615440478c811af506a601f84710d6619942509319060a0254690858100ca241a0cecd5d1b7e41a46b94189a38e242a0c2c155017606140c484d71ad106266e1803f085e37ac25080bb005612e40d091731bc2346c69b808f0aa232046bf418582aa135c0c28dc11ace10bc01f81a122e6346469a8f3b02a2368c0c38d7c830b128433286b309fe447c24381a10b76112c00d8f3b0ae605443b0827b0cfe242c48788af10be061423890b70a2214f4270853b035a07241b541859aba35cc687831b1b3102ee0c28dbb1bb202ec6ea8189033a401c6b0419d9b76375421c88b110da12f40228227038216ec25c8dd31aee033409e84471bb5062623884031bae0c1433280950972374c2c0800b1aed06160c285e1097a36ec6ec8d77008a0b8c6b084b91ba6016c6ed84df1b3a04f443788b3232217fc24385de827b09940b48d2f02ea04f20c2c4031bae12e46dd8471090e061417e8d60830b376435984bd008a32cc6e981852516376c20f82c91e6e103c3ac831123ad06163328cb31192231c4368f711a5e01d40ba8d9d04de04f46bb4183896a01de00380771df601f40c184bd19e233f467d842f007e32643308ce71daa46bc6708ced19d2061c8b98ce28307128403e84bd19e233f433286b319d2060c76d84d719f210e44588f191179060e25e8cf10cc23b5467080290d6600fc21784a1263233e488f91730b7643d41404077896201da0b8c17923e901de003815500ee3bec25e8171094201f467e8cf719e210bc238803f0cc213fc8b98ce300ca15444838231037e33e42ce88b1090e04b485b844b0392144400d84e082e33bec03e8cfd19ee33ec678847122ea17940868cf9025a16743d183050922025203bc007097a055403b8efb0cc201f41508cf70cca11f47548ce71f0e338404085bb09fe12848b9815b19c633b41378f331216243c8e3885f002a167a03bc07d1df633ec27f903308fa0204198807682b705442ba4135884e37aa086ccf90d7233f2067c5a9097a377402d8de88177376435c8dd4815b3f7c4ed878d077d01de27f8735214240da027ccbb0b3a334a003c04f0976001c6c2804f015a001c25e80fd03fe02ec06792471a4a152c0328471093e165c1828d8f07c6) (ReplayFast.packedGroup 6 0x16ec2e585bf0166242c82680bb0f2e05140bc901d08c102ee23b890b115e42dc2698ce118e631bc67190f502660d642aa8eab014102ce79292930a5d02860168477093a242c48789131d3a22bc45388cf022642dc21e873f09950266359866508ee127425e8edb0b9a3adc3da80c911560974585891302a2104c798867f0ec249642bb405380fa42142588cf11f9233e4417823700a6104c13891dd25a24a343c1915c80a701f46748cf11f9233e411b8ce30d6612f4585835924fa040c44c899500b22b5a01dc1bd0325001e00384bb097a198425e8007002e00040168477093a10b403e8efb19f600ec67b85970a8a084467c84b319e233a4033866b10ee41340b682ef1162228c67086c7030100ee25e801700fa33ec77d849d00a600ec67c8ebf0d86171445589130cfe19ac268403b9df612f400b8cfb00a612cc07a8cf1025a168c36382a3189a339c943879a800f000423b8435097a0554003803b010a04ec04c80a11bb2333c25c8de10b2e15140598de7096a122c06f8d3700ea369447d80ba81bf165c23b8f011a36040c95a8d7f1b4a04041ac8def083e41ec0db811d177902ce25c8de10a8a165c23b8435097a02446f7834f0166369405dc06b1a3502ce20f80fc8133021409e80b3013211dc24e842d097203bc25a80df00ce19bc07f80bb11463f9c47d8136817722bc21c80ba826f345c0b18d1481ff36fc6de86b905dd03be24e84b501be03bc6988d2b1a66151400540ef8cde019c25e8435091600b423b849d085a152c1ea8239106622c446488a3087a138c077800b216e345c28881030a7903be6df82491b79037e0be8d728167021409e8099005a11dc24e82e30972037c25a80b304ea104c94d92b705b603cc2dd821d087e228c456882100c200fc6b98fd91b7902ce25a8477093a10b447d80ef00ce19bc0598fd9208e42b417788a3116221cc7f38d0b1a1e34141e991908167358c6cf80b31a2903be6b78d79046a341a06fc4bd086a0244171802d08ee127425a80df04ea10448e88293052e4adc2dd843f114603bc6988fd91a4503be209842d00ca152c07788330cde322c6838f232365037e23b849d085a037c6988d231a56348469385970a8a019c33781bd04ca07e483940df897a10d4048802d08ee127421680650a96054c07780df0cde1eb40888833116221d44519191216e10f428884e302b20bbc34e813701fe101c68541378cde152c09b815f86b24c747c741599ac60af46cf40df8a9601946b78d791b0204dc2cb80df0a260b220a9cd5d1ae60af46cc413d88ee127421a84bd1a9204f46ea84b91ba635dc0a98d2f096a05d46dd848b20aa0c14301800b0c362a3a0a9cdd30aa2002c25a8dba827b32cc0168477093a10d425e82e31ac235dc25c8dd30122376c0a98d2f00ea12d46dd8d77037a00b46ce88fb027a0994689886f05e6217c45981d5039a46442dd821d0749054e3378067085a471c2a888a3118a10fc43a85bb027a111a09dcdeb1bae353c09d8159096a370209dcdeb08ee35f409d8d350972377c7ec88a31fce23ec68c413b9bd635f43378477093a10b411c83d51a3223243d48ded083e12e407ec103081e05fc0db40df8a8a238475d8405069902ee09d8ddc8077001c000802d08ee127425e807d08020a8477d8cfb0176031401d812d0b46448c3d48ce1119200d408188a5087a0c942718b0b1e8e0404671403b80fa0a8425e8401018a1ae41398477083e41d416b822f08c633847f388a3114e22bc46584391d4e00ec1bd40c584e633e4020823723c641fc16a80351f8502ee77d82a1097a01f423b849d1db602ec67c810d04263f1c1bd88a711963a9c01d40bb897a3b6c77d82a100fa100423b849d018a132435e8cff069e0b2405d8b0b0ec2338409f84ed21a63f9a062c4bd1db601f463782a1080200b423b849d086a10b4062812d0b46448c3d4809119c22324463857d210a12c408188a5115e338c6788999087a10fc85b83d50b82037c336838a818b0a8424e84bd0f920d3c20f82c916161e1405d8ce1061a03bc276813f05e6338c1658ba7174a33dc29a92c281770d3c585810320f6050467182bd19d1001e0008477000e03f40c18085058e02ec6ec8dc304ee03146bf8da504da088469b88fb1a3502ee163800108ee10b40aa86650d6602ec25c8153030e0bbc7538067119222947f3815f11f6341a0c3c4b9197634c403a8d791b3e23ec10c8d15121e229c7f341538d66199423b849d085a01942a583d505de08c416e829d116236f46ee82b90b76464411b83a481771acc163800108ee12742168155196636ec7e48d771baa019c11b84b91ba6054c69780751b3a09a40c3890b122622bc05d904c830f3c9494987610592376a0a9cfc91baa1acc332802d08ee127421691c70aa2228c46381bf087e4a2c45885bb02a6376a0c1c02d08ee12f477d807d08020a841bd8fc919f208dc0c18ce3030e338401a8141210a026c0818cf701a213d483d85970a8a138c5078200830f448c7f38cff115641d416489132005060e0168fc919f2199423b849d085a01942a58ffb07aa08e411888a3116233842d18181887a42dc081923919fd03f625a80fc82bf34c40af8d2281fb000423b842d00fa0a8477d86650d6612c467b82ef00ce33a2003c00108ee055407e8007010a0b1c0c08dd91ad2)))) (q (q (q (ReplayFast.packedGroup 6 0xeb48c0831a80e30d6408c406b828a34aa011c14f15ca140c081882f006a03440d8893500460f740764001810e000202dc78f0591014e4158f7880a3051420f8747081e200c0bb8fdf0249013e335904d233d001e83a907b24e20b5c0fd81b4800301440428007000210d425e8d3f0566013c0388d94809f001c25e80010566005c6c980511b1a013c0428d3f093a10b43c591a11a4a01942a880530aee138c85d88a3035620ca029c00700a2363402780851a7e12f400082b30f16468469280171b261274216812b029e054428c8d83011e483c6b6404f800e12f48f48007000212f402780511b160acc0038d8d1b2a000423b84bd002e364c3d488c71fb235b2027c007000212f40278ecb1b1601446c685970a8a014c20b834f1e3a07a428c82450409014e00384bd002e07fc2a285971d96000423b849d1b0601ac28c810300a6361c18281e900b604ac841838080b71d1c2a28597005a11dc0f884e3214a144485b88b1116a238c478858f01f5014e00384bd035d014600384bd03d5013e0038001097a0aca003c053000e00040278085097a12e400b84b5058e00b423b849d086a10b402d848b00ee033c0288ccf1b8637846f38def007e4a2c2ce80d3118e35a46bf8f3904e6019c68d819b167e34dc04791c7049a201a028c4bd002e12e42168435093a12d4163805b08ee122c03b80cf016a01f405080510167497c7d6405180a200fc182916d0b3a22c469c8d810aa21eb2028c4bd1ae637141bc8d2b00ce19bc02840a1998635ec10b819b00ce19bc0288d3280fb12f400b80cf005a11dc24e842d1af2378c6ee8d151b7a32ec03e80a10166019c337803f060a180c0cd87d504e622dc45c89551a62204404786491026091c5a340b5897a10b421a849d00b60962059c29b1bb902866ee8dbd0426358a03bc4bd002e1e2c20f82c1100a46844008fdf00ee07dc0508da50756132415540a18f1612f400b88010f4201f4121803f07423fac0c2913b25a901f66bc8ddd1b7a19bc35c809480ef053c82c853720f5016e00b82e30122423c6f18def1b0235ac033866f23963eb46d380771a71013e02980070002055403e8085096a0b1c062804f00b612746ef8dc1198e37940cd8d350aa2022425d8dea8113002c6be405b897611dc24e842d1bbe37046638d191bd6066c69a80650aa2016c11b80b31afa04d46f6866f2001016e663819b1a6a023c6ef855100ca00fc6f5802d093a10b46b383e71af9013e06284b5058e1274027805b011212ec2168de7199e4be475f819b1146471c69b40898112066c6538fc919850226332802d08ee127421a842d097a02247e48d171a6601942a88f71011e08c40df88c51146085c458884f087a42dc271858721fe3d040998ff8811312742168d2b1b7e471c4518ebe80b737746de8fc90841013e23b849d097602d411b80a1009e333c6e192f90166066c20e8d370d8e0222027c0a1016a08dc25d8477093a10b4059804f028a05d40da84131f59013e359866500b60544209928d1e62039c1498297020e422c63d804f00ca014202dc6b30486016c6918d271a7209a420d928a80b71acc33284bd00ca15447b8823112161674181805b07f23602050c0b5046e12ec65a8cb9084234546de8cbb1af202cc0cd8de31a62028488e8d9e8143023c3598665005a11dc24e842d04d204cc1ac8f75252644842e585bf0142154c77640b5897611dc24e842d019203646678d6903363adc05a8d3681b303640cd8c8b031a321a06cc66508ee036406f8d21031a348a06fc665005a11dc24e842d00ca15447b88231037e228c2ce88b1087a3adc85b84e31a0a35ac2c390ff08aa3f5206cc49d085a34ac6ae91c724a903266b18421031a35e2062c4b51e720b1a05ac551013303a46bf407d8972014e0298007000212f40aa807d0cc233dc6398c6f005a11dc24e8435085a12f404c8cfb002e33f40628cf9021a02d41d08cff25c21e8c2ce88c9118e0c1445288bf087a10fc79c84e30b7a33848498ce300ca15447868f0f0b2213a446d851a816b10d40628cf9093a339c05a80e50b92107c8e588ab15ca33b44318ce1063633a2062c4bd0122423c67f409999ee00b404c8cf90422167467f82c119da33a4185866b045102ee113826f0189026667b8099017633f2062c2f3044502ee23b849d085a12f4674866b01763b6c11b894724ca33b413480c5025a1b1c9458769229d03166768f7b19d231d420f8f8b24d21d1413f8295018a338c0a29131024e0e340519144818b019c2a890be817719ac01684770b9a418c13381bd04fe3dd463286c7043a3e2c67f409999ee11dc24e86950cca1acc04c823719d202cc096928b1192233c78c89211efe09fc946931519d902ce20f83010591014e0298007000212f403e8661097a33ec00b8cfd005a11dc24e8435085a46bc0598cf9021a12c4678848b007e084c21c86031db622c445b88b904e622944088821087a10fc27185bb20323d2c84985730c9243d4671879100ca20242a181bb01e6041c030821d01b102ce67d91af19da12f400b842d0c3e12c4678803f018a339c4178ce119d203841eb8ce280a7014c25b82a080a712f43308001000e01f404c84b119e23f2467c823724ca0004003809900fa12f42588cf11f9233e411b80530d6600b423b849d085a2c2c674830b23fe) (ReplayFast.packedGroup 6 0xd6a02bd1a708d6117a027c265020100ce256801703023b7425b84b3046a0214019804f00ae0564000817d0226063c2178043017206341368176817312fc0468101011605dc0158c80810b013c02b80b8809f00cc11a8ed5026a12cc02b8235006605f409e804f02ee03ec089842f0052023c0b585510312060c27f82a7032a018c069818d0266051c0ab835904d2045474d810111620214424820311220894485888f0b7614542b98761073a0e6c34082f10d820f1a069c1511e75013e0198057046a12cc05b80d30a0e0a2c09882c502b2000408985bb02da04040c7842f0ece05dc133804e81a700cc11a84b300ae02dc05cc159094e04d40be813d0226024c0b5842f01d63f5205bc1a109ae447c09a817d027a04040f885bb011e05ac79d812b01a605444268849031a218c41c826f05e602f402c800480af12dc02b40b1a0f64664845405783ee005c0c08edd01aa00cc11a8c2700ae04f409a8545016200a405b848701f605dc23384a7008610bc43b88b121aa02e4253904d121619ac233841f01ce037434182190ec2171c0c6812f0202050c1388214816f035409e80b10a8a08d4019805702ee02dc05cc25d04d2038400340b7894e10bc0318235006605dc335884110e6413448588771162309c09a841f0052010c05b80fb08e6435407386830172171c08040e7894e21dc40d862d0c42018402780f30ee206e4070c143031902e610c8201168902de0bb841f01ea015c00b82c91e6e0a1c3a387610f6e040402792010b7609fc0e282d701ce048413d40b18a8a00cc11a8c27026a129c021842f00c605b42cc876702ee19ac43b904d0162421c40d88b111c2119c24382b721aa03ec05b80b901c207ea058c7670b3215142538043085e018c335904d210e238427182b7016202e46408101058a3c8407d85bb03f50376335904d20c90356019823522e60562052c63b0fe1017600b813a806712b425b8edd01fe10b400b8235006604f459c8181014a05f42a8805d031a01a4011818b224205da02ec0a502fa03d400b8181167200cc11a8103029a00f41208159218205b43b380d5020205dc2e6802d085a012402e80dc81ab0a9c0aa80d481d719ac0bb40a5827a005c0c08b39085a00cc11a810300c6050411d818d048205642a2877120f605b42cc80a50202005c0c084b3022611b40758176814b005c0c080351e8e02940bb424180d2008a11dc09b0282005c0c08b39020613d408081770cd612cc089846d1d723adc1da88a322f6056211ac079095a05fa111c223030108ce21684a31f2108c66c88ebf1b1d07ee17081fa8067076c019422f895603fa019c4ad006603fa114d1491b8100ce25680330301088e75f80fa806712dc256803283d301e40f4422180f23522019c135027a00cc11084a5085a05642a28fe703f307e4451422188da07da019c07b095a00ca10bc4a91a1d08462548d86840f12a46de4033806607de2598112806712b409a846d08a601bc07e813d00f205fc0fb80fb09163afc45188af034645c42ff81771d3a03d4252842d0cd600cc82691c7020215fc2c5817d01a644c48cc92c7075d07e6826817683ef05dc236813d00f205fc252842d007a07dc0be804903f20404943818c83ef04f407a846d094a00b42168145234207dc8989199104622bc82681a322e217fc2c590ed04fe252418b86ac83ef1294451843f0b7603d40a2913123323a2c0fb841f1f161d1c3548f3683ef05b40a291990cd6129448588a31d6e10fc21e81010b76138c9328577031a43443b090a304d211843428ef903ee1e4a0fdc90b03f50816364800e83f30d642a88269011e04cc48b9121109a00547f040d5882609c406a81f8840309c40c641ff84ba3f4a0fdc7670d8219fa03fc07f1b2507e616b82db05324b1a0f9c5c704ce3f4a019c66b0b8a00cc13381bd072e3dd20f8c02b005234120f5c557000206020f4c07b1a7d0126133804880eb197c03a4199866a066202fc57d00bd07962e985b883b712b400b404980ca01220ccc3c90331075698f8176839709b40c641c9883e06fc94a41c1894e065a0dfc80316a620120ddcdbd2632377a0d7cdbd1b5e010c0d6c4a31f79000e0c98003031906a613281a883570a141468d6c835306f474c419d80f636120cdcbb1175a1fa45d940018002072a078c00101e1062e000818a8327000418f418f80023832049c001012506360008d9a8313000465441878002373a0c1c001195906060008dcc82ff00046a3417d800234b20bbc0011ae905b60008dd082c7000473641598002371a0a9c0011ce504f60008dc88277000472e41378002396209ac0011a2104b60008e5e824f00047054125800238e208ec0011cdd046e0008e68823300047174113800236e2086c0011ce104060008d5e81ff00046d540fd8002362207dc0011b9503d60008cae81df000467940ed8af23bf460b40e58b8a12940728ebe81d301ec6c840e59156244c940927a8177129405d40e18c4e018206fc55102d63e84000808f022a046c0998355237a366a06cc00102560514696808f02d63e8448b40d3800204ac0a28fb11a59033e0678d78800f107c00340d18b9201da052c66b0149033e3d18d80819305ac7ea40c59d82410a05ac2691d79028633f92490885021e194832c810b3a7476083cb04a501f60798f9680ef)) (q (ReplayFast.packedGroup 6 0x4b040fa80a30bba17c41b48054804b050c19380b0802b1dc4134821901ba242c00a80c480433b748038557065603fc034803305d6015c0068edd004203ec09e8157005a11e40bb8fd911463f9c21e813509c63fda010ce0116a6004c010400d9dba011c0bb800d01f6015c09e8157200e03fc7ec88a3004a13e40e88134804b015c023900701fe10b42ab832b0066063401282730ec21dac0b6841f0d1e2efc1698fdf03ad00960ab804702ee19bc02b813d0a8a018c8b788e100b203fc01284e309da3fdc09a402580c6055c02381770cde015c09e8545110622cc00680fb22de238402c80ff0212044c13980f505d6155c843856f0b3204ac0c9816d0206026c8718025083e076416940598aae309c7f281931e79011e0bb8057027a1514031815703d6060433280471082244c0e0882d00f603f4006802f083e03ec357828d043206340a1803d0d1201b2023c00d01f6055c0c086af009e259a017c15701f606043578057027a00cc0b687a30ece011c0c0876700ae04f42cc81570f461abc33281eb0a8a018c42081fb1242234435086230fe100360ab802f001a013e1468176801b060403d80fd046e055c33281eb00ae04f42a2855700c64a340c68771009a00340b6879b1efe25a4921404d8d620b6420f816c805f3b7411b8aea800705f40018176801b00349018013883e3cda006c7470066018c034891911023b2c20f81bf12cd000e0e38057027a15140ab803300c601a4146866f037a000c0c68143005e003412e825f04ce013c07e8181082602b4191816d0f46004c00c8919123a21b444088f104b625ac4ba804d06aa4af40ae8f6d1409004e35b80911f6e03ea006c66f051a31f40068012809f0bb40de81570cde0a3402b813d0a8a00cc031825d04be099c07e81810826476c05680f10ec21e341aa816d04b61e8c2cc887110e63aec47888410ad23d1402689790e260662009c143002500be001818d028606f40ab866f051a015c09e80330aae018c034848d03d60cac6138135005e00f4027805904aa3a64437815d1016120c04580af231a3b2c3e38275064627bc3d1816c80b30bb401e802f037a19bc146803300c6097412f805901fa02bc209880b01e221bc906404f8aae0cac01e8c27026a00bc0f5848d000606340a181bd00ae04f40ab8033009e15842b3807d04ba097c07e841307ee02b407d8323044e05b43d186b70032246448d891d10ba0f1440e88c303a602a4052806080fb309c09a802f037a19bc146806904aa21bc42f81cd1d960fdc11380fa809f00f40a18033009e016609e825d04be03f420983f7015a03ec191816d0f461adc538404f828606f4009c0691d32057476584130369000e0de81570cde071c02b813d0aae018c1ba804f075a21bc43a883910be08cc07f8c27026a064c01782f3039a004c0f5822701f601641f184e30005004e179802f02ae0eb44388ebb10de20e40e3804f037a015c09e854500d2035c0b2800d002605b474c80bd02ba01f476541739f66212c414814c82bf1514251842d0cca057a0b7c5c524f5057e81a81de82af00cc0c3414d807a01b20a3c4a323450486944816c81c7032c0bb4057886e006e255801b085a00cc0c380e30302199402b854b038220fc08581210aae05dc136818d08263c7409a809309da00c4047817b0471015e09084ab01c6060401981870036155c0be9085096205e409a81130086015c07d846d1fce22ac451892110e622bc0d191710bfe14442ca81770f4200cc0c3828d24023de408086b1046e05b493282c920ea488c3d883bc81c712ac0348ecb0956006c0198187028e05f484281350962044c021805701f6128c21681950afa018c2368fe71156228c4538873104622bc8b891e3020205dc146866f037a0eb4036888304b6038c2a4816e828f0484255801b028e05dc2a5810b0066061c251842d0aae018c146866f0472231409a887502064ad40c6818b02bd051e23684b1022504862558edc80df0d5412e8256803f00cc15a40078cca0a9c037802d094610b40318dbf1d7e11e42e288ab11464a5c489883304ba49ec7c0854b0ee237146958d990286001a00dc4ab045e01a4765801b003e040425881130066061c02580e181f611cc05fcfd702ed012e01c84870095007e25881130066061c00d802b263203ec05f8179210a12c400f8135094e155c0c681930ee209bc17980e11222224c1ce839f06aa0fb409481b7011603cc40640e1831a121c0c386650cea4a4c343816d0b761d1c16487a70cb63d247da40bf8962044c0198187003610bc33284a700c605f42a5884110e618440bb401b8066061c05f818101f6121c2f0844d0036115c08084b10226415c09a8557024205e48c58129031a064c1aa82f31dba3edc12e80e10d1a21c43b082fe824310bc01e806902fa3b2c075c4570202415c09a83f7031a039e1eb8176817f06042588113087222c4436807b01fa03ac073817d087222c4423855708263c7409a8093011e3ecc0b98029087222c441b80bf18d6138c7f2810081d712c403d80fd003e044c21c807b01fa22c443680e7831a05dc1d69007020103861398101075a05da029c05300d903560198db508ce12242408db11b523f5c6b840cb851a032c088404d8a8a4672012c0352336013401240d39e0a14dc2b940b98d623dfa042c6650d5e) (ReplayFast.packedGroup 6 0x17c0b64009801200540c080691d9605dc0018159193203fc019818704e63ff40b682e301f61adc21b8047022600f4258800302b200cc0c381770cde0a34034813d00463dfc09a892301b220b406f806d02fa05740604015801200540208f4d1bc9010600a80410956377a020c015006637ac0018dd700f636442548dc118da36cc08488b9105a22dc49080791a9e01046f6841f00b243b40ae816b036a051469a4059806637ac1468d7c8083180c35b910d1af900560208015000607ba020c003056200546d680331bb21194139804100af00cc0018dd900ae376c2548dbb087222e4416807921da35240ae84cd0956107c0e48539036d015e23c80330006376435b8057090236ec0238d7680af1f2401980031bb212ac15687a31ba5011e301846b076100560198015056a09cc7fe8033002a01a466784a91afe370c66591cb1b4a09cc1588db5005a10b401e80630d221a4c7f8877f025612ac6f08efd00f2354401181451a360dc469b90e7011e0d644248e9b101622cc1239171165616145994015802a011c7a681dc808f0054020c0411d3d0056019801500f635b41d08273095212ac6b986031b021adc30f80cf03da318c89d8690802b0ac4255801500f6006e6c68d85042211e40168439019a22c46ca88a52032147c7f5401589560a34337803d05620a9c13981c31ffa0054301843908e6257c45c80790d6e20b43488de31aa6334c8768ff102d6051469c401580663ff40f684a9007a081c6e291cb0f461adc5c686a5124601e441686931a8a01b47f7815d02d647d46954009801212ac76c40098202358c0c8803d006635a47a684cd095235942338d5d12c222e4416800921da0a346aa4009800635840ae816b1a42051484985350361001e33286af0129000e019807900de000c6a8801b1bc1000e00a805900f201bc044805700fe3afc45188af0006001c8a48046800f005402b807900de01fc02c80891f9200240019149000d02266a6801b1bb9021e04e816e80ff350c00d8dae80df016400a84a700ae00cc00180630a8a01bc6da8db122f245246d4406f8a8a016400a84a7006610b40378de701323afa037c42d0a8a01e402c803d00120054253800300c619940e08833110220b445189191d7e3534037802f00da37a40ae816b099a107c0da8d3308ce0504918406f80b2005421684a700c61514332883311463afc1468d7a801301bc02c801500ae067425380090066416c2a282b5085a018c332807b1106229c118401580ae00246d98003001208a42518009006637ac00180791a9e006c7a68ddf1bca151404440098066002400a905b001201be00d81e8802b0054004800300f60844021807f00de043c6c2406f9aae06b4037407f80f6002400182110a8a00541588d851ada128c005806e80fb196c27b820f027208f2037cf4d1b1d00ee03f8d50802b0ad4004c003002a00cc02b8db5085a128c01e802d00b2379c23c80791aa212ac6f084a90a8a370c01d85bb028e22ac45188a9115a218c41188af1d76208422c845b1afe01bc13991010ec2002403e856d0ad22d5409584e309da18b468d8ab9020640a203ec5990b0e37bc036827f252900262a2820d1d3a208c031824b049e09340368009100e05742c38d3701161434091406f9afe11e4016803d085a018c6b4822700c203cc0de8389100e074c18480ab256a346a01dc6911afe0974139803b1ad101667a6800280ab01e46a84015800612ac00a40479a8a10e46a640158006011c7a6810f0952377400a8daf1b7a09cc01681090d2222c42dd88a5028d011e03c803d00aa011c337828d0006018c02c806d104e20b4459823300de10e408789d680df043c6d4405980aa011c001815d02d601646a28d2b021e13347ca8da908ce343c7ec83de80b305ac0ae80470cde0a34001805700b23d34266846700de36c43018439019a22dc6db8921083e1a9c0db87a10a72200a037c54509463f6400588a31a663f9c7ca8d1680b3011c02b815d0cde0a3403181671a860c542518fd908da08cc4518fe7087e21d468185bb01361a44037812880af043c00140558952000a023c0031e9a043c2548d7b1ae200f46b9802d021206b44588d55114a09cc7e88146802b06bc6b140038aae055c02b813d0006042c00a8113008e04d4049808f009e3a6a023c055086e3b7400a81130086000c0858057027a055c0198557008e04ac0c5841304ea02b4191816d0b32013c0f34047886e0054089804300ae04f4001816b0a8a055c2ab8047027a05ac08a8117011605dc0658359065602340c64021905a008202ac0150226015c09e800302d615140ab81eb01c5011e42588290043013c036401582ee015c09e800302d6055c031828d0cde005409a903101fe08cc416814c802b055c1468057027a000c0b581728007000c21b400d803205da001c17d00ae04f40ab803300060404006827f004206040f5801501f6011c07f82c509c63b74012816d057e0d5c017404782ae199413f8057027a15140198063085a2104490802f02da009476e402f8cca02e2012c747083e06fa00ac1570042060433281eb00ae04f4031861f005e1f24007801501fe10b48b788a30445005601c80210c3e00bc0ab81810d5e07ac006827f00ae04f42a280f505d600cc0348177257a021c00a818d028609c401282a5258e))) (q (q (ReplayFast.packedGroup 6 0x10c4208921009e1a92006c01f008e000c0ac801b004205148b980ff000a08b40188019031a00ec76e8033030e15f40298761010e03ec028816d1dfa296c02b927712162304006405787220e545f98ef91759014e002800302b245cc11680ff028a00cc0c3866500a6107c16480fb1f12021c1cc83931449014e0018159000a00cc0b6876918aa3f7c1f591f48087000c0ac8021028a45cc07f8005045a00c400c818d007600f401981870b06014a01dcedd085a001401981870cca19d43d087a302da107c00980fb04463e2404388a307320e4c1068581144900660348ecb0006056401e917301fe05dc00c80050066061c146800302b216ec2e685c5020203ec11b8043254605b40ae86b1007500660028033030e000c0ac8177051a45cc11680ff028a199402b80fb00b605b43588f7f003224644558f190141015e001815922e603fc0028033030e1abc75f88ab003300cc0c3892102ee0064021816c8043000c0ac802101fe13fc02b815b0319015e01080ff02fa000c0ac80050066061c2be8133016e439c07d884d1092218c4598439022640cc04080390b760404179826f1f3d00860be803d0aa205ac0028033030e10b42528021032d014e0278052808f007c21b4043800605640a5915a80771e8c029401f895200ec00f81ab00f600146c38f4d1b1e0106239894e807700140198003007637648a48dbb1e9a37547e4810f1b5900ee00d803b0952010c7a68041083e133408782c1000a199406a842d094a011c0b591c71faa228c0998ebf1b41011e00284a5085a199402b8d33008e49448494057800a03947e4806a808300ec7a6801b008612a4266848500f20102021c03300863d346f34043800a00cc2548dc308e601e46a884cd021e36d475f8043114622b46b488231d3a208402f907b025605148738d368077006c0028033007637bc0148f4d1bce1b040878db508f23afc03c88ab114622b46a8891310463a7445788210952370c22c90d5008635a402b805f1e62369405a8d7e80bf00cc01480791aa200f4079853500c2424c10e8d3702d6439c876813304fe4a346d240578bfe144401e857d000a00cc33a806900ae03cc08380d300c214ec10e86310c4a304c76885850de61efc61740578a7a150428082090e9e06e426781b68087001475f88ad104211e4014803d0066089c05d806124ea369201dc01b00f23d3401d87a3000a1ac4332857d006600f4014810f00be119c2408041008636c46df842d094a01bc2718057014d01be0028665008e15d202bc005094a10b4031805680bf00ec08784a9005200f43d180050cca15f401980630082010c6d88dbf085a129423680470aea03b427180579f9640ec2bf914a808f04ac0a280c91a65010e00280851b52129404380e50ed205446cc4041800a350c6a68fc91a8900ee0148f4d095200ec0878db6807700142528dc51bd2010c8d385c508d6414a00dc01b0076343200dc1350036000c689401b98da006c682403b800a00cc68d81351e9a12a468b8fc91a1d006e0028033026a346c7a68d1709524c6468740098f1613340979018800b01047a6801b01d2006c02082290036379401980410012001403c825d1a9e00ec6f58439116e204423982270c06071c44a81610c9a1adc39b84ab039237b2002c01b1bca01040018dd7006637ac00481c7087231ac1138079116203cc6a7885d1e6220bc6d18d1905e6001448a803b821e36ca00dc0410012000c00d8033007637647a6810f095237546bb8dad1b7610e42e4828d1162015c42e81fe807700cc02080090076011c02a802b24be071c2668f4d22e6424c2338de71b6a138c11385c9088222ac6bf830910c60e22023c03b0082497c0a484a9007a00cc00481c7008e13347a684ab2342424c0a2878b1dfa4c4429a85330362057402f806f1b42369c6b780cd1b3d01be0d48d0705e63604067819a80bf01040048dbd1b3236fc10b8dc50d6e0bcc3d18bb0808f01047a68041021e00ec92f81490012047c03c8d431a82340c0688d3c8077010400d84a9001201a40878f4d0956472c01d804700464b6403c8d451a8635346a986b702c1011e004801b008212a4255810f1e9a472c01d84cd08ce00f40238dbf1b3236a410b80d11ae5011e02f80471a02349c6998d2901a2348a023c42f008e365c6d08d0b0212023c45883c51add017e21781c701b5011e0e3816b0352341c0b5842f011e04cc7a08849116645040c2403b807a00cc6e18d371b4a01e42178d511e72346c1eb8d7e803701ec0208f4d008e010401d80331b26000c6c58d8f00be009c00d8d6c80bf363c020803b0012071c11f81e1008e36340018d8b0066364c79c8d831a120bcc02f8d2523421e2c77e93111b2a1e8c567405f8066364c2a8808f026605ac08a84a91092361c4598438808f12ac020403b8076010403c8d3f021e350c02386bb264d011e02080091e9a12a46a68d4508d60aa201dc0330075010600481811dba01040b6804700b3017c09e4047808e0574020800302b201e40bf803300b205148d0909302e240e489c85950a5606ca02cc04702ba000c0ac84b1022610bc03c817f038e3b4c09a91af031a00f4073817c808f000c0ac807902fe00cc0c391af031a00f40d48176808301e40bf8033030e000c0ac878b1fd6472c0bb927d0b76063403b8134802b) (ReplayFast.packedGroup 6 0x40401980fb1fc631ac21c874b01e622c40db886d1e4605a41498411031900be00f8058804b011c089803f085e004c0be8019003e472c0bb818d004a05b47fe885904e6053c08083d70269009609e8017030e0334048917501f5006600b89a8802b0564000917a8027000c00a80130062007c25a813d02da03ec08984bb02ee03340c34015800600c401e801501ea01d200ac003003200bc0188193031a009425d801f002605640b68187020204f43b5801503d606048c986b10cca09bc4744015803e00c409e8013002900be00188fb00790096001803d11f608dc01e926500060064018818d05c612ec00f804b02ee019c0ac8187030204d409e815f01fd0066001803d003208dc9328fac8033000c012803d060e09fc91b808b11f600c425d84b5003e004c00c842f007e05b40c3818102ee04d4080813d005e0f1448c4025800602cc01e4019823a043408d812502c60464017913d2401004e0018013007a05d40a289368027000c25d8003003200ec001801f02ea004c25d80251fbe03e200cc0030062010400c8181002e1c7a020c00300320a9c018815502ea107c026905524e206dc845829705ae09cc0c04019800601043e480310cea007c02d81770032056202dc031043e0cac216867502b204f4111854503f1013600182a702aa05d420f9055006649c488a403d808600f2023c4b5000501060018041097600f2021c4bb0005010600182a702aa05d420f905524e206dc845829700660b5c16c803903c6114429a844c807b000c01dc0310e3d00ce0018297081a256a018c4af0005008e3a38f371fc6069484c81b680430ea4148401f8972000a003c1870226060400380fa80371d9c06e4019827a151403384bb096a129c335801902da044c0c380ff22f6002c039846d114603ec20f80251d6e0b6411b8100803312d4089866b094e151403384bb22f6061c253866b00ce10bc4208873007e002c0b682eb01ea03ec2439057026a006420b8f290efa3eac01c810107a241ac07e807502f90066470890b0cd6129c2ab818d03261dc4134856f059a1a1a004c747090e0f8c2f0807d0cc5000e02d805d0086018c020800300420064242848900463f2401e40038006018c02040038032018400c80030952010a001c01900060ac4011802d0012011c21c88b1114a051c2dd8e9f003600ca004c01f00060064031804118da008c004803d004201747e48042803f00640318041001200f4001803109560e84139801f095200ec0f6869100860c848b240318066018c0208009007a0064254804300370aec01840099e9a0062001c0190006043c01140038032000c25680408007006402e80430036000c02384a304260182001c00300d20082001c0191e9a0024026805d0086006c01e816118d61adc07b803b25b2000a004c05f00ba010c00d801900c6010403580211e9a00f401f8161035a1adc023803b083e0022035c063008201a602e8043003600647a693190079018e256801880bf017c0ed8019003600cc21a80211e9a00f411f842b034d017e02e8043008200cc00d801900be01867a6803c80bf1aec0b0405d8952006202dc4cd0031015e2a2821b02ed014e07e826102ed0116029804500ab12d40894053830e12ec00c4051822612d400c404f8d921afc02e812c8007000c670404d80063392023c00319e9010e0018cf08083000c67e403d800633e201dc00319fd00ce0018cea8063000c6744023800633ba010c00319f5007e0018cf68037000c6734019800603ba008c6bf0415003636280c6800b0a0c337826100ce04449418c7d107e21d400880c3070642ba001c07b000603f400684ab1b19000e00f8437003e0084089842f0036000c002801901fe038479d8151031a45cc0be8ed5026a00f426b80e70201006600f80210226003409e8005003619940198069004600b42368177051a418c08082370062063413480190d6205b41ec82c90ec248ac2dd922324c2013200cc005003e05dc018818d04d2006c0108023022611b41469063020208dc01684a5000619944aa8f750bfe16ec911816d0ed24a4c00c890b09c63b04849825706b205f2018c01b003e05dc14680210226000c01e815108261a24236802d000a1294001806d104a229421e84e30ae9008e002811301f6479405f4021801a007c258813c803f003425582070956006c001800d000a19d42298f4d1bba3f240dd8daf18da358a00dc033001a37842558186800700cc0018dd9000600146bb828d0036375400f80411b75007e001914902b1006e001801e801b01ec0068003003600840ac80ff1daa10da010c00d003615f4001806910d636b401186ee803700342be8033000601a400d8dd90046015200dc005094a10b40348665003600848e388a30cc201e475f93268043006c0018221001a05241c3401b801a15f400180690036008c0ac401b804200340818005094a006c2be800300d2008c7a6887d1a5e37546ce8141010e41ec3b48dda8043001433284a5085a00342be800300d2471c4518ebf0046375400fcf4d02b1006e006857d000601a46c5802303d100661878ec92075003600d857d000a00cc001801f030e056402380211dba003435886af02da014407d400d803e011c0018159003600840a2917301fe00141168031003206342168033030e1994031803b001a)) (q (ReplayFast.packedGroup 5 0x6c001801f0086002c3e4813d030e004407f87a30072012c81980068017005400d810f0015005600d80148027004c0bb401b8062006400d819e802300640b6813d030e05dc0088100803700940b6801f0036009c048402580360b04011401b801a006c018802a803700c400d8019002e06340c3800102fe46840be809f02ed006e018878b003200bc082401580620052002c13f00090036041800c80270aec0064001800204d2006c0310031002e00f800e800301440118001001a002c04b80fe8017007c0078177030200dc0ac8767094e002c00982630035002e00f842f094e1d9c009801b026e013c2a2800a802700dc00f842f184e00640098025053d000621a80030066040c01b843500060cac00b800d006a0e140c6802d1e8e00040ac817d030e0cbc0bb402d800600dc21a832b003e005c236802d09c610f4451813d02b2061c7ec8176806f053c76a80ff000600dc28181ce806f10d40018033803e02440b6402b803e04f2006c82f0032003400f842f005600cc00b8187065604f4080805702b100ce001813a8057003433a8015800603fa006d0570202056407d802b003200dc2838015030e005c0f58181001a05da00ac47300321aec227801480030004029400980020022012c0010409003e000800e804700048f4400380060004039401b8002361200cc00101f90056115909d0871004e0c781530aa2049a000c003095e0002005c4a7003500060238113007e10bc0058181002605f400f813d0aa2006400a8135000203fc116846d02ee012482681011146088c11b926507f20632000c003002605f4023801f027a006400a8135011e00a40898551007e10bc032800b030205dc335802302b20004136906b07aa126c462818d02022464425881324ca3a3425d823704a2061c35180fa8047000c0238113003e04f400c801502ee04d4009817d0aa2002c0c080230976061a011c4ff0aea13fc335803f085e04ac0a8818d04d20f5c038810111720b1421c80fa802b05dc089801302fa15440118065001606043358025020220bc0ac80150006002c0c082671216216c0f980fb026212ec0908186804b3b5425f81cb02b1008e217800b030203fc116802d08da05dc82682f5000603fc236802d00160604116803f085e004c0be8049209a21dc080890b114622c41118f9d034608dc25d84e30bfe07f40c39223031a4c540b64019808a000a005c00300aa005c0128019005e05b420f818702ee19bc0ac801302fa007c09e8551006603fc195846d0472002c09a80fb0206008a019c003007e10bc00b8019054e00bc0b6841f02ee007c009817d01ea061c0aa900701d6) (q (ReplayFast.packedGroup 2 0x79400440018006002c0078011002e05b4011834f031a000400380ff09da10b409e85450052061c195861f0032011c089800503a9004600780fb002e061c02380130225003e005800e8013115c004400b806200bc001815903021d9c00c86c903d600ac0bb80670cd64884485917b00a1001e0ac80038062) (ReplayFast.packedGroup 1 0x31003e0034005800f0022000424385e1089a00741f184f705d603d40b6817f0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30998 : (runProg 6 (evenMask 217) (s30998,get4 s30998 0) p30998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h103 h108 h112 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3314 u112 112) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z5113,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1631,Z5755,Z1631,Z1631⟩,⟨Z2597,Z7302,Z2597,Z2597⟩⟩,⟨⟨(R u8 Z362 8),Z3574,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1151,Z5214,Z1151,Z1151⟩,⟨(R u108 Z1849 108),(R (R Z6043 u6 6) u70 70),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2775,Z7839,Z2775,Z2775⟩⟩,⟨⟨Z603,Z3786,Z603,Z603⟩,⟨Z1350,Z5395,Z1350,Z1350⟩,⟨(R u108 Z2155 108),(R (R Z6901 u6 6) u70 70),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2946⟩,⟨⟨Z759,(R (R Z4659 u112 112) u120 120),Z759,Z759⟩,⟨Z1506,(R (R Z5568 u112 112) u120 120),Z1506,Z1506⟩,⟨Z2385,(R (R (R Z6970 u6 6) u70 70) u85 85),Z2385,Z2385⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z1001 4),Z5136,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1653,(R Z5779 u120 120),Z1653,Z1653⟩,⟨Z2648,Z7474,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1198 u85 85),(R Z5299 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1908 37),(R (R Z6065 u6 6) u70 70),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R Z2827 u39 39)⟩,⟨⟨(R Z665 u69 69),Z3824,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),Z5432,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),(R (R Z6918 u6 6) u70 70),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u8 Z791 8),Z5057,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1527,(R Z5610 u112 112),Z1527,Z1527⟩,⟨Z2445,(R (R Z6988 u6 6) u70 70),Z2445,Z2445⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3430,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u68 68),Z5162,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1736,(R Z5838 u112 112),Z1736,Z1736⟩,⟨Z2664,Z7661,Z2664,Z2664⟩⟩,⟨⟨Z482,Z3666,Z482,Z482⟩,⟨(R u8 Z1217 8),Z5324,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2026 8),(R (R Z6087 u6 6) u70 70),(R u8 Z2026 8),(R u8 Z2026 8)⟩,Z2870⟩,⟨⟨Z698,Z3862,Z698,Z698⟩,⟨(R u27 Z1403 27),Z5467,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6935 u6 6) u70 70),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u65 Z859 65),Z5078,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,(R Z5668 u120 120),Z1551,Z1551⟩,⟨Z2551,(R (R Z7006 u6 6) u70 70),Z2551,Z2551⟩,Z3259⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3493,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1097,Z5180,Z1097,Z1097⟩,⟨(R u103 Z1808 103),(R Z5863 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2698 u120 120),Z7747,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3742,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5369 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6884 u6 6) u70 70),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u57 Z2924 57)⟩,⟨⟨Z727,Z3891,Z727,Z727⟩,⟨Z1468,(R Z5499 u120 120),Z1468,Z1468⟩,⟨Z2344,(R (R Z6953 u6 6) u70 70),Z2344,Z2344⟩,Z3158⟩,⟨⟨Z920,Z5094,Z920,Z920⟩,⟨(R u91 Z1590 91),Z5705,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2579,(R (R Z7029 u6 6) u70 70),Z2579,Z2579⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),Z5117,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1636,Z5759,Z1636,Z1636⟩,⟨Z2613,Z7365,Z2613,Z2613⟩⟩,⟨⟨(R u8 Z373 8),Z3591,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1162,Z5221,Z1162,Z1162⟩,⟨(R u108 Z1861 108),(R (R (R Z6050 u6 6) u70 70) u85 85),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2779⟩,⟨⟨(R Z612 u68 68),Z3799,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1356,(R Z5402 u112 112),Z1356,Z1356⟩,⟨(R u108 Z2159 108),(R (R Z6905 u6 6) u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z765,(R Z4719 u120 120),Z765,Z765⟩,⟨Z1510,Z5580,Z1510,Z1510⟩,⟨Z2392,(R (R Z6974 u6 6) u70 70),Z2392,Z2392⟩,Z3197⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3386,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z1006 4),(R Z5150 u112 112),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1657,(R Z5784 u120 120),Z1657,Z1657⟩,⟨Z2652,(R Z7493 u85 85),Z2652,Z2652⟩⟩,⟨⟨Z460,Z3637,Z460,Z460⟩,⟨Z1202,Z5310,Z1202,Z1202⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z6069 u6 6) u70 70),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,Z2850⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3829,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),Z5444,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2252 108),(R (R Z6922 u6 6) u70 70),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z806,Z5063,Z806,Z806⟩,⟨Z1537,(R (R Z5634 u112 112) u120 120),Z1537,Z1537⟩,⟨Z2455,(R (R Z6992 u6 6) u70 70),Z2455,Z2455⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3445,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1044,(R Z5168 u120 120),Z1044,Z1044⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z5843 u112 112) u120 120),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2668,Z7674,Z2668,Z2668⟩⟩,⟨⟨Z497,Z3690,Z497,Z497⟩,⟨Z1228,(R Z5336 u120 120),Z1228,Z1228⟩,⟨(R u8 Z2031 8),(R (R Z6093 u6 6) u70 70),(R u8 Z2031 8),(R u8 Z2031 8)⟩,Z2874⟩,⟨⟨Z704,Z3868,Z704,Z704⟩,⟨(R u91 Z1424 91),(R Z5474 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2284 37),(R (R Z6940 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3096⟩,⟨⟨Z896,Z5082,Z896,Z896⟩,⟨(R u27 Z1559 27),Z5685,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2557,(R (R Z7011 u6 6) u70 70),Z2557,Z2557⟩,Z3264⟩⟩,⟨⟨⟨Z300,Z3512,Z300,Z300⟩,⟨Z1104,Z5184,Z1104,Z1104⟩,⟨Z1819,(R Z5871 u120 120),Z1819,Z1819⟩,⟨(R u37 Z2708 37),Z7771,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3747,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5375 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2126,(R (R (R Z6888 u6 6) u70 70) u85 85),Z2126,Z2126⟩,(R u121 Z2932 121)⟩,⟨⟨Z734,Z4415,Z734,Z734⟩,⟨Z1483,Z5507,Z1483,Z1483⟩,⟨Z2350,(R (R Z6957 u6 6) u70 70),Z2350,Z2350⟩,Z3173⟩,⟨⟨Z925,(R Z5098 u120 120),Z925,Z925⟩,⟨(R u91 Z1597 91),Z5712,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2583,(R (R Z7033 u6 6) u70 70),Z2583,Z2583⟩,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z5124,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,(R (R Z5770 u112 112) u120 120),Z1643,Z1643⟩,⟨Z2623,Z7384,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z415 1),Z3601,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1173,(R Z5273 u120 120),Z1173,Z1173⟩,⟨(R u37 Z1876 37),(R (R Z6055 u6 6) u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨⟨Z637,Z3814,Z637,Z637⟩,⟨(R u27 Z1365 27),(R Z5408 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,(R (R Z6909 u6 6) u70 70),Z2170,Z2170⟩,(R u57 Z2954 57)⟩,⟨⟨Z775,(R Z4987 u120 120),Z775,Z775⟩,⟨Z1514,Z5588,Z1514,Z1514⟩,⟨(R Z2406 u39 39),(R (R Z6979 u6 6) u70 70),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3405,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z5154,Z1019,Z1019⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5796 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2656,Z7540,Z2656,Z2656⟩⟩,⟨⟨Z466,Z3644,Z466,Z466⟩,⟨(R u8 Z1207 8),Z5316,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z6078 u6 6) u70 70),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z2861⟩,⟨⟨Z675,Z3839,Z675,Z675⟩,⟨(R u91 Z1393 91),Z5452,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),(R (R Z6927 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z5067,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1542,(R Z5649 u120 120),Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R (R Z6997 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3240⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3460,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1053,(R Z5172 u112 112),Z1053,Z1053⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5850 u112 112),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2673,Z7696,Z2673,Z2673⟩⟩,⟨⟨Z507,Z3706,Z507,Z507⟩,⟨(R Z1248 u72 72),Z5353,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2067 57),(R (R Z6098 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2878⟩,⟨⟨Z713,Z3878,Z713,Z713⟩,⟨(R u91 Z1428 91),Z5486,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),(R (R Z6944 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3105⟩,⟨⟨Z906,Z5086,Z906,Z906⟩,⟨(R u27 Z1566 27),(R Z5694 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2563,(R (R Z7015 u6 6) u70 70),Z2563,Z2563⟩,Z3268⟩⟩,⟨⟨⟨(R u103 Z344 103),Z3522,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1132,(R Z5189 u120 120),Z1132,Z1132⟩,⟨(R u4 Z1825 4),(R (R Z6030 u6 6) u70 70),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u37 Z2719 37),Z7775,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z560,Z3754,Z560,Z560⟩,⟨Z1319,Z5379,Z1319,Z1319⟩,⟨Z2137,(R (R Z6892 u6 6) u70 70),Z2137,Z2137⟩,(R u121 Z2937 121)⟩,⟨⟨Z749,(R Z4443 u112 112),Z749,Z749⟩,⟨(R Z1498 u85 85),(R Z5544 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2355,(R (R (R Z6961 u6 6) u70 70) u85 85),Z2355,Z2355⟩,Z3178⟩,⟨⟨Z930,Z5103,Z930,Z930⟩,⟨Z1618,(R Z5736 u112 112),Z1618,Z1618⟩,⟨Z2587,Z7110,Z2587,Z2587⟩,Z3285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),(R Z5131 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,Z5774,Z1649,Z1649⟩,⟨Z2644,Z7440,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z434 65),Z3614,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,(R Z5292 u112 112),Z1183,Z1183⟩,⟨(R u37 Z1885 37),(R (R Z6059 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2808⟩,⟨⟨Z643,Z3820,Z643,Z643⟩,⟨(R u91 Z1379 91),(R Z5414 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),(R (R Z6914 u6 6) u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z780,(R (R Z5038 u112 112) u120 120),Z780,Z780⟩,⟨Z1520,(R Z5601 u112 112),Z1520,Z1520⟩,⟨Z2438,(R (R Z6983 u6 6) u70 70),Z2438,Z2438⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R Z5158 u112 112),Z1030,Z1030⟩,⟨Z1729,Z5826,Z1729,Z1729⟩,⟨Z2660,(R Z7597 u85 85),Z2660,Z2660⟩⟩,⟨⟨Z477,Z3651,Z477,Z477⟩,⟨Z1212,(R Z5320 u112 112),Z1212,Z1212⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z6083 u6 6) u70 70),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z2865⟩,⟨⟨Z683,Z3858,Z683,Z683⟩,⟨(R u27 Z1397 27),Z5462,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),(R (R Z6931 u6 6) u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3063⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z5072,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1547,(R Z5659 u120 120),Z1547,Z1547⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7001 u6 6) u70 70),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3247⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3472,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1067,(R Z5176 u112 112),Z1067,Z1067⟩,⟨(R Z1787 u39 39),Z5854,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2689,Z7743,Z2689,Z2689⟩⟩,⟨⟨Z511,Z3716,Z511,Z511⟩,⟨(R (R Z1252 u72 72) u120 120),Z5360,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2086,Z6540,Z2086,Z2086⟩,Z2884⟩,⟨⟨(R Z722 u70 70),Z3883,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1455,(R Z5492 u112 112),Z1455,Z1455⟩,⟨Z2332,(R (R Z6948 u6 6) u70 70),Z2332,Z2332⟩,(R u121 Z3132 121)⟩,⟨⟨Z911,Z5090,Z911,Z911⟩,⟨(R u91 Z1580 91),Z5699,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,(R (R Z7025 u6 6) u70 70),Z2573,Z2573⟩,Z3272⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3538,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z5201 u112 112),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u4 Z1834 4),(R (R Z6038 u6 6) u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2764,Z7810,Z2764,Z2764⟩⟩,⟨⟨(R u4 Z579 4),Z3762,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1329,Z5388,Z1329,Z1329⟩,⟨(R u108 Z2147 108),(R (R Z6897 u6 6) u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z754,Z4551,Z754,Z754⟩,⟨Z1502,Z5557,Z1502,Z1502⟩,⟨(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R (R Z6966 u6 6) u70 70) u85 85),(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R (R Z2379 u102 102) u109 109) u112 112)⟩,Z3186⟩,⟨⟨Z934,(R Z5108 u112 112),Z934,Z934⟩,⟨Z1627,Z5750,Z1627,Z1627⟩,⟨Z2591,Z7151,Z2591,Z2591⟩,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3315 u112 112) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z947 27),Z5114,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1632,Z5756,Z1632,Z1632⟩,⟨Z2600,Z7303,Z2600,Z2600⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3575,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1152,(R Z5215 u112 112),Z1152,Z1152⟩,⟨(R u108 Z1852 108),(R (R Z6044 u6 6) u70 70),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2776,Z7841,Z2776,Z2776⟩⟩,⟨⟨(R u108 Z604 108),Z3787,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1353,(R (R Z5399 u112 112) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2156 108),(R (R Z6902 u6 6) u70 70),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z760,(R Z4671 u112 112),Z760,Z760⟩,⟨Z1507,(R Z5570 u112 112),Z1507,Z1507⟩,⟨Z2386,(R (R Z6971 u6 6) u70 70),Z2386,Z2386⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z5137,Z1002,Z1002⟩,⟨Z1654,Z5780,Z1654,Z1654⟩,⟨Z2649,Z7475,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z450 65),Z3632,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1199,Z5301,Z1199,Z1199⟩,⟨(R u37 Z1910 37),(R (R Z6066 u6 6) u70 70),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R Z2829 u39 39)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3825,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),Z5437,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2200 108),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u8 Z792 8),Z5058,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1530,Z5612,Z1530,Z1530⟩,⟨Z2449,(R (R Z6989 u6 6) u70 70),Z2449,Z2449⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u68 68),Z5163,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1737,(R (R Z5839 u112 112) u120 120),Z1737,Z1737⟩,⟨Z2665,Z7663,Z2665,Z2665⟩⟩,⟨⟨Z484,Z3668,Z484,Z484⟩,⟨Z1219,Z5329,Z1219,Z1219⟩,⟨(R u8 Z2027 8),(R (R Z6088 u6 6) u70 70),(R u8 Z2027 8),(R u8 Z2027 8)⟩,Z2871⟩,⟨⟨Z700,Z3863,Z700,Z700⟩,⟨(R u91 Z1421 91),Z5468,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6936 u6 6) u70 70),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u65 Z866 65),Z5079,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,Z5669,Z1552,Z1552⟩,⟨Z2552,(R (R Z7007 u6 6) u70 70),Z2552,Z2552⟩,Z3260⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3495,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1099,Z5181,Z1099,Z1099⟩,⟨Z1811,(R Z5865 u120 120),Z1811,Z1811⟩,⟨(R Z2699 u120 120),Z7755,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3743,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5370,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,(R (R Z6885 u6 6) u70 70),Z2117,Z2117⟩,(R u57 Z2929 57)⟩,⟨⟨Z728,Z4149,Z728,Z728⟩,⟨Z1469,Z5500,Z1469,Z1469⟩,⟨Z2345,(R (R Z6954 u6 6) u70 70),Z2345,Z2345⟩,Z3168⟩,⟨⟨Z922,(R Z5095 u112 112),Z922,Z922⟩,⟨(R u91 Z1591 91),Z5707,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2580,(R (R Z7030 u6 6) u70 70),Z2580,Z2580⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R Z5120 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,Z5766,Z1640,Z1640⟩,⟨Z2616,Z7371,Z2616,Z2616⟩⟩,⟨⟨Z406,Z3593,Z406,Z406⟩,⟨Z1163,Z5233,Z1163,Z1163⟩,⟨(R Z1867 u68 68),(R (R (R Z6052 u6 6) u70 70) u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2797⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,⟨Z1357,Z5403,Z1357,Z1357⟩,⟨Z2161,(R (R Z6906 u6 6) u70 70),Z2161,Z2161⟩,(R u57 Z2951 57)⟩,⟨⟨Z766,Z4906,Z766,Z766⟩,⟨Z1511,(R Z5581 u120 120),Z1511,Z1511⟩,⟨Z2395,(R (R Z6976 u6 6) u70 70),Z2395,Z2395⟩,Z3198⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3388,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1008 4),Z5151,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1658,(R Z5785 u120 120),Z1658,Z1658⟩,⟨Z2653,Z7504,Z2653,Z2653⟩⟩,⟨⟨Z462,Z3639,Z462,Z462⟩,⟨Z1203,Z5312,Z1203,Z1203⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z6070 u6 6) u70 70),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u103 Z2852 103)⟩,⟨⟨Z671,Z3830,Z671,Z671⟩,⟨(R u91 Z1389 91),(R Z5447 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2253 108),(R (R Z6923 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z809,Z5064,Z809,Z809⟩,⟨Z1538,(R Z5636 u112 112),Z1538,Z1538⟩,⟨(R Z2458 u44 44),(R (R Z6993 u6 6) u70 70),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3446,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,Z5169,Z1046,Z1046⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z5847 u112 112) u120 120),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2670,Z7683,Z2670,Z2670⟩⟩,⟨⟨Z499,Z3691,Z499,Z499⟩,⟨Z1229,Z5340,Z1229,Z1229⟩,⟨(R Z2032 u39 39),(R (R Z6094 u6 6) u70 70),(R Z2032 u39 39),(R Z2032 u39 39)⟩,Z2875⟩,⟨⟨Z707,Z3873,Z707,Z707⟩,⟨(R u91 Z1425 91),Z5479,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2285 37),(R (R Z6941 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u108 Z3097 108)⟩,⟨⟨Z898,Z5083,Z898,Z898⟩,⟨(R u27 Z1560 27),(R Z5691 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,(R (R Z7012 u6 6) u70 70),Z2558,Z2558⟩,Z3265⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3517,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1108,Z5185,Z1108,Z1108⟩,⟨Z1821,Z5872,Z1821,Z1821⟩,⟨(R u37 Z2710 37),Z7772,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3749,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5376,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2134,(R (R Z6889 u6 6) u70 70),Z2134,Z2134⟩,(R u121 Z2933 121)⟩,⟨⟨Z739,Z4419,Z739,Z739⟩,⟨(R Z1494 u85 85),(R Z5517 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2351,(R (R Z6958 u6 6) u70 70),Z2351,Z2351⟩,Z3174⟩,⟨⟨Z926,Z5099,Z926,Z926⟩,⟨(R u91 Z1598 91),(R Z5713 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,(R (R Z7034 u6 6) u70 70),Z2584,Z2584⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),Z5127,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,(R Z5771 u112 112),Z1646,Z1646⟩,⟨Z2627,Z7394,Z2627,Z2627⟩⟩,⟨⟨(R u1 Z417 1),Z3602,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1180,Z5274,Z1180,Z1180⟩,⟨(R u37 Z1877 37),(R (R Z6056 u6 6) u70 70),(R u37 Z1877 37),(R u37 Z1877 37)⟩,(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨⟨Z639,Z3816,Z639,Z639⟩,⟨(R u27 Z1371 27),Z5409,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2181,(R (R Z6911 u6 6) u70 70),Z2181,Z2181⟩,(R u57 Z2956 57)⟩,⟨⟨Z776,Z4992,Z776,Z776⟩,⟨Z1515,(R Z5591 u112 112),Z1515,Z1515⟩,⟨(R u103 Z2428 103),(R (R Z6980 u6 6) u70 70),(R u103 Z2428 103),(R u103 Z2428 103)⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3408,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,Z5155,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5805,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2657,(R Z7573 u85 85),Z2657,Z2657⟩⟩,⟨⟨Z469,Z3645,Z469,Z469⟩,⟨Z1208,Z5317,Z1208,Z1208⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z6080 u6 6) u70 70),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,Z2862⟩,⟨⟨Z677,Z3840,Z677,Z677⟩,⟨Z1394,Z5453,Z1394,Z1394⟩,⟨(R u108 Z2263 108),(R (R Z6928 u6 6) u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z826 u112 112),(R Z5069 u120 120),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1543,Z5651,Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R (R Z6998 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3241⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3462,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1063,(R Z5173 u112 112),Z1063,Z1063⟩,⟨Z1765,(R Z5851 u112 112),Z1765,Z1765⟩,⟨Z2675,Z7719,Z2675,Z2675⟩⟩,⟨⟨Z508,Z3707,Z508,Z508⟩,⟨(R Z1249 u120 120),(R Z5356 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u57 Z2076 57),(R (R Z6100 u6 6) u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2879⟩,⟨⟨Z716,Z3880,Z716,Z716⟩,⟨(R u91 Z1429 91),Z5487,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2294 37),(R (R Z6945 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z907,Z5087,Z907,Z907⟩,⟨(R u27 Z1570 27),Z5695,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,(R (R Z7022 u6 6) u70 70),Z2568,Z2568⟩,Z3269⟩⟩,⟨⟨⟨(R u103 Z345 103),Z3524,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1134,Z5190,Z1134,Z1134⟩,⟨(R u4 Z1828 4),(R (R Z6031 u6 6) u70 70),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u37 Z2720 37),Z7803,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,⟨Z1324,Z5381,Z1324,Z1324⟩,⟨(R Z2140 u44 44),(R (R Z6893 u6 6) u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨Z751,(R Z4453 u120 120),Z751,Z751⟩,⟨(R Z1499 u85 85),(R Z5547 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2376 u102 102) u109 109) u112 112),(R (R (R Z6962 u6 6) u70 70) u85 85),(R (R (R Z2376 u102 102) u109 109) u112 112),(R (R (R Z2376 u102 102) u109 109) u112 112)⟩,Z3180⟩,⟨⟨Z931,Z5105,Z931,Z931⟩,⟨Z1621,(R Z5737 u112 112),Z1621,Z1621⟩,⟨Z2588,Z7112,Z2588,Z2588⟩,Z3288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5132,Z985,Z985⟩,⟨Z1650,(R Z5775 u120 120),Z1650,Z1650⟩,⟨Z2645,Z7449,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z437 65),Z3615,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1184,(R (R Z5294 u112 112) u120 120),Z1184,Z1184⟩,⟨(R (R u37 Z1888 37) u39 39),(R (R Z6060 u6 6) u70 70),(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩,Z2811⟩,⟨⟨Z644,Z3821,Z644,Z644⟩,⟨(R u91 Z1380 91),Z5416,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),(R (R Z6915 u6 6) u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u8 Z782 8),(R Z5051 u120 120),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1524,(R Z5604 u120 120),Z1524,Z1524⟩,⟨Z2439,(R (R Z6984 u6 6) u70 70),Z2439,Z2439⟩,Z3208⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨Z1033,Z5159,Z1033,Z1033⟩,⟨Z1733,(R Z5832 u120 120),Z1733,Z1733⟩,⟨Z2661,(R Z7611 u85 85),Z2661,Z2661⟩⟩,⟨⟨Z478,Z3661,Z478,Z478⟩,⟨(R u8 Z1213 8),Z5321,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z6084 u6 6) u70 70),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z2866⟩,⟨⟨Z684,Z3859,Z684,Z684⟩,⟨(R u27 Z1398 27),Z5464,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6932 u6 6) u70 70),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R Z3073 u44 44)⟩,⟨⟨Z830,Z5073,Z830,Z830⟩,⟨Z1548,Z5661,Z1548,Z1548⟩,⟨Z2541,(R (R Z7003 u6 6) u70 70),Z2541,Z2541⟩,Z3251⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3488,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1068,(R Z5177 u112 112),Z1068,Z1068⟩,⟨(R Z1788 u39 39),(R Z5857 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2694 u120 120),Z7744,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨(R (R Z1253 u72 72) u120 120),Z5361,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u121 Z2093 121),Z6660,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2885⟩,⟨⟨(R Z723 u70 70),Z3884,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1456,(R Z5493 u112 112),Z1456,Z1456⟩,⟨Z2341,(R (R Z6949 u6 6) u70 70),Z2341,Z2341⟩,(R u121 Z3138 121)⟩,⟨⟨Z913,Z5091,Z913,Z913⟩,⟨(R u91 Z1584 91),Z5700,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,(R (R Z7026 u6 6) u70 70),Z2574,Z2574⟩,Z3273⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z3563,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5205,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u4 Z1837 4),(R (R Z6040 u6 6) u70 70),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2766,Z7811,Z2766,Z2766⟩⟩,⟨⟨(R Z588 u44 44),Z3763,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1330,(R Z5390 u112 112),Z1330,Z1330⟩,⟨Z2150,(R (R Z6898 u6 6) u70 70),Z2150,Z2150⟩,(R u121 Z2943 121)⟩,⟨⟨Z755,(R Z4573 u120 120),Z755,Z755⟩,⟨Z1503,Z5561,Z1503,Z1503⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R (R Z6967 u6 6) u70 70) u85 85),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3187⟩,⟨⟨Z935,Z5109,Z935,Z935⟩,⟨Z1628,Z5751,Z1628,Z1628⟩,⟨Z2592,Z7160,Z2592,Z2592⟩,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3316 u112 112) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z953 27),Z5115,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1634,(R Z5757 u120 120),Z1634,Z1634⟩,⟨Z2604,Z7349,Z2604,Z2604⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3579,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1158,Z5219,Z1158,Z1158⟩,⟨(R u108 Z1855 108),(R (R Z6046 u6 6) u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2777,Z7845,Z2777,Z2777⟩⟩,⟨⟨(R u108 Z607 108),Z3789,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1354,(R Z5400 u112 112),Z1354,Z1354⟩,⟨(R u108 Z2157 108),(R (R Z6903 u6 6) u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z761,(R Z4715 u120 120),Z761,Z761⟩,⟨Z1508,(R Z5573 u120 120),Z1508,Z1508⟩,⟨Z2388,(R (R Z6972 u6 6) u70 70),Z2388,Z2388⟩,Z3195⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3384,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u4 Z1003 4),(R Z5141 u112 112),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1655,Z5782,Z1655,Z1655⟩,⟨Z2650,Z7482,Z2650,Z2650⟩⟩,⟨⟨Z455,Z3633,Z455,Z455⟩,⟨(R Z1200 u85 85),Z5305,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1911 37),(R (R Z6067 u6 6) u70 70),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R Z2830 u39 39)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3826,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),Z5441,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R (R Z6920 u6 6) u70 70),Z2207,Z2207⟩,(R u121 Z2982 121)⟩,⟨⟨Z800,Z5059,Z800,Z800⟩,⟨Z1533,(R Z5613 u120 120),Z1533,Z1533⟩,⟨Z2450,(R (R Z6990 u6 6) u70 70),Z2450,Z2450⟩,Z3221⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3441,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1041 u68 68),Z5164,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1752,(R Z5841 u112 112),Z1752,Z1752⟩,⟨Z2666,Z7665,Z2666,Z2666⟩⟩,⟨⟨Z485,Z3670,Z485,Z485⟩,⟨(R u8 Z1220 8),Z5332,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2029 8),(R (R Z6090 u6 6) u70 70),(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2872⟩,⟨⟨Z701,Z3864,Z701,Z701⟩,⟨(R u91 Z1422 91),(R Z5469 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2278 37),(R (R Z6937 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3089⟩,⟨⟨(R Z878 u85 85),Z5080,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨Z2553,(R (R Z7008 u6 6) u70 70),Z2553,Z2553⟩,Z3262⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3496,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1100,Z5182,Z1100,Z1100⟩,⟨(R Z1815 u97 97),(R Z5869 u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2703 37),Z7756,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z534,Z3745,Z534,Z534⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5372,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2122,(R (R Z6886 u6 6) u70 70),Z2122,Z2122⟩,(R u121 Z2930 121)⟩,⟨⟨Z731,Z4249,Z731,Z731⟩,⟨Z1470,(R Z5503 u120 120),Z1470,Z1470⟩,⟨Z2348,(R (R Z6955 u6 6) u70 70),Z2348,Z2348⟩,Z3169⟩,⟨⟨Z923,Z5096,Z923,Z923⟩,⟨(R u91 Z1592 91),Z5708,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,(R (R Z7031 u6 6) u70 70),Z2581,Z2581⟩,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z970 91),Z5121,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1641,(R Z5768 u112 112),Z1641,Z1641⟩,⟨Z2618,Z7372,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z408 1),Z3595,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1164,Z5256,Z1164,Z1164⟩,⟨(R u37 Z1874 37),(R (R Z6053 u6 6) u70 70),(R u37 Z1874 37),(R u37 Z1874 37)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨⟨Z621,Z3811,Z621,Z621⟩,⟨Z1358,(R Z5404 u120 120),Z1358,Z1358⟩,⟨Z2163,(R (R Z6907 u6 6) u70 70),Z2163,Z2163⟩,(R u57 Z2952 57)⟩,⟨⟨Z771,Z4939,Z771,Z771⟩,⟨Z1512,(R Z5583 u120 120),Z1512,Z1512⟩,⟨Z2401,(R (R Z6977 u6 6) u70 70),Z2401,Z2401⟩,Z3199⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3390,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1011,Z5152,Z1011,Z1011⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5786,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2654,Z7523,Z2654,Z2654⟩⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨(R u8 Z1204 8),Z5314,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z6071 u6 6) u70 70),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z672,Z3833,Z672,Z672⟩,⟨(R u91 Z1390 91),Z5448,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2257 108),(R (R Z6924 u6 6) u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z815,Z5065,Z815,Z815⟩,⟨Z1539,(R Z5637 u112 112),Z1539,Z1539⟩,⟨(R Z2460 u44 44),(R (R Z6995 u6 6) u70 70),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3447,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1049,Z5170,Z1049,Z1049⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z5848 u112 112) u120 120),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2671,Z7691,Z2671,Z2671⟩⟩,⟨⟨Z501,Z3692,Z501,Z501⟩,⟨Z1232,Z5342,Z1232,Z1232⟩,⟨(R (R (R (R Z2063 u72 72) u102 102) u112 112) u120 120),(R (R Z6095 u6 6) u70 70),(R (R (R (R Z2063 u72 72) u102 102) u112 112) u120 120),(R (R (R (R Z2063 u72 72) u102 102) u112 112) u120 120)⟩,Z2876⟩,⟨⟨Z709,Z3874,Z709,Z709⟩,⟨(R u91 Z1426 91),(R Z5481 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2287 37),(R (R Z6942 u6 6) u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u108 Z3098 108)⟩,⟨⟨Z904,(R Z5084 u120 120),Z904,Z904⟩,⟨(R u27 Z1564 27),(R Z5692 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,(R (R Z7013 u6 6) u70 70),Z2560,Z2560⟩,Z3266⟩⟩,⟨⟨⟨(R Z326 u39 39),Z3519,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1110,(R Z5187 u120 120),Z1110,Z1110⟩,⟨(R u4 Z1822 4),(R (R Z5879 u6 6) u70 70),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u37 Z2714 37),Z7773,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3750,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,Z5377,Z1307,Z1307⟩,⟨Z2135,(R (R Z6890 u6 6) u70 70),Z2135,Z2135⟩,(R u121 Z2934 121)⟩,⟨⟨Z745,Z4423,Z745,Z745⟩,⟨(R Z1495 u85 85),Z5530,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2353,(R (R (R Z6959 u6 6) u70 70) u85 85),Z2353,Z2353⟩,Z3175⟩,⟨⟨Z927,Z5100,Z927,Z927⟩,⟨Z1606,(R (R Z5734 u112 112) u120 120),Z1606,Z1606⟩,⟨Z2585,(R (R Z7035 u6 6) u70 70),Z2585,Z2585⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z979 91),Z5128,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,(R Z5772 u112 112),Z1647,Z1647⟩,⟨Z2641,(R Z7412 u85 85),Z2641,Z2641⟩⟩,⟨⟨(R u1 Z424 1),Z3604,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1181,Z5275,Z1181,Z1181⟩,⟨(R u37 Z1882 37),(R (R Z6057 u6 6) u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2806⟩,⟨⟨Z640,Z3817,Z640,Z640⟩,⟨(R u27 Z1377 27),(R Z5412 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2188,(R (R Z6912 u6 6) u70 70),Z2188,Z2188⟩,(R u121 Z2973 121)⟩,⟨⟨Z777,(R Z4998 u120 120),Z777,Z777⟩,⟨Z1517,(R Z5594 u120 120),Z1517,Z1517⟩,⟨(R (R Z2431 u109 109) u112 112),(R (R Z6981 u6 6) u70 70),(R (R Z2431 u109 109) u112 112),(R (R Z2431 u109 109) u112 112)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1026,Z5156,Z1026,Z1026⟩,⟨Z1712,(R Z5812 u120 120),Z1712,Z1712⟩,⟨Z2658,(R Z7574 u85 85),Z2658,Z2658⟩⟩,⟨⟨Z471,Z3647,Z471,Z471⟩,⟨(R u8 Z1209 8),Z5318,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z6081 u6 6) u70 70),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z2863⟩,⟨⟨Z678,Z3841,Z678,Z678⟩,⟨(R u27 Z1395 27),Z5458,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),(R (R Z6929 u6 6) u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z5070,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1544,Z5653,Z1544,Z1544⟩,⟨(R u121 Z2523 121),(R (R Z6999 u6 6) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3245⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3463,(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,⟨Z1065,(R (R Z5174 u112 112) u120 120),Z1065,Z1065⟩,⟨Z1773,(R Z5852 u112 112),Z1773,Z1773⟩,⟨Z2682,Z7733,Z2682,Z2682⟩⟩,⟨⟨Z509,Z3708,Z509,Z509⟩,⟨(R (R Z1250 u72 72) u120 120),Z5358,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u57 Z2080 57),Z6280,(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z2882⟩,⟨⟨(R Z718 u70 70),Z3881,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1447,(R (R Z5490 u112 112) u120 120),Z1447,Z1447⟩,⟨(R u37 Z2296 37),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z908,Z5088,Z908,Z908⟩,⟨(R u27 Z1571 27),Z5696,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2570,(R (R Z7023 u6 6) u70 70),Z2570,Z2570⟩,Z3270⟩⟩,⟨⟨⟨(R u103 Z346 103),Z3525,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1136,Z5191,Z1136,Z1136⟩,⟨Z1830,(R (R Z6032 u6 6) u70 70),Z1830,Z1830⟩,⟨Z2753,Z7804,Z2753,Z2753⟩⟩,⟨⟨Z566,Z3757,Z566,Z566⟩,⟨Z1325,(R Z5383 u112 112),Z1325,Z1325⟩,⟨(R u108 Z2144 108),(R (R Z6895 u6 6) u70 70),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z752,Z4467,Z752,Z752⟩,⟨Z1500,Z5548,Z1500,Z1500⟩,⟨(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R (R Z6963 u6 6) u70 70) u85 85),(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R (R Z2377 u102 102) u109 109) u112 112)⟩,Z3181⟩,⟨⟨Z932,Z5106,Z932,Z932⟩,⟨Z1622,(R Z5747 u120 120),Z1622,Z1622⟩,⟨Z2589,Z7114,Z2589,Z2589⟩,Z3289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5134 u120 120),Z989,Z989⟩,⟨Z1651,Z5776,Z1651,Z1651⟩,⟨Z2646,Z7466,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z441 65),Z3616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1196 u85 85),(R Z5296 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1906 37),(R (R Z6062 u6 6) u70 70),(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2813⟩,⟨⟨Z647,Z3822,Z647,Z647⟩,⟨(R u91 Z1381 91),(R Z5424 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2195 u44 44),(R (R Z6916 u6 6) u70 70),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z783,(R Z5053 u120 120),Z783,Z783⟩,⟨Z1525,Z5606,Z1525,Z1525⟩,⟨Z2443,(R (R Z6986 u6 6) u70 70),Z2443,Z2443⟩,Z3209⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3418,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1036 u68 68),Z5160,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1734,Z5835,Z1734,Z1734⟩,⟨Z2662,(R Z7629 u85 85),Z2662,Z2662⟩⟩,⟨⟨Z480,Z3663,Z480,Z480⟩,⟨Z1214,Z5322,Z1214,Z1214⟩,⟨Z2011,(R (R Z6085 u6 6) u70 70),Z2011,Z2011⟩,Z2867⟩,⟨⟨Z687,Z3860,Z687,Z687⟩,⟨(R u27 Z1400 27),Z5465,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R (R Z6933 u6 6) u70 70) u85 85),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3074⟩,⟨⟨(R u1 Z836 1),Z5074,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1549,(R Z5665 u112 112),Z1549,Z1549⟩,⟨Z2544,(R (R Z7004 u6 6) u70 70),Z2544,Z2544⟩,Z3257⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3489,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1095,Z5178,Z1095,Z1095⟩,⟨(R u103 Z1797 103),(R Z5859 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2695 u120 120),Z7745,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3719,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1254,Z5363,Z1254,Z1254⟩,⟨(R u121 Z2100 121),Z6676,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2915 57)⟩,⟨⟨Z724,Z3885,Z724,Z724⟩,⟨Z1461,(R Z5495 u120 120),Z1461,Z1461⟩,⟨Z2342,(R (R Z6950 u6 6) u70 70),Z2342,Z2342⟩,(R u121 Z3144 121)⟩,⟨⟨Z914,Z5092,Z914,Z914⟩,⟨(R u91 Z1585 91),(R Z5702 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2577,(R (R Z7027 u6 6) u70 70),Z2577,Z2577⟩,Z3274⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),Z3564,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1147 u70 70),Z5206,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u108 Z1846 108),(R (R Z6041 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2771,Z7813,Z2771,Z2771⟩⟩,⟨⟨Z592,Z3776,Z592,Z592⟩,⟨Z1344,(R Z5393 u120 120),Z1344,Z1344⟩,⟨Z2152,(R (R Z6899 u6 6) u70 70),Z2152,Z2152⟩,(R u121 Z2944 121)⟩,⟨⟨Z757,(R Z4575 u120 120),Z757,Z757⟩,⟨Z1504,Z5564,Z1504,Z1504⟩,⟨Z2382,(R (R (R Z6968 u6 6) u70 70) u85 85),Z2382,Z2382⟩,Z3188⟩,⟨⟨Z936,(R Z5111 u120 120),Z936,Z936⟩,⟨Z1629,Z5752,Z1629,Z1629⟩,⟨Z2593,Z7289,Z2593,Z2593⟩,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),Z5116,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z5758,Z1635,Z1635⟩,⟨Z2606,Z7358,Z2606,Z2606⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3589,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1161,Z5220,Z1161,Z1161⟩,⟨(R u108 Z1858 108),(R (R Z6048 u6 6) u70 70),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2778,Z7850,Z2778,Z2778⟩⟩,⟨⟨(R u108 Z610 108),Z3794,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1355,(R Z5401 u112 112),Z1355,Z1355⟩,⟨(R u108 Z2158 108),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z764,(R Z4717 u120 120),Z764,Z764⟩,⟨Z1509,Z5574,Z1509,Z1509⟩,⟨Z2389,(R (R Z6973 u6 6) u70 70),Z2389,Z2389⟩,Z3196⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨(R u4 Z1005 4),Z5148,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1656,(R Z5783 u120 120),Z1656,Z1656⟩,⟨Z2651,Z7484,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3635,Z459,Z459⟩,⟨Z1201,(R Z5307 u120 120),Z1201,Z1201⟩,⟨(R u37 Z1913 37),(R (R Z6068 u6 6) u70 70),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R Z2832 u39 39)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3828,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z5443,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,(R (R Z6921 u6 6) u70 70),Z2222,Z2222⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z804,Z5061,Z804,Z804⟩,⟨Z1535,(R Z5621 u120 120),Z1535,Z1535⟩,⟨Z2451,(R (R Z6991 u6 6) u70 70),Z2451,Z2451⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3443,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1043,(R Z5165 u112 112),Z1043,Z1043⟩,⟨Z1754,(R Z5842 u112 112),Z1754,Z1754⟩,⟨Z2667,Z7673,Z2667,Z2667⟩⟩,⟨⟨Z488,Z3689,Z488,Z488⟩,⟨(R u8 Z1221 8),(R Z5333 u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2030 8),(R (R Z6092 u6 6) u70 70),(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2873⟩,⟨⟨Z703,Z3866,Z703,Z703⟩,⟨(R u91 Z1423 91),Z5470,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2281 37),(R (R Z6938 u6 6) u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u108 Z3095 108)⟩,⟨⟨Z883,(R Z5081 u112 112),Z883,Z883⟩,⟨(R u27 Z1558 27),Z5671,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2554,(R (R Z7010 u6 6) u70 70),Z2554,Z2554⟩,Z3263⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3508,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1102,(R Z5183 u120 120),Z1102,Z1102⟩,⟨Z1818,(R Z5870 u120 120),Z1818,Z1818⟩,⟨(R u37 Z2706 37),Z7757,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3746,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5373,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2124,(R (R Z6887 u6 6) u70 70),Z2124,Z2124⟩,(R u121 Z2931 121)⟩,⟨⟨Z733,(R Z4407 u120 120),Z733,Z733⟩,⟨Z1476,(R Z5505 u120 120),Z1476,Z1476⟩,⟨Z2349,(R (R Z6956 u6 6) u70 70),Z2349,Z2349⟩,Z3172⟩,⟨⟨Z924,Z5097,Z924,Z924⟩,⟨(R u91 Z1596 91),(R Z5710 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2582,(R (R Z7032 u6 6) u70 70),Z2582,Z2582⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3325,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z971 91),(R Z5123 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,(R Z5769 u112 112),Z1642,Z1642⟩,⟨Z2621,Z7376,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z411 1),Z3598,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1170,Z5272,Z1170,Z1170⟩,⟨(R u37 Z1875 37),(R (R Z6054 u6 6) u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z624,Z3813,Z624,Z624⟩,⟨(R u27 Z1363 27),Z5405,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2168,(R (R Z6908 u6 6) u70 70),Z2168,Z2168⟩,(R u57 Z2953 57)⟩,⟨⟨Z773,(R Z4975 u120 120),Z773,Z773⟩,⟨Z1513,Z5587,Z1513,Z1513⟩,⟨(R Z2403 u39 39),(R (R Z6978 u6 6) u70 70),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3403,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,(R Z5153 u120 120),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5787,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2655,Z7531,Z2655,Z2655⟩⟩,⟨⟨Z465,Z3642,Z465,Z465⟩,⟨Z1205,Z5315,Z1205,Z1205⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z6072 u6 6) u70 70),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z2860⟩,⟨⟨Z674,Z3835,Z674,Z674⟩,⟨(R u91 Z1391 91),(R Z5450 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2258 108),(R (R Z6926 u6 6) u70 70),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z824 u72 72),(R Z5066 u112 112),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1541,(R Z5647 u120 120),Z1541,Z1541⟩,⟨(R Z2461 u44 44),(R (R Z6996 u6 6) u70 70),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3449,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,Z5171,Z1051,Z1051⟩,⟨(R Z1762 u97 97),(R (R Z5849 u112 112) u120 120),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2672,Z7693,Z2672,Z2672⟩⟩,⟨⟨Z506,Z3694,Z506,Z506⟩,⟨Z1238,Z5351,Z1238,Z1238⟩,⟨Z2064,(R (R Z6096 u6 6) u70 70),Z2064,Z2064⟩,Z2877⟩,⟨⟨Z710,Z3875,Z710,Z710⟩,⟨(R u91 Z1427 91),Z5485,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2290 37),(R (R Z6943 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3100⟩,⟨⟨Z905,Z5085,Z905,Z905⟩,⟨(R u27 Z1565 27),Z5693,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2561,(R (R Z7014 u6 6) u70 70),Z2561,Z2561⟩,Z3267⟩⟩,⟨⟨⟨Z343,Z3521,Z343,Z343⟩,⟨Z1113,(R Z5188 u120 120),Z1113,Z1113⟩,⟨Z1824,(R (R Z6029 u6 6) u70 70),Z1824,Z1824⟩,⟨(R u37 Z2716 37),Z7774,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3752,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1318,(R Z5378 u120 120),Z1318,Z1318⟩,⟨Z2136,(R (R Z6891 u6 6) u70 70),Z2136,Z2136⟩,(R u121 Z2935 121)⟩,⟨⟨Z747,Z4429,Z747,Z747⟩,⟨Z1496,(R Z5538 u120 120),Z1496,Z1496⟩,⟨Z2354,(R (R (R Z6960 u6 6) u70 70) u85 85),Z2354,Z2354⟩,Z3177⟩,⟨⟨Z929,Z5101,Z929,Z929⟩,⟨Z1609,(R Z5735 u112 112),Z1609,Z1609⟩,⟨Z2586,(R (R Z7036 u6 6) u70 70),Z2586,Z2586⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z980 91),Z5129,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,(R Z5773 u112 112),Z1648,Z1648⟩,⟨Z2642,(R Z7418 u85 85),Z2642,Z2642⟩⟩,⟨⟨Z429,Z3613,Z429,Z429⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨(R u37 Z1883 37),(R (R Z6058 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2807⟩,⟨⟨Z642,Z3818,Z642,Z642⟩,⟨(R u91 Z1378 91),(R Z5413 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2191 u44 44),(R (R Z6913 u6 6) u70 70),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u8 Z779 8),(R Z5014 u112 112),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1518,Z5596,Z1518,Z1518⟩,⟨Z2437,(R (R Z6982 u6 6) u70 70),Z2437,Z2437⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z5157,Z1028,Z1028⟩,⟨Z1726,(R Z5821 u112 112),Z1726,Z1726⟩,⟨Z2659,(R Z7593 u85 85),Z2659,Z2659⟩⟩,⟨⟨Z472,Z3649,Z472,Z472⟩,⟨(R u8 Z1211 8),Z5319,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z6082 u6 6) u70 70),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z2864⟩,⟨⟨Z681,Z3854,Z681,Z681⟩,⟨(R u27 Z1396 27),(R Z5460 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),(R (R Z6930 u6 6) u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3052⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z5071,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1546,(R Z5656 u112 112),Z1546,Z1546⟩,⟨(R u121 Z2529 121),(R (R Z7000 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3246⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3465,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1066,(R Z5175 u112 112),Z1066,Z1066⟩,⟨(R Z1786 u39 39),(R Z5853 u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2688,Z7737,Z2688,Z2688⟩⟩,⟨⟨Z510,Z3713,Z510,Z510⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5359 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u57 Z2083 57),Z6520,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z2883⟩,⟨⟨(R Z721 u70 70),Z3882,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1449,(R Z5491 u112 112),Z1449,Z1449⟩,⟨Z2329,(R (R Z6947 u6 6) u70 70),Z2329,Z2329⟩,(R u57 Z3118 57)⟩,⟨⟨Z909,Z5089,Z909,Z909⟩,⟨(R u27 Z1572 27),(R Z5698 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2571,(R (R Z7024 u6 6) u70 70),Z2571,Z2571⟩,Z3271⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3536,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1139,Z5192,Z1139,Z1139⟩,⟨(R u4 Z1831 4),(R (R Z6034 u6 6) u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2755,Z7808,Z2755,Z2755⟩⟩,⟨⟨(R u4 Z576 4),Z3760,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1326,(R Z5386 u120 120),Z1326,Z1326⟩,⟨(R u108 Z2145 108),(R (R Z6896 u6 6) u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z753,(R Z4527 u112 112),Z753,Z753⟩,⟨Z1501,(R Z5552 u112 112),Z1501,Z1501⟩,⟨(R (R Z2378 u109 109) u112 112),(R (R (R Z6965 u6 6) u70 70) u85 85),(R (R Z2378 u109 109) u112 112),(R (R Z2378 u109 109) u112 112)⟩,Z3183⟩,⟨⟨Z933,Z5107,Z933,Z933⟩,⟨Z1625,(R Z5749 u120 120),Z1625,Z1625⟩,⟨Z2590,Z7133,Z2590,Z2590⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z992 4),Z5135,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1652,Z5777,Z1652,Z1652⟩,⟨Z2647,Z7467,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z443 65),Z3619,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1197 u85 85),(R Z5297 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1907 37),(R (R Z6064 u6 6) u70 70),(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2815⟩,⟨⟨Z656,Z3823,Z656,Z656⟩,⟨(R u91 Z1382 91),Z5431,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2197 108),(R (R Z6917 u6 6) u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u8 Z786 8),Z5055,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1526,Z5608,Z1526,Z1526⟩,⟨Z2444,(R (R Z6987 u6 6) u70 70),Z2444,Z2444⟩,Z3210⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3420,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1038 u68 68),(R Z5161 u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1735,Z5837,Z1735,Z1735⟩,⟨Z2663,Z7652,Z2663,Z2663⟩⟩,⟨⟨Z481,Z3665,Z481,Z481⟩,⟨Z1216,(R Z5323 u120 120),Z1216,Z1216⟩,⟨Z2025,(R (R Z6086 u6 6) u70 70),Z2025,Z2025⟩,Z2868⟩,⟨⟨Z690,Z3861,Z690,Z690⟩,⟨(R u27 Z1401 27),(R Z5466 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6934 u6 6) u70 70),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u1 Z842 1),Z5076,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1550,Z5667,Z1550,Z1550⟩,⟨Z2547,(R (R Z7005 u6 6) u70 70),Z2547,Z2547⟩,Z3258⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3491,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1096,(R Z5179 u120 120),Z1096,Z1096⟩,⟨Z1801,Z5860,Z1801,Z1801⟩,⟨(R Z2696 u120 120),Z7746,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3722,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5366 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z6700,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2916 57)⟩,⟨⟨Z726,Z3890,Z726,Z726⟩,⟨Z1467,Z5496,Z1467,Z1467⟩,⟨Z2343,(R (R Z6951 u6 6) u70 70),Z2343,Z2343⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z918,Z5093,Z918,Z918⟩,⟨(R u91 Z1586 91),(R Z5704 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,(R (R Z7028 u6 6) u70 70),Z2578,Z2578⟩,Z3275⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3572,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1148,Z5212,Z1148,Z1148⟩,⟨Z1847,(R (R Z6042 u6 6) u70 70),Z1847,Z1847⟩,⟨Z2774,Z7814,Z2774,Z2774⟩⟩,⟨⟨(R u108 Z598 108),Z3784,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1347,Z5394,Z1347,Z1347⟩,⟨(R u108 Z2154 108),(R (R Z6900 u6 6) u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z758,(R (R Z4657 u112 112) u120 120),Z758,Z758⟩,⟨Z1505,(R Z5567 u112 112),Z1505,Z1505⟩,⟨Z2383,(R (R (R Z6969 u6 6) u70 70) u85 85),Z2383,Z2383⟩,Z3192⟩,⟨⟨(R u27 Z941 27),Z5112,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1630,(R Z5754 u112 112),Z1630,Z1630⟩,⟨Z2594,Z7296,Z2594,Z2594⟩,(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30998 ok30998)
