import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s26467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 131404458762415) (lf 1117009263874179112) (lf 131404458762415) (lf 131404458762415)) (node (lf 696341) (lf 129753378816036) (lf 696341) (lf 696341)) (lf 141303419363565)) (node (node (lf 14161207443) (lf 954870333990141982) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9298167918430513791028) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 140752253354076) (lf 15101305045) (lf 15101305045)) (lf 17114816699)) (node (node (lf 14832377997) (lf 1026927929504596020) (lf 14832377997) (lf 14832377997)) (node (lf 4228341807) (lf 81373255860236) (lf 4228341807) (lf 4228341807)) (lf 1099005867797004452) (lf 70927023743041)) (node (node (lf 55528894308389) (lf 1026943869671735392) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 90169885884436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129722662957) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 8855220876281263800364) (lf 4362477615) (lf 4362477615)) (node (lf 122060220809366) (lf 103365904662576) (lf 122060220809366) (lf 122060220809366)) (lf 2007267)) (node (node (lf 14295670933) (lf 116561319460904) (lf 14295670933) (lf 14295670933)) (node (lf 16711622809) (lf 9371954901322555981888) (lf 16711622809) (lf 16711622809)) (lf 140202699579551) (lf 141304224768221)) (node (node (lf 86441664369572614550765582) (lf 1080971125435793466) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738221944865) (lf 8707601870102859120652) (lf 35738221944865) (lf 35738221944865)) (lf 1071984270166999206) (lf 141304359002305)) (node (node (lf 6912548903) (lf 1135032463510175844) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 140747421515796) (lf 1679555) (lf 1679555)) (lf 139104396091565) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961004) (lf 9150593961442522431532) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120868937) (lf 1949806) (lf 8120868937) (lf 8120868937)) (lf 7852433461)) (node (node (lf 2214797333) (lf 900814492802809900) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 9150611991234194735176) (lf 68723570860085) (lf 68723570860085)) (lf 70925010313249) (lf 9445872513900345000124)) (node (node (lf 8191210140627843104910) (lf 1116998270033264704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171361) (lf 120955675049996) (lf 106115557171361) (lf 106115557171361)) (lf 62129454227529) (lf 141303419248833)) (node (node (lf 33538393350181) (lf 6641602569237720039448) (lf 33538393350181) (lf 33538393350181)) (node (lf 893005) (lf 129752707727386) (lf 893005) (lf 893005)) (lf 69826438291503) (lf 3178821))) (node (node (node (lf 3154370575) (lf 963877532842246168) (lf 3154370575) (lf 3154370575)) (node (lf 1098981675520925860) (lf 9298113871936450363438) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16846135515) (lf 122058407919676) (lf 16846135515) (lf 16846135515)) (lf 141303956185273)) (node (node (lf 14698111123) (lf 963877534318641198) (lf 14698111123) (lf 14698111123)) (node (lf 106115557138605) (lf 9372063005305799114848) (lf 106115557138605) (lf 106115557138605)) (lf 15772442787) (lf 140204578824415)) (node (node (lf 123705863954585) (lf 963886881576763476) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728707) (lf 90169483231246) (lf 1728707) (lf 1728707)) (lf 136904835899593) (lf 3162383)) (node (node (lf 103915460010125) (lf 9298167906335885885470) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 8191147090228696973344) (lf 16040714439) (lf 16040714439)) (lf 9372022478413690945710) (lf 3277145)))) (node (node (node (node (lf 9518673074317735018500) (lf 3539303) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 855780697969049742) (lf 1117015860944044072) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134155184283858) (lf 8707655926492527198244) (lf 134155184283858) (lf 134155184283858)) (lf 141303419363505)) (node (node (lf 46732801155093) (lf 1035935127282958366) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 9298023806540972556346) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 140752387571806) (lf 1826911) (lf 1826911)) (lf 70926889607277)) (node (node (lf 14832607381) (lf 1116999922052169780) (lf 14832607381) (lf 14832607381)) (node (lf 8523341855) (lf 84671790792716) (lf 8523341855) (lf 8523341855)) (lf 61029942616135) (lf 70926889590849)) (node (node (lf 88255274414894044227608580) (lf 1080987068958376032) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 860233) (lf 96766955749396) (lf 860233) (lf 860233)) (lf 110016824881924623630630956) (lf 3408169))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (node (lf 3288703017) (lf 7084387488397454164012) (lf 3288703017) (lf 3288703017)) (node (lf 6510272597) (lf 129754184122416) (lf 6510272597) (lf 6510272597)) (lf 1859795)) (node (node (lf 5838675991) (lf 125353654517800) (lf 5838675991) (lf 5838675991)) (node (lf 138001528627387) (lf 9372026958916594040896) (lf 138001528627387) (lf 138001528627387)) (lf 9371954918371161129118) (lf 139105067049149)) (node (node (lf 122606352326807) (lf 1144021520219095098) (lf 122606352326807) (lf 122606352326807)) (node (lf 96716463925156082222497824) (lf 1146892) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1908841) (lf 141304358904033)) (node (node (lf 11745419399) (lf 1117019164512288870) (lf 11745419399) (lf 11745419399)) (node (lf 1695939) (lf 87971265249306) (lf 1695939) (lf 1695939)) (lf 130307497500845) (lf 3522871))) (node (node (node (lf 13423018118) (lf 3359103) (lf 13423018118) (lf 13423018118)) (node (lf 131954281685166) (lf 9372026947921477763116) (lf 131954281685166) (lf 131954281685166)) (node (lf 8120967193) (lf 8707755012281399296048) (lf 8120967193) (lf 8120967193)) (lf 16712114357)) (node (node (lf 10805780631) (lf 1008913530458210348) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311917) (lf 8265105231896812109908) (lf 68723839311917) (lf 68723839311917)) (lf 141302345490593) (lf 2089087)) (node (node (lf 35736342749209) (lf 1144021520621748288) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197728417) (lf 130851279847436) (lf 141300197728417) (lf 141300197728417)) (lf 57731139051561) (lf 9482770504547611443392)) (node (node (lf 59927477755949) (lf 8265042148516679974936) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315496973) (lf 6493992592248802672672) (lf 7315496973) (lf 7315496973)) (lf 132507192090799) (lf 3293509))) (node (node (node (lf 927837190347636870) (lf 1035935126880305176) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 516153) (lf 9150666020136072118318) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 140750105870396) (lf 14967070875) (lf 14967070875)) (lf 136905574121656)) (node (node (lf 12684894363) (lf 1035935128356700206) (lf 12684894363) (lf 12684894363)) (node (lf 139101174472877) (lf 9150666049822886068324) (lf 139101174472877) (lf 139101174472877)) (lf 7047258149) (lf 1153061709118423230)) (node (node (lf 15101075617) (lf 1035944475614822484) (lf 15101075617) (lf 15101075617)) (node (lf 1459212463857270788) (lf 140747018862606) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 1117024664621465800) (lf 3277077)) (node (node (lf 846773498580074636) (lf 1008901980485435432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714383) (lf 120957017227296) (lf 16040714383) (lf 16040714383)) (lf 62129856946225) (lf 3244381)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715618958) (lf 1117018059967332392) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134155184283796) (lf 108862657576996) (lf 134155184283796) (lf 134155184283796)) (lf 141303419314353)) (node (node (lf 10182981059645083369476) (lf 1144001176099864606) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825541145) (lf 9298167921729048674362) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 130857722298476) (lf 69825364418591) (lf 69825364418591)) (lf 70926889361469)) (node (node (lf 990895282853200020) (lf 900827140340645946) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17114341567) (lf 87970325725196) (lf 17114341567) (lf 17114341567)) (lf 131407277777123) (lf 70926621089889)) (node (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 745549) (lf 8117360107336654782484) (lf 745549) (lf 745549)) (lf 110016824881924623227781164) (lf 3359023))) (node (node (node (lf 1171591) (lf 3375481) (lf 1171591) (lf 1171591)) (node (lf 4362477609) (lf 9150449846254446313516) (lf 4362477609) (lf 4362477609)) (node (lf 6510272585) (lf 122058407919676) (lf 6510272585) (lf 6510272585)) (lf 8121131109)) (node (node (lf 10268893319) (lf 136352529055784) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261210) (lf 8486457146985404858440) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6510338141) (lf 141304224653533)) (node (node (lf 87421577519247) (lf 963877535526600768) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788228421268019740704) (lf 140746884644876) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 57731273498665) (lf 141304224751841)) (node (node (lf 57727649128485) (lf 1117024662070427760) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794243) (lf 1261594) (lf 1794243) (lf 1794243)) (lf 8855504637150434525356) (lf 3326269))) (node (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 11363716799950966136868) (lf 7822230230848925761582) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1794139) (lf 127555160834096) (lf 1794139) (lf 1794139)) (lf 16443547861)) (node (node (lf 12416458905) (lf 1080971124496269356) (lf 12416458905) (lf 12416458905)) (node (lf 106115557187757) (lf 9298167936022699835476) (lf 106115557187757) (lf 106115557187757)) (lf 1153045214564941984) (lf 14093889002893577273406)) (node (node (lf 4362346521) (lf 1026930679290298440) (lf 4362346521) (lf 4362346521)) (node (lf 141300197630113) (lf 8781713105571002810380) (lf 141300197630113) (lf 141300197630113)) (lf 132506789404901) (lf 3514795)) (node (node (lf 59926403915789) (lf 9150539907251877609496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 96767761055776) (lf 1695823) (lf 1695823)) (lf 140203907735727) (lf 3227975))) (node (node (node (lf 3288457229) (lf 1144021517937393688) (lf 3288457229) (lf 3288457229)) (node (lf 1396149973103722518) (lf 8264979113515059462196) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1810525) (lf 129755660517446) (lf 1810525) (lf 1810525)) (lf 8389615675)) (node (node (lf 14832328853) (lf 1144021519413788718) (lf 14832328853) (lf 14832328853)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (lf 128108474425509) (lf 70927023841401)) (node (node (lf 11208532131) (lf 1144030866671910996) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 122055320911886) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3195163)) (node (node (lf 1062952877763625100) (lf 963875879145439272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 130852622024736) (lf 14698586323) (lf 14698586323)) (lf 62129722695729) (lf 3162463)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 1135043453861691432) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 127554355527716) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011597586608)) (node (node (lf 12147925139) (lf 107214463729704) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 9298122889031309770816) (lf 12416622745) (lf 12416622745)) (lf 123710025162911) (lf 114852675792889672658288700)) (node (node (lf 1302559) (lf 1026922978950807610) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 7305649320498383061004) (lf 12819226783) (lf 12819226783)) (lf 128108608413863) (lf 116061638510497148122693696)) (node (node (lf 1026919682631049378) (lf 1080989267981631588) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 647179) (lf 122055723565076) (lf 647179) (lf 647179)) (lf 139104396091621) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 8265096202707324796972) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839069209) (lf 1802332) (lf 5839069209) (lf 5839069209)) (lf 8389566549)) (node (node (lf 10671546503) (lf 810742500255236140) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 9150548940839411433544) (lf 35738222026805) (lf 35738222026805)) (lf 6510338081) (lf 139104664395965)) (node (node (lf 122608365592719) (lf 1026927930309902400) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691323553) (lf 103363488743436) (lf 106115691323553) (lf 106115691323553)) (lf 66527500755017) (lf 141304224555201)) (node (node (lf 10920940896786378440740) (lf 1135043454868357240) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925259) (lf 108861986488346) (lf 1925259) (lf 1925259)) (lf 1957999) (lf 3440961))) (node (node (node (lf 1155085) (lf 878300893584719896) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 8265006131814288850990) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 8707908134668730171440) (lf 6376087579) (lf 6376087579)) (lf 2039929)) (node (node (lf 10404369013426299748362) (lf 878300895061114926) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139100906021045) (lf 9150666047623862812768) (lf 139100906021045) (lf 139100906021045)) (lf 15504023779) (lf 141304358985951)) (node (node (lf 10805829785) (lf 1117002668079775816) (lf 10805829785) (lf 10805829785)) (node (lf 9445602264933595480224) (lf 84671925010446) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132506789404873) (lf 3244301)) (node (node (lf 130304007577765) (lf 9150593950447406153752) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 129753110380576) (lf 7449862223) (lf 7449862223)) (lf 9372026984762366017710) (lf 3260747))) (node (node (node (lf 1812111379) (lf 878300893987373086) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 8855301945472603127860) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043788) (lf 122060555403356) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 16980599003)) (node (node (lf 10805747853) (lf 954870335466537012) (lf 10805747853) (lf 10805747853)) (node (lf 4362592315) (lf 78074720927756) (lf 4362592315) (lf 4362592315)) (lf 134705812644005) (lf 70927023808625)) (node (node (lf 1351717) (lf 1080981571400237142) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 140747018862606) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16846282987) (lf 3178785)) (node (node (lf 91277957943850287122137102) (lf 1144019866924613672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 103365099356196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13577312605488510992432) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 1008923970718318632) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241820693) (lf 6936768495413189017636) (lf 6241820693) (lf 6241820693)) (lf 132507192107185)) (node (node (lf 14161240211) (lf 963877533244899358) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 9371954894725486215220) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 127558247841886) (lf 16980386013) (lf 16980386013)) (lf 16846119099)) (node (node (lf 14832607393) (lf 1035935128759353396) (lf 14832607393) (lf 14832607393)) (node (lf 4228341791) (lf 8117234002149041668108) (lf 4228341791) (lf 4228341791)) (lf 1099008066820260004) (lf 70927023611969)) (node (node (lf 55528894341157) (lf 1026943873429831776) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 6493992585651732906004) (lf 1646665) (lf 1646665)) (lf 68727060930605) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 6862999537914772619308) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211594469526) (lf 108863462883376) (lf 118211594469526) (lf 118211594469526)) (lf 2007251)) (node (node (lf 954862087250813074) (lf 117660831105064) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1116998273120764056) (lf 9298194946625347829824) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 9371954918371161194702) (lf 141304224768189)) (node (node (lf 88521357615247) (lf 1116994971498381370) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862567473) (lf 96766418878476) (lf 70922862567473) (lf 70922862567473)) (lf 1044962122311188646) (lf 141304358969585)) (node (node (lf 6912598055) (lf 1144039659006836836) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 8560280123490093989908) (lf 1794253) (lf 1794253)) (lf 132507057627309) (lf 3408183))) (node (node (node (lf 1245318) (lf 3391869) (lf 1245318) (lf 1245318)) (node (lf 1080969475564880044) (lf 9298167914032467279916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120868889) (lf 2097280) (lf 8120868889) (lf 8120868889)) (lf 16980582645)) (node (node (lf 10330428900450345598996) (lf 954870334929666092) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 8855473093253559795784) (lf 68723570860077) (lf 68723570860077)) (lf 8657838113) (lf 9445872513899808129212)) (node (node (lf 8191210140627843072142) (lf 1116999922857476160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197728441) (lf 122055186694156) (lf 141300197728441) (lf 141300197728441)) (lf 62129454227497) (lf 9482770506747171700960)) (node (node (lf 26941055082509) (lf 7084360455804573614104) (lf 26941055082509) (lf 26941055082509)) (node (lf 630797) (lf 130852219371546) (lf 630797) (lf 630797)) (lf 110621361578709332567638062) (lf 3195205))) (node (node (node (lf 81605370723245044522893318) (lf 1008913529116033048) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1098981675520925844) (lf 8855446057362144362542) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832853147) (lf 127555966140476) (lf 14832853147) (lf 14832853147)) (lf 140754200461544)) (node (node (lf 8043618172539877081226) (lf 1008913530592428078) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 9372081019704308629600) (lf 12953559221) (lf 12953559221)) (lf 8634112179769926238370) (lf 140203773386943)) (node (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 1859779) (lf 90169483231246) (lf 1859779) (lf 1859779)) (lf 136905372803273) (lf 3457297)) (node (node (lf 130304812884133) (lf 9298239963929923944478) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 8707655924293503942688) (lf 13893165199) (lf 13893165199)) (lf 1974385) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 1071961176731410598) (lf 1135030259721961512) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 120960574963860) (lf 8781442902787499622436) (lf 120960574963860) (lf 120960574963860)) (lf 141303419347177)) (node (node (lf 10182836929063844724740) (lf 1080971123556745246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543145) (lf 7822320309438543102010) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 129757942218856) (lf 69825498701911) (lf 69825498701911)) (lf 68727732019261)) (node (node (lf 14832607373) (lf 1135014320561684532) (lf 14832607373) (lf 14832607373)) (node (lf 12953575611) (lf 6051252709085342334988) (lf 12953575611) (lf 12953575611)) (lf 61029808365639) (lf 70926889525345)) (node (node (lf 99517413499043) (lf 1117015862219309152) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012103) (lf 103364025614356) (lf 15638012103) (lf 15638012103)) (lf 110016382146554406048989228) (lf 3424553))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (node (lf 4362477613) (lf 9297996777246626889772) (lf 4362477613) (lf 4362477613)) (node (lf 5839167561) (lf 140749300564016) (lf 5839167561) (lf 5839167561)) (lf 137455329886418)) (node (node (lf 5838725143) (lf 125357412614184) (lf 5838725143) (lf 5838725143)) (node (lf 138001528610971) (lf 9298276011418640646208) (lf 138001528610971) (lf 138001528610971)) (lf 9371954918370892693662) (lf 141304224719085)) (node (node (lf 105014166282383) (lf 900825487919087680) (lf 105014166282383) (lf 105014166282383)) (node (lf 96718788228421268288241712) (lf 127552744914956) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 62129454243941) (lf 141304358904001)) (node (node (lf 15503581351) (lf 1135033563021803622) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 87971265249306) (lf 1794255) (lf 1794255)) (lf 139104127393965) (lf 3359035))) (node (node (node (lf 1638552) (lf 3383707) (lf 1638552) (lf 1638552)) (node (lf 131954281685164) (lf 9298276000423524368428) (lf 131954281685164) (lf 131954281685164)) (node (lf 8120770585) (lf 8781541988576371720240) (lf 8120770585) (lf 8120770585)) (lf 16980549861)) (node (node (lf 10805780629) (lf 1026915282369413164) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 9150548947436481200212) (lf 68723570810925) (lf 68723570810925)) (lf 141302345474209) (lf 70927023726687)) (node (node (lf 53328528793625) (lf 954873085252239432) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288670369) (lf 140746884644876) (lf 106115288670369) (lf 106115288670369)) (lf 66528037642313) (lf 9482761497348356702400)) (node (node (lf 59926672416781) (lf 9150485864056349065240) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 90170691190816) (lf 15906611405) (lf 15906611405)) (lf 140203907735783) (lf 3342661))) (node (node (node (lf 927837191354310794) (lf 1080971123154092056) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 466983) (lf 9298239972726016966702) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 120959567364166) (lf 14698569883) (lf 14698569883)) (lf 140754200363192)) (node (node (lf 14832378011) (lf 1080971124630487086) (lf 14832378011) (lf 14832378011)) (node (lf 16980123837) (lf 9150666050922397696102) (lf 16980123837) (lf 16980123837)) (lf 7315693605) (lf 1153061708313116862)) (node (node (lf 123708011454617) (lf 1080980471888609364) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459221259950292996) (lf 96766553096206) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 1117024664621449416) (lf 3326229)) (node (node (lf 1062952877965025444) (lf 1080959575597105192) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1071978770998018190) (lf 122056528871456) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 70926084202601) (lf 3277149)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 1080990361923141672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 8781541981979301953572) (lf 1761367) (lf 1761367)) (lf 1153054011731837160)) (node (node (lf 10182981059645284720644) (lf 1144021518340046878) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639529) (lf 7822320312737077985344) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 140753461313646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 68727329366077)) (node (node (lf 990895282853200012) (lf 954870335869190202) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819325103) (lf 90169349013516) (lf 12819325103) (lf 12819325103)) (lf 128108608643271) (lf 70926621089857)) (node (node (lf 98967590576290) (lf 1144037463741677664) (lf 98967590576290) (lf 98967590576290)) (node (lf 876621) (lf 103364025614356) (lf 876621) (lf 876621)) (lf 132507057873125) (lf 3440943))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 62126769446953) (lf 9298023798844391161900) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 129754989428796) (lf 8120967255) (lf 8120967255)) (lf 8121131093)) (node (node (lf 14429659287) (lf 138551552344104) (lf 14429659287) (lf 14429659287)) (node (lf 137451571470490) (lf 9150539933640156676168) (lf 137451571470490) (lf 137451571470490)) (lf 70925010329693) (lf 141304224653501)) (node (node (lf 105014032031887) (lf 1008911878976176192) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788228420168508112928) (lf 6936768482219049484300) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 66528037642343) (lf 141304224751809)) (node (node (lf 10920724719606218145828) (lf 1135039056821846128) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925315) (lf 7305703371390492999706) (lf 1925315) (lf 1925315)) (lf 9298240007368015970476) (lf 3350935))) (node (node (node (lf 1155211) (lf 3211649) (lf 1155211) (lf 1155211)) (node (lf 11363716799950966136852) (lf 9150422825756193669166) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6376104027) (lf 129754184122416) (lf 6376104027) (lf 6376104027)) (lf 16443547829)) (node (node (lf 828750302635278484) (lf 1116999921515298860) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559227) (lf 9371954912317672259668) (lf 12953559227) (lf 12953559227)) (lf 140752589668512) (lf 14093889002892771967038)) (node (node (lf 6509830169) (lf 1035937878545055816) (lf 6509830169) (lf 6509830169)) (node (lf 7121298999747529801888) (lf 81373390077966) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136904835916005) (lf 3547567)) (node (node (lf 59927477723149) (lf 9298113859841822457880) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 1310752) (lf 6375989319) (lf 6375989319)) (lf 140203773485231) (lf 3260743))) (node (node (node (lf 3288604687) (lf 107212987236382) (lf 3288604687) (lf 3288604687)) (node (lf 1564857) (lf 9297996781644673400884) (lf 1564857) (lf 1564857)) (node (lf 105181121531399715726983244) (lf 130855172161606) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 8523833403)) (node (node (lf 12684845197) (lf 878304193998700596) (lf 12684845197) (lf 12684845197)) (node (lf 16980091053) (lf 9372081032898448162936) (lf 16980091053) (lf 16980091053)) (lf 130307497681061) (lf 70927023841393)) (node (node (lf 15235063971) (lf 1008923977362178134) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 127552879132686) (lf 56630687899719) (lf 56630687899719)) (lf 15906726115) (lf 3244315)) (node (node (lf 8707709976289488437388) (lf 1008911876090232872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 140748226822176) (lf 14698602707) (lf 14698602707)) (lf 70926084186161) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 1144052852273938472) (lf 3288719405) (lf 3288719405)) (node (lf 118211661586583) (lf 129753378816036) (lf 118211661586583) (lf 118211661586583)) (lf 1007733)) (node (node (lf 12147957909) (lf 107214866432040) (lf 12147957909) (lf 12147957909)) (node (lf 16711622837) (lf 8855446067257749012544) (lf 16711622837) (lf 16711622837)) (lf 140202833862815) (lf 114852675792889672121417788)) (node (node (lf 18144022454287) (lf 1026927929907249210) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 90169349013516) (lf 17114325167) (lf 17114325167)) (lf 131407143526599) (lf 141304359002361)) (node (node (lf 125356406571173) (lf 1117018061242564708) (lf 125356406571173) (lf 125356406571173)) (node (lf 876635) (lf 127553281785876) (lf 876635) (lf 876635)) (lf 132507057823949) (lf 3473717))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849709) (lf 8412724198492798189612) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885273) (lf 1818718) (lf 8120885273) (lf 8120885273)) (lf 8389566517)) (node (node (lf 14429708439) (lf 878300894926897196) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 9150593976835685220424) (lf 35738222026797) (lf 35738222026797)) (lf 70925010329633) (lf 139104127525053)) (node (node (lf 7010483411371519295630) (lf 1035935129564659776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744817) (lf 8560136003903971360780) (lf 141300197744817) (lf 141300197744817)) (lf 66527500754985) (lf 141303956250849)) (node (node (lf 10920940896786848227366) (lf 1135043458626453624) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8634058124478226382986) (lf 120956614574106) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 69826572574823) (lf 3473729))) (node (node (node (lf 9887797121270128132100) (lf 878307490654584856) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915996881045) (lf 8855301942174068244526) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357961242) (lf 8781695110963702595632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034793)) (node (node (lf 10671579283) (lf 878304193596047406) (lf 10671579283) (lf 10671579283)) (node (lf 12685107373) (lf 9298240000213807661152) (lf 12685107373) (lf 12685107373)) (lf 15369789603) (lf 141304358985919)) (node (node (lf 12953329823) (lf 1117002671837872200) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 6051252710184853962766) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136904835915977) (lf 3260685)) (node (node (lf 103915728511117) (lf 7084360459103108497438) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989263) (lf 130852622024736) (lf 6375989263) (lf 6375989263)) (lf 8855513644349823500462) (lf 3342667))) (node (node (node (lf 10134659219) (lf 837756401438113822) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 9298023803242437673012) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441812044) (lf 127558113624156) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 16980598971)) (node (node (lf 12684894357) (lf 963877534721294388) (lf 12684894357) (lf 12684894357)) (node (lf 4362592303) (lf 8707502790911056789516) (lf 4362592303) (lf 4362592303)) (lf 134706081079461) (lf 70927023808609)) (node (node (lf 55528894275619) (lf 1117010368419266646) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023060679) (lf 84672327663636) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 3211553)) (node (node (lf 97318524477583) (lf 954873077803057192) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 108862657576996) (lf 1744981) (lf 1744981)) (lf 13577380161132323209264) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 1117010363385823272) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 96768029491236) (lf 121510330785941) (lf 121510330785941)) (lf 141303419363561)) (node (node (lf 945840594210685075) (lf 1008913529518686238) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3825639465) (lf 8265006138411358617658) (lf 3825639465) (lf 3825639465)) (node (lf 16980353237) (lf 129757271130206) (lf 16980353237) (lf 16980353237)) (lf 9372081034554964132026)) (node (node (lf 12684796045) (lf 1080962875944468532) (lf 12684796045) (lf 12684796045)) (node (lf 8523341883) (lf 6051225687487578062860) (lf 8523341883) (lf 8523341883)) (lf 1099008067021611172) (lf 70926889590897)) (node (node (lf 88255274378863047984037892) (lf 1035951072684589152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 598087) (lf 90169885884436) (lf 598087) (lf 598087)) (lf 68726792429613) (lf 3309861))) (node (node (node (lf 106501) (lf 3539313) (lf 106501) (lf 106501)) (node (lf 7583703087) (lf 7084360466799689891884) (lf 7583703087) (lf 7583703087)) (node (lf 122060220711062) (lf 1441840) (lf 122060220711062) (lf 122060220711062)) (lf 2056419)) (node (node (lf 1237015) (lf 123154631229480) (lf 1237015) (lf 1237015)) (node (lf 1414197357364871227) (lf 9150666030031676768320) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 8265145767599913156766) (lf 139105067180253)) (node (node (lf 122606352326811) (lf 1116999922454822970) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862567457) (lf 103363488743436) (lf 70922862567457) (lf 70922862567457)) (lf 1071984270166769830) (lf 141304358969569)) (node (node (lf 11745419427) (lf 1144039662764933220) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 8707854076080038838292) (lf 1925325) (lf 1925325)) (lf 139104127590605) (lf 3424567))) (node (node (node (lf 13423018118) (lf 3416479) (lf 13423018118) (lf 13423018118)) (node (lf 131953275027628) (lf 9371954890327439704108) (lf 131953275027628) (lf 131953275027628)) (node (lf 8120967241) (lf 8707709976285125509168) (lf 8120967241) (lf 8120967241)) (lf 16712114405)) (node (node (lf 88520954929301) (lf 963877534184423468) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221977645) (lf 9150620998433449492552) (lf 35738221977645) (lf 35738221977645)) (lf 141302345490653) (lf 9335178535360133824700)) (node (node (lf 1318945) (lf 1135012668542779456) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 127552744914956) (lf 106115557105825) (lf 106115557105825)) (lf 66527500738633) (lf 9482770506747171700928)) (node (node (lf 59926672416805) (lf 8265006119719660945432) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315628109) (lf 140747824168986) (lf 7315628109) (lf 7315628109)) (lf 132507192090855) (lf 3227973))) (node (node (node (lf 783713206178758790) (lf 1026904287253135384) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098979476296204436) (lf 9150593962542034059310) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967070931) (lf 129754989428796) (lf 14967070931) (lf 14967070931)) (lf 1153058410180968632)) (node (node (lf 10805797013) (lf 1026916381881040942) (lf 10805797013) (lf 10805797013)) (node (lf 139101174472885) (lf 8855473108646722584676) (lf 139101174472885) (lf 139101174472885)) (lf 1876069) (lf 1153061709118554334)) (node (node (lf 12953329817) (lf 1026937272601968724) (lf 12953329817) (lf 12953329817)) (node (lf 6778691657) (lf 96766553096206) (lf 6778691657) (lf 6778691657)) (lf 1117024664621465828) (lf 3178773)) (node (node (lf 130303739076749) (lf 1008900880973791272) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 103364830920736) (lf 16040845519) (lf 16040845519)) (lf 62129856946281) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1071953480082833550) (lf 1035953265466703912) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134154714497172) (lf 103365099356196) (lf 134154714497172) (lf 134154714497172)) (lf 132507057856689)) (node (node (lf 10182981044251920580612) (lf 1116999920575774750) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362543129) (lf 8265096210403906191418) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 130857453863016) (lf 53332690001951) (lf 53332690001951)) (lf 70926889492573)) (node (node (lf 846764701211852940) (lf 1144021519816441908) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12953575599) (lf 87970325725196) (lf 12953575599) (lf 12953575599)) (lf 13208364209916567371814) (lf 70926889525313)) (node (node (lf 125905692565667) (lf 1117015865977405536) (lf 125905692565667) (lf 125905692565667)) (node (lf 15570903238) (lf 1212436) (lf 15570903238) (lf 15570903238)) (lf 110016824881924623630434348) (lf 3457321))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885333) (lf 108864268189756) (lf 8120885333) (lf 8120885333)) (lf 2007157)) (node (node (lf 10268893331) (lf 126456924258344) (lf 10268893331) (lf 10268893331)) (node (lf 104466222637210) (lf 9372062987713613070400) (lf 104466222637210) (lf 104466222637210)) (lf 9371950412022486253726) (lf 141304224719069)) (node (node (lf 122606352326799) (lf 900827140743299136) (lf 122606352326799) (lf 122606352326799)) (node (lf 96718788228421268288241696) (lf 129751768203276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 66527500755045) (lf 141304358772929)) (node (node (lf 15503515783) (lf 1144040762276560998) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 6493992588950267789338) (lf 1925327) (lf 1925327)) (lf 9298240007368016167116) (lf 3440955))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 12691792315561036808216) (lf 120958090969136) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 16980549845)) (node (node (lf 101715631349909) (lf 1026927928967725100) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900736126696718380) (lf 8855446078252865290324) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 140752589668572) (lf 14093889002893577404510)) (node (node (lf 4362346527) (lf 963880284506996808) (lf 4362346527) (lf 4362346527)) (node (lf 141300197695665) (lf 8781695091172493295628) (lf 141300197695665) (lf 141300197695665)) (lf 66528037642281) (lf 3162371)) (node (node (lf 33538124849165) (lf 7896161310237346398232) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738445) (lf 8560027928508030550048) (lf 14832738445) (lf 14832738445)) (lf 132507192058031) (lf 3162439))) (node (node (node (lf 7600842271574514024582) (lf 1116999920173121560) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 516135) (lf 9372026949020989390894) (lf 516135) (lf 516135)) (node (lf 16846119067) (lf 122059079008326) (lf 16846119067) (lf 16846119067)) (lf 2056315)) (node (node (lf 10403094669) (lf 1116999921649516590) (lf 10403094669) (lf 10403094669)) (node (lf 12685058221) (lf 9298276037806919712880) (lf 12685058221) (lf 12685058221)) (lf 107598678076773038304280612) (lf 1148555359906676926)) (node (node (lf 1008911880453079192) (lf 1117009268907638868) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221260487163908) (lf 108861181181966) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 1925227) (lf 3490073)) (node (node (lf 1062946280693858444) (lf 1008908577555300392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 127554087092256) (lf 5839167571) (lf 5839167571)) (lf 70926084202545) (lf 3293533)))) (node (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 1117019159478976552) (lf 1450033) (lf 1450033)) (node (lf 5839151175) (lf 120957285662756) (lf 5839151175) (lf 5839151175)) (lf 1153054011731837104)) (node (node (lf 10268876947) (lf 107213926793256) (lf 10268876947) (lf 10268876947)) (node (lf 8120639513) (lf 8265096213702441074752) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 9445777921807710224476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 68726792364093)) (node (node (lf 990895282450497676) (lf 963877535123947578) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819325087) (lf 6493992581253686394892) (lf 12819325087) (lf 12819325087)) (lf 131407277777095) (lf 70926620958785)) (node (node (lf 125355869642914) (lf 1035953271707844708) (lf 125355869642914) (lf 125355869642914)) (node (lf 745551) (lf 108861583835156) (lf 745551) (lf 745551)) (lf 139104127639781) (lf 3375413))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 7583703081) (lf 9371810775139363586092) (lf 7583703081) (lf 7583703081)) (node (lf 6510272537) (lf 140750105870396) (lf 6510272537) (lf 6510272537)) (lf 8121131061)) (node (node (lf 10671546515) (lf 139651063988264) (lf 10671546515) (lf 10671546515)) (node (lf 137451705688218) (lf 9298113886230101524552) (lf 137451705688218) (lf 137451705688218)) (lf 53332690051105) (lf 139104664527069)) (node (node (lf 122606218076303) (lf 1008913531800387648) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115691421873) (lf 96766418878476) (lf 106115691421873) (lf 106115691421873)) (lf 62129454243913) (lf 141304224686305)) (node (node (lf 89464347826477860678582308) (lf 1135039060579942512) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925339) (lf 96767358402586) (lf 1925339) (lf 1925339)) (lf 9298226494919463764140) (lf 3375425))) (node (node (node (lf 1171595) (lf 107212584583192) (lf 1171595) (lf 1171595)) (node (lf 11363716797751741415444) (lf 7822284274044454305838) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8255152219) (lf 130853695766576) (lf 8255152219) (lf 8255152219)) (lf 16443416757)) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 9298239993616737894484) (lf 139101174472891) (lf 139101174472891)) (lf 140752589652128) (lf 14093884496544365527102)) (node (node (lf 6510092321) (lf 1080973871060746312) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933595545776) (lf 81373390077966) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 128108608659657) (lf 3383707)) (node (node (lf 103915728511141) (lf 8265105198911463276568) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 120957017227296) (lf 7449731143) (lf 7449731143)) (lf 140203773452463) (lf 3162443))) (node (node (node (lf 3288604685) (lf 878296495940796446) (lf 3288604685) (lf 3288604685)) (node (lf 1515687) (lf 7822284277342989189172) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669900) (lf 140750776959046) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 17114833147)) (node (node (lf 14832328845) (lf 878307492533633076) (lf 14832328845) (lf 14832328845)) (node (lf 9298023808194401697964) (lf 6051171644292049518604) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 134706081112293) (lf 70927023841377)) (node (node (lf 15235080355) (lf 1026938375871692886) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 129751902421006) (lf 56630687948871) (lf 56630687948871)) (lf 16846266603) (lf 3326235)) (node (node (lf 1433647) (lf 1080969471201902632) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8707908125872637149216) (lf 14430134419) (lf 14430134419)) (lf 70926084153393) (lf 3244383)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 35737416622121) (lf 7084333445201925619756) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 130852890460196) (lf 122609976533143) (lf 122609976533143)) (lf 1666398940121808978)) (node (node (lf 14295441557) (lf 107215269134376) (lf 14295441557) (lf 14295441557)) (node (lf 12953526425) (lf 9150593972437638709312) (lf 12953526425) (lf 12953526425)) (lf 140202699612375) (lf 114852675792886373586534460)) (node (node (lf 52229017165851) (lf 1035935129162006586) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 8117306059743079727116) (lf 17114325151) (lf 17114325151)) (lf 131407143297191) (lf 141304359002353)) (node (node (lf 1368103) (lf 1117018065000661092) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063703050) (lf 129752305074196) (lf 12175328519692063703050) (lf 12175328519692063703050)) (lf 132507057823917) (lf 3506485))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607919) (lf 8486511174787770613804) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967253) (lf 1900648) (lf 8120967253) (lf 8120967253)) (lf 7852564565)) (node (node (lf 7895918115861830975622) (lf 878304193461829676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 8486529204579442917448) (lf 68723839311931) (lf 68723839311931)) (lf 8657838173) (lf 9445872513900345131228)) (node (node (lf 8191075032088930599054) (lf 1080969473014235200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744801) (lf 108861046964236) (lf 141300197744801) (lf 141300197744801)) (lf 57731273269289) (lf 141303956250817)) (node (node (lf 10920940896786848227364) (lf 1144050657881211000) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679437) (lf 122056126218266) (lf 1679437) (lf 1679437)) (lf 62129856897071) (lf 3522881))) (node (node (node (lf 112161729912970) (lf 900827138058944536) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702859460773) (lf 7822320302841473335342) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 108864268189756) (lf 14967087323) (lf 14967087323)) (lf 13872528070710125199416)) (node (node (lf 12550660251) (lf 878307492130979886) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021037) (lf 9372026976508780085344) (lf 139100906021037) (lf 139100906021037)) (lf 15772475619) (lf 141304358887647)) (node (node (lf 15100813471) (lf 1135017070347386952) (lf 15100813471) (lf 15100813471)) (node (lf 9445602263833815416992) (lf 87970459942926) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136905372803301) (lf 3293453)) (node (node (lf 130304812916909) (lf 7084387480700872769566) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 96767761055776) (lf 7449731087) (lf 7449731087)) (lf 9372026984762365821102) (lf 3211609))) (node (node (node (lf 10403094675) (lf 878307491057238046) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 7822320306140008218676) (lf 1368215) (lf 1368215)) (node (lf 14832853205) (lf 129757136912476) (lf 14832853205) (lf 14832853205)) (lf 17114816747)) (node (node (lf 14832378005) (lf 1008913530995081268) (lf 14832378005) (lf 14832378005)) (node (lf 4362592287) (lf 6051198665889813790732) (lf 4362592287) (lf 4362592287)) (lf 1099008067021611234) (lf 70927023808577)) (node (node (lf 29140078370853) (lf 1135024766928781398) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 6936696429023057936404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129722712165) (lf 3277089)) (node (node (lf 131403519221927) (lf 963886874261880872) (lf 131403519221927) (lf 131403519221927)) (node (lf 761941) (lf 1343524) (lf 761941) (lf 761941)) (lf 13577380161132188991536) (lf 3375461))))) (node (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 131404458745999) (lf 1080987063388209192) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206549) (lf 8117360116132747804708) (lf 134705007206549) (lf 134705007206549)) (lf 132507192074417)) (node (node (lf 1220629) (lf 1026907585788018718) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 8855301948771138011194) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344076) (lf 130856782774366) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2072701)) (node (node (lf 14832279693) (lf 1080971125033140276) (lf 14832279693) (lf 14832279693)) (node (lf 8523341871) (lf 84671790792716) (lf 8523341871) (lf 8523341871)) (lf 1892455) (lf 70926889590881)) (node (node (lf 88255274414894044026257412) (lf 1080987065200279648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028807) (lf 8707601874500905631764) (lf 7047028807) (lf 7047028807)) (lf 110016824881924623630630988) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 9297969755648862617644) (lf 35737416605737) (lf 35737416605737)) (node (lf 999917328870719638) (lf 120958090969136) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056403)) (node (node (lf 2080579607) (lf 123158389325864) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751533025091610) (lf 9298239982621621616704) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9371954918371161194654) (lf 139105067180221)) (node (node (lf 88521357582479) (lf 1135014320964337722) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862469153) (lf 108861046964236) (lf 70922862469153) (lf 70922862469153)) (lf 1071983720075411622) (lf 141304358969537)) (node (node (lf 15503515811) (lf 1080990367493259366) (lf 15503515811) (lf 15503515811)) (node (lf 1679499) (lf 9445777882225291624468) (lf 1679499) (lf 1679499)) (lf 139104127590573) (lf 3473719))) (node (node (node (lf 1638534) (lf 3539325) (lf 1638534) (lf 1638534)) (node (lf 1080969475564880044) (lf 9150666019036560490540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510157849) (lf 108863462883376) (lf 6510157849) (lf 6510157849)) (lf 16712114389)) (node (node (lf 10268893333) (lf 1008900883859898412) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 9150666034429723279432) (lf 68723839311925) (lf 68723839311925)) (lf 123710025212065) (lf 9445872510601273245884)) (node (node (lf 2214846489) (lf 1135014321366990912) (lf 2214846489) (lf 2214846489)) (node (lf 141300197728433) (lf 129751768203276) (lf 141300197728433) (lf 141300197728433)) (lf 66527500738601) (lf 9482770506746634698944)) (node (node (lf 33538393350157) (lf 7896107267041817853976) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241755149) (lf 90170691190816) (lf 6241755149) (lf 6241755149)) (lf 140203907735787) (lf 3260741))) (node (node (node (lf 927828394254614662) (lf 1026927927625547800) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319459988) (lf 8855473078959908634670) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16846151899) (lf 130854501072956) (lf 16846151899) (lf 16846151899)) (lf 140754200461496)) (node (node (lf 10805797005) (lf 1026927929101942830) (lf 10805797005) (lf 10805797005)) (node (lf 12953559213) (lf 9150621013826612281444) (lf 12953559213) (lf 12953559213)) (lf 7315726437) (lf 1153061709118554302)) (node (node (lf 15100813465) (lf 1026937276360065108) (lf 15100813465) (lf 15100813465)) (node (lf 1459221260487196744) (lf 1163278) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 1080992019110461640) (lf 3227925)) (node (node (lf 130304812884109) (lf 864786790262095912) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 108862389141536) (lf 14966972559) (lf 14966972559)) (lf 70926084202605) (lf 3195229)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 1071961176731410574) (lf 1080989262411497512) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1098999269653364884) (lf 8707709969688055742500) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303419347121)) (node (node (lf 10182981059645284720658) (lf 1135014319085289502) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 8120705081) (lf 8855446063959214129210) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 140753058660456) (lf 69825498701855) (lf 69825498701855)) (lf 70926889492541)) (node (node (lf 990879889287708812) (lf 878307492936286266) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953575583) (lf 6493974566855176880140) (lf 12953575583) (lf 12953575583)) (lf 13208337187768711561254) (lf 70926889394241)) (node (node (lf 125906229436579) (lf 1135030260728823904) (lf 125906229436579) (lf 125906229436579)) (node (lf 647245) (lf 96766955749396) (lf 647245) (lf 647245)) (lf 110016824868412175078228012) (lf 3522857))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 8855301941074556616748) (lf 7583703085) (lf 7583703085)) (node (lf 5839167513) (lf 1540156) (lf 5839167513) (lf 5839167513)) (lf 8389599349)) (node (node (lf 10671562903) (lf 131954482479144) (lf 10671562903) (lf 10671562903)) (node (lf 137451705696443) (lf 9372081002112122585152) (lf 137451705696443) (lf 137451705696443)) (lf 1843297) (lf 141304224719037)) (node (node (lf 122608365609119) (lf 954870336271843392) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268288176160) (lf 130851279847436) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 57731273498697) (lf 141304224751857)) (node (node (lf 1035923583015338118) (lf 1117024658312331376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695883) (lf 90170288537626) (lf 1695883) (lf 1695883)) (lf 9298240007368016167084) (lf 3309885))) (node (node (node (lf 122891) (lf 3473791) (lf 122891) (lf 122891)) (node (lf 33538661720085) (lf 9372080991117006307372) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900407449651839000) (lf 122057602613296) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 16980549813)) (node (node (lf 12416393365) (lf 1035935128222482476) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 9150593983432754987092) (lf 106115557187765) (lf 106115557187765)) (lf 123709958095008) (lf 14093889002893577404478)) (node (node (lf 6509830175) (lf 1008916280780783688) (lf 6509830175) (lf 6509830175)) (node (lf 141300197695649) (lf 9445777877827245113356) (lf 141300197695649) (lf 141300197695649)) (lf 108807751488355205353373736) (lf 3318163)) (node (node (lf 59927477723173) (lf 8265096191712208519192) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480269) (lf 8707601881097975398432) (lf 15906480269) (lf 15906480269)) (lf 140203907735759) (lf 3211591))) (node (node (node (lf 2214715405) (lf 1135014318682636312) (lf 2214715405) (lf 2214715405)) (node (lf 319511) (lf 7084387492795500675124) (lf 319511) (lf 319511)) (node (lf 9224371956933029675162) (lf 127556637229126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523849851)) (node (node (lf 12684845205) (lf 1135014320159031342) (lf 12684845205) (lf 12684845205)) (node (lf 139100905971885) (lf 9372063014101892137072) (lf 139100905971885) (lf 139100905971885)) (lf 130307766132963) (lf 2105473)) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 1459221260487196676) (lf 120955809267726) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 7449976939) (lf 3162395)) (node (node (lf 1062952877965025420) (lf 954868679756480552) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430150867) (lf 129753110380576) (lf 14430150867) (lf 14430150867)) (lf 70926084186217) (lf 3342685)))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 26941189365801) (lf 1117024657037197352) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 122056797306916) (lf 6376054855) (lf 6376054855)) (lf 1153054011731804336)) (node (node (lf 99516071190675) (lf 107214061027368) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 8855392024062220468288) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 8781713156148537688168) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658419772)) (node (node (lf 990895282853150860) (lf 1008913531397734458) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 17114325179) (lf 6936714439023520940044) (lf 17114325179) (lf 17114325179)) (lf 131407277777063) (lf 70926084087873)) (node (node (lf 125356406513826) (lf 1080989264223535204) (lf 125356406513826) (lf 125356406513826)) (node (lf 876623) (lf 120956211920916) (lf 876623) (lf 876623)) (lf 130307900350637) (lf 3391797))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 7583834161) (lf 7822320301741961707564) (lf 7583834161) (lf 7583834161)) (node (lf 8120885321) (lf 1622086) (lf 8120885321) (lf 8120885321)) (lf 8389566565)) (node (node (lf 14429642899) (lf 878297596391964716) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8265105225299742343240) (lf 1548349) (lf 1548349)) (lf 8657838175) (lf 139104664527037)) (node (node (lf 122606218043535) (lf 1026926277485690944) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691421857) (lf 8707655913298387664908) (lf 106115691421857) (lf 106115691421857)) (lf 62129454243881) (lf 141304224686273)) (node (node (lf 10920940892388331929636) (lf 1144046259834699888) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794187) (lf 8707655920994969059354) (lf 1794187) (lf 1794187)) (lf 9298240007367613317292) (lf 3408193))) (node (node (node (lf 1269899) (lf 878297595049787416) (lf 1269899) (lf 1269899)) (node (lf 103916265447589) (lf 7896071250339426730030) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 140749300564016) (lf 6241869851) (lf 6241869851)) (lf 9298276040562678857908)) (node (node (lf 10404368998033136959498) (lf 1144021519279570988) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685107381) (lf 9150593984532266614870) (lf 12685107381) (lf 12685107381)) (lf 6913040483) (lf 141304358985967)) (node (node (lf 10625756967207516225560) (lf 1080973874818842696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602264933595545760) (lf 6493947546356924235790) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 136905372803303) (lf 3178765)) (node (node (lf 97318390243469) (lf 9150548914451132366872) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 122056528871456) (lf 5302181903) (lf 5302181903)) (lf 9372026984762366017742) (lf 3195211))) (node (node (node (lf 149536802865164) (lf 878297595452440606) (lf 149536802865164) (lf 149536802865164)) (node (lf 1515671) (lf 8265006135112823734324) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861196) (lf 8781713137456840015942) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 16980599019)) (node (node (lf 14832607387) (lf 900827139937992756) (lf 14832607387) (lf 14832607387)) (node (lf 1564735) (lf 78074720927756) (lf 1564735) (lf 1564735)) (lf 130307766132901) (lf 70927023841345)) (node (node (lf 124255955353763) (lf 1035945575126450262) (lf 124255955353763) (lf 124255955353763)) (node (lf 12027664488512367419398) (lf 130851414065166) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16040943843) (lf 3440927)) (node (node (lf 61026184060943) (lf 1116998268757737512) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698569875) (lf 96768029491236) (lf 14698569875) (lf 14698569875)) (lf 111225898279995991999184944) (lf 3277151)))) (node (node (node (node (lf 873787397950750854) (lf 3441009) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3288719401) (lf 8264925065921484406828) (lf 3288719401) (lf 3288719401)) (node (lf 122060220809414) (lf 140748495257636) (lf 122060220809414) (lf 122060220809414)) (lf 2056437)) (node (node (lf 117110136316053) (lf 109964249595944) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711688377) (lf 9298167925027583557696) (lf 16711688377) (lf 16711688377)) (lf 122610245099679) (lf 141304224768237)) (node (node (lf 52228882915343) (lf 1080966174479351866) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 8191093036038052151308) (lf 1581121) (lf 1581121)) (lf 1071984270166999238) (lf 141304359002337)) (node (node (lf 3154452519) (lf 1135032459752079460) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 130851816718356) (lf 1695949) (lf 1695949)) (lf 139104396091597) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 8855446056262632734764) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510256153) (lf 1933420) (lf 6510256153) (lf 6510256153)) (lf 7852564533)) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 8855464086054305038408) (lf 33539064504365) (lf 33539064504365)) (lf 6510321697) (lf 9445872513900345131196)) (node (node (lf 8191210140627843104918) (lf 1080971125838446656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 8560181039900245147660) (lf 106115557171377) (lf 106115557171377)) (lf 66528037642341) (lf 141303956119745)) (node (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 761933) (lf 127553684439066) (lf 761933) (lf 761933)) (lf 69826572574767) (lf 3547567))) (node (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 846777897163456660) (lf 8855392014166615818286) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832853203) (lf 120958896275516) (lf 14832853203) (lf 14832853203)) (lf 141303956283625)) (node (node (lf 14698143899) (lf 954870335063883822) (lf 14698143899) (lf 14698143899)) (node (lf 16980091067) (lf 9298276029010826690656) (lf 16980091067) (lf 16980091067)) (lf 15504007331) (lf 141304358887615)) (node (node (lf 106113677910169) (lf 1144024269602144328) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 87970459942926) (lf 1630403) (lf 1630403)) (lf 132506789388489) (lf 3326221)) (node (node (lf 130304007577741) (lf 9298023791147809767454) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 8117360113933724549152) (lf 14966972615) (lf 14966972615)) (lf 9372026984762097385646) (lf 3227993))) (node (node (node (lf 14161191059) (lf 900827138461597726) (lf 14161191059) (lf 14161191059)) (node (lf 104465954029718) (lf 8855446060660679245876) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218709) (lf 130856648556636) (lf 139103322218709) (lf 139103322218709)) (lf 17114816731)) (node (node (lf 12684894349) (lf 1026919680415924276) (lf 12684894349) (lf 12684894349)) (node (lf 8523358271) (lf 81373255860236) (lf 8523358271) (lf 8523358271)) (lf 1062977070778040484) (lf 70927023743073)) (node (node (lf 55528357437477) (lf 1144031966183538774) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 87970862596116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727060930661) (lf 3195173)) (node (node (lf 105015240155279) (lf 1008922871206674472) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241820693) (lf 127554355527716) (lf 6241820693) (lf 6241820693)) (lf 132507192107241) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p26467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d45d581071a6a2dfa698cc3707ae204c6988cd690270f4c4094d31986e07241c783970f8a163469883d11ad2046409a8d751b2b01d45944d75962235d45d54d3187aa36a23e2cc3707aa0f5c1e983d10d0e1f141e68d310f8a1a1c61b83d318760f341ea83d11b2a3102698cb7116ee117469847c58f8a30da6d4cda916911f161eb87c519af2be4657c07516bd1f1634383d30f8a204e5a1807517d51f160e483d5042a0f441cc8397072a0e3c6578b491ad2368c08c81350c0a2c245a2838709ce335c4078813107a20bc3b787c501ae000c1b54caf83920f5410a83d11b52368c3028075195e2fb26d4c07517e1368e36e8da29b4f12fc23a4da580220eea6d1c7470e860a7c1a98139040e12a41da85dc9b2b35a409b8d949b4309ec1a94caf87320e5c1c7802519ae32bc02d4d9f8e8e1d0c14f83528ecf20bc3b34d9d8ede20f43e04d9b81a609d41054779907a1de26ccc03119b9365e01880469a6335a436e84871a62128a6cac45d098a1b7424387cb0945364e0968d609b2301540354d8f87a204b46b24d8d832e096413f4d8b98e60f646364d8980f2022a6c3cb3d00e22db26b0c4c91ac1361637184a89b07034402545c98b920eea6c0c6dd0bb935fe32186c49afb19ec1574d7b86c618aa6bcc29d06a535de25984769aeb0e641ca838f101e205c41e87f90ede1d7406b800300b535ce067827e9a6b0e641ca8d349ae3032c022477d90321df26b7c83f0fcd35b666884769ad711742544d6988ba1b7426284a89acf0f446b24d6380a6358a6b2c0551ac700c40334d618dba12a2351c6a30d5e18aa6afc58d1abb12ac3f6433d867a0d3c13f4d5b995e16326accd59190212c46444d59896e12f463c4d57824e04ac13f4d3b83423262255c7f9102d129e25583ab094d33ee05b842099d70c5c67d49b98cde1bcc2df86ce935f026c4c7c29904c525164a2894113721c344d7498b9a76263c675898a8fb71f6c1ce4d55862a0ab26a9c5630f2535460308b649a9f08240d585d69a9b002c4d9c29d008521264d988489a9733f41294d498542330a6a3c17d17ed3516188872b06b5350e2d681ec9123015c02a827704e604ea43dc2f905fe21ec3cf88909a83212c4244d3f80de2cd269ec563008d34ee4c789409a7309ec1ad4d3782d20d6269ac07901ad34ce06b8cb10ead34c605d87cb87de108a3afc75f0f661f2a423c0551a2d1ef63de87bf108d1e6641b87988f57212c3d54d2f8632082216cc05705b227c2696c4ef0c5534ae68582528d7b192c2cc86bc9a3b189c36049878636176a3b6c76d130e26bc38a893c8edb1db468e8711126534763898715130d34363258d0c996f09c465b87868f3f0c5c68e47538ea61e7a694c6750dc9349e02b805302d20b8c0864d25890605a467a4d2385ca0a5c690c64f04c533d602b805319e926ce4258830928b25143848705127925164d987131289347e68981ba8f1b208c3c64d1d80ae1a0415a4d1b8b421b0a68cc7b9106b20dc41a4d178ba20832681c0571a05345633a86be9a271e3441188389a230a5c1314d0f8b4207ba686c5990d7d342e3cb8832931f342c4c787091265342e383871512890506057830f027504f609e827b0281342632786c09a0f193c33a86c09a0b1d4c3de4d0386160ab2680c64519fe09d433248278c920a6c33247558eaa209c30e4cff89b2148a67ec7b70f2f21143cb4cfb8d021ba23d0c7550f4209c267cc7b90f1720dc3c548039096200a67bc6430cc92086411882099eb0bac0894cf38cea18aa678c7b506511db64a0871713151d463a8876c99df1a0431548b9917205fc0be88fe9173232c0c088b899db014c614cbf7185207445914ceb8e1e26e2107c6750dcd08361068279041d33a63b4808c93ef05c40d747698f8e1b1e40c87688d871b1c30f86c293e319ec15949ef8c9a1b12282c1a709be148227fc9f713e210b44f7435d89fe1884282435986ba09cc1ac49f993f227cc37d89f699cf2a8456e871315c12bb65528aed0dee2bba672c72d19c70c44374480d869a0cec13f474f8e9e2032670c05303ca0f3c02e4cdf90261f7641787c48f8709e41aa4793853e19aa2e3c7c3107e1f7224ec1f904e21e4c41b87a486ff0d7c1bf44118b8e0eec1f9849d0cfe108413d86e88817102c3118410940b187c313840893a3075c02e49cf939e27444eb842913b1027e04f840c94070a843354a01854219a24fec9fd140a28242148a0093fb27f4501842d13fd27f6219843d13f9273e4e689d5085a273a4e6c433087a273266ec05500d1336e0d584d90a413366322866299af0f04273858a99ab0a5c1ab4cd38eb6334640c87ea999f0f04275802b06d53336325862a999715c41dd4cc98f921e163fc8784998f11943154cc588d20eea661c6430ccd330614e835a997f211441447cd907a1f3265ec00f008d32ee2f4858a997309c43ca8cb790961e8265ac30d042532b618e867519591d8641e87609967032413f4cb1907a1dba657c8170ff21d723c0c759105e1e02656c49b0e3e1ba2655c095003d32a618b86810561329e1f4806c994b0a740b280d29947175450bc1ab0a4d285650b8aeb0a86285250bc52b0a62285a563c52b0a5e2b1a650c52b09ae13b264fc28303060b141284c9d81661082529c2f905f6294a64dc28305720caa64cc4d70a19) (q (ReplayFast.packedGroup 6 0x1b026dbc39f075a16c26dac067007209fa6d9c6030b6136c630685009b5713942d84da98ae217fc2d84da38c1a0e326c7c3e70951036622b80d8819b180c12285d3049607f465980cc9b17114c23a4cb381a232ca6c2c41d017933ee2298cfa9aeb1f343e04d698cb62b3a3fbc60d09ee16c23e9c4930fee1f4a6b3c64d0d8134ce6998d6081731b7425140b5816a02e400f4d6180f2035a6a9c6510a0534ce6ce8c669a032b1c3e04cfb896211d2662c3e5198932fe3ec87e8994f02fc0464c9f894e010a278c17309e1326e1fe8368990f05c400f40218042016a634c51d13ed2066234881898cf100c1b74bab8dba1d1a563c4570f49274622b807901b127362848378909700dc021476f86721dba422c55f0495210e0658042907f080c66e483d88b2208a066c76f0085031606280cd04fd20de13f81fd049113c6278851109c505ee1f48d90801305ec004482f87c600f4036482d8a2e06ba415c1bf0495145628a837e8b9f0f8c01e80668823173c208482380422eaa40bc3e9102d20661f28d6090030f946c2409f8caa027a3ffc05313a11fee22489cc81b3014406c47f98a5a2b1a06bc05101ad018e02780628f7f0be464d405b809a016a3d9c3e51ad11e3e3df878e8e9b20dc3a647b18f661ec23bac7b30ee91dae3d9876a8eff20fc3bf445b8ff6116a3f8c82310011d8e4118762872f21141cb47e3908a210a3f0c8450ffd1e4642587908f5f1fe43d747df90321f823ecc82f0fbd1f4641787d08f4b20f43d24009907a00223eac83d0fe11876416861c8f4f20ac30e445b8fc6116a1cec7d907391e963ea839c84e31e9c138474d8f4a09c2004c74d0011319602b805502790f461e083d098c71cf46a949b9860e26e2630c3f519f5154e2a98d0081c7015c071438186be0e02032c05500c9317e02a8ca680db015403643f986c20fe262ec63f193d0df61af837c89c70d8c271406780aa019a02ec05300b901a61f4806890f70bf443d47f790321fda5d5c04d00f234cc02d4b938a3a06ba40dc3e10775171623085c48faf034402147cf882e0e741bb87d7107e1f3a3f3c1fb13ed1e8e0fd827e8ef31fe440d476f8696129e01984a68ba70ce41008248894f00d413f43d186d6337c2c5438f8d2a11da035c06b07a20e3c62e8c6507a60f542f98c6118ce31a4253838f00d631942f98c690be2318c1e88c5d07aa319c03483d318c2174c09c813704fe19842f186dd0ede00c462f87790086011c34380cf07062eac5c9476f98ba0f4c63083d518ce1b742628749053a20a22e9c5d30edd1dee138861d197e1e8a034c0550076081403444c3826209fa1c7c38f098630da2e2c45f0c550e566c583d307aa321a1c7cd8f00d635d46d58d6702320e542578bd30b8a0e3c61c45c58b8a30fa1cacd6702320f4403585e31b5236ac10a8da30d0e2f4c61c84bf071f00c41908395071e11dc3f3883f0ef6055c6d7c0bf0085359e2e98d669b5b0a7414b80a29acf36ac6b38135022536ae26283d11b521b7403585e31ad204dc09c80311b32081413f8043053a0a843a44da9986e0f5462047a984e21efc3d44d7f8e8e35fc3a44771907e1dc26d2c0190145364e2b5856909b2149a6bacc430be630fa69ac711188534c61b083ba97cb24d44a486fb12852eae0148395071e100c23c83690fd71fac40c87c6967319fc3744a1b8d2a163250cca1914161bec50d4aa384e6082a54cc0a3022920a60188042902f1b7c10385dc90270c5415844a7825a129a035cc3707ae01ac5b344a780aa019c01c84c90dba364c25384650845201e41b880680d701ac61b83d31ace04b461d481187de18aa3bcc9b30ef11f1606780428ef318143bc406b80d630ba3bcc6610e891dbe5f2807516710e5e414861c80d730fc035839717a51726057831902750e5e0e48397072a0e3c2e2858d102a20643f58c39097e11da2e2c69518710e66007819486eb003c0c9406b80d61de42698c3700d60e642578bd306420dd41eb8b7507a2358c08c8135020e2f043b78b9c86eb30dc1eb8b67186e01ac1cc8779042a0d645e9832108ba0f541e885c91ac6046409a8499079a014c25783d1020e120c3e2868f154e251c54c83bb06ea171455147c597421dbc5e24779986e01ac1cc83d3098a2fac19087c502321314257810717d62e646ba876f9a6a03043b7877902ad1f161e983d716e2174e1e88d628733204c26283988b93324c30a868f09062a9a035cc370b9201ac1eb8b6680d701ac261c3d3187501ae61f839907a20e5c1c781c900d6174c2c6880f102220f441f876f0ef6358c08c81350642041c6d48bc50062010c05f84c302ad174e3478c4280d707241cc83d507a20e5c1c78bf317e21a3c2c6880f107a1dbc5d5845d079a014c254806b00ce174c6d243999b2a0e5c1c78bef17e62c440e4868f0b1a205c3fc875d07320e3c012805a8b9330fc61b83d507ae0f4c1e88397071e07243e2858d101e20f43b78d310b922dc45bb8d690232041c5aa8d3501ea2d622e4c38f072e07242c6880f107a1dbc2e483d307a2041c5cc8d63023234d46bac0f5177917261e68053071e0e5c0e4858d101e20f43b783d507a211746ba86dd1ad2128c09c813700623664102827f00860a8414e84230e920d842e44da99a6a2e326bac3d1020e2e7c6b18119026a34d45e14bab8232) (ReplayFast.packedGroup 6 0x3bde0b38eec854f19c41534ef586361baa779c6f71de319bc3684eef82ca3bb6005804299fb0ca467e82509dd7015410a8221041a2392774c23511513b9e18985dc9dcb0054771cdd5032d3b8611488a89dbf015c16e89f09dbb1ed46a086ce9db7184412547818f02061a76cc6730da12aee3018aba9daf19cc24786d09da319247684e938e9a3a4a76ac30f06ad33e61458cf903693b4e14d82629da30a6c3344ecf821e11c434c4ecd853619241304ecb855a0acc139861f04c13b2632a80a11a213b1e1678d029d8b0c4c1564ebf80ae014c08681671d7e0452761c6bb0b653b060b3848687930f2402d4ebf81360edc1d382990206098c7248655090d3af61af83611ce13aee38d8cc29d730e7c0334eb784fa082a75aca0300853ace17383589d630e34022471986461a4438c46b98d7218aa757c25703253ab60f0805c8bc30ecc2f0425f8532097a755c037008d273601789cc9d5300c40ac80649d4f073402d4ea5806e0dfa26cc4d90a3d3a8e05f84af02d93a8612d81929d3f05c40c94e9d80f6031c0514e9b89f613cc3154e3d874638f274cc28904a9356e34a856f1ab53a5e14881b28f530c0c3d44e958342143e26b850e9d2721343684da989ee0f3c0f28da881af115c06b438f896a114c1e2838e9d230f0c01283689d1f0da43f584729d1b02ec2104e8b89ee0e92744c4690832020c1fc4e878fd21f741b34e858d660e92741c33f049537ce01f8df29d0302bc2524e7f862239ea73ece3f04a9206e1af881a8ef7135c3bd4e7b853a0d5a738c0b30845311600c8196981f37f40214c0387ae39c259bc49b063a1baa56bc4210ff5289e0e98a26957707647234a2b87822d1a514c9c9166d289e0e68c009447288c5198a27057228aa511ca2314520b045124a23857a0b1c511449d834612722c8c0b1015a007a2c4c589072616420c4c1b1049e062255cc6011c8d1eae3af805a854b1eac1524ab786d633240c449d989de17124ebc51b070127565a38c5300e22dd24e5c1d303a2300a4e4c9c9188a073460449c9838e070c60749c783822c82222c3c3168910c62188445138e272421989ca938f10ec21a8aba888b10c455b89c708922ae2218c43113b2275422289d693b3112c2238ad6886310c421b843913b12c5e0e581c503922c5a6f7c3b5074618042d64acb8c6a37ba4e7c835103d1fee4e787fb159610d42178ace95972b2c21f8ad68ff7110c3fd843b159139e601783789cef334423d44958d96125273ac7d50f81356e1e48d5b00b539ce20b8e71805e0dda737c469024a12924e8c9d1012239b616084789ac3115c6b04e6b87fe33ea734c3e91ac91fbe3f584788f631ec43f747758eea1fba733c3690fd611d2732c38d009539661458e5883bf0f3c0ef4e6387d23662730c031107d16de0d08531037116be0c981950aba209a1d2c5af074a16da72fc5cd0356148272ec67519cb125c6724e5b803e069413f4e59837633e667c83308cef19dc33c83ba9caf0c1c3674d91840e04ac6c84515871600dc28a4e5582d20b8c1ab4dc5807a3712729c66f0d9d394638e831b0ba2083a727c2ff065939362e586ea9c970bc44d74e498c9e26ba409c0dd1025391e2b885b29c8b19d43744d7788a635da721c45d07ca0eea720c7a5101e163271fc78d0f3538ee0da8e3b09d938f61da85b09c771f843c440b988260f9405c4e39873a33442394ddf8b6e16c433b8dde9c6f07446194e3583b2092a6c7c351049504b60968d8e9c67139c2f883d09c6315c42ee41918ca60642717c0af10510ac633d82b0830b33240c24e2d9c1638ae09b80669c5300ac275836e832306441304e279ac60c646cc4e2587ce04e46b14e23877e100c6de87eb1b15388634684c108f537be144865c872301e40148def1c2a1d941c88cb101ad387e1e083689c0701e47014e1d8d020c5c3734dbd805236f270dc3e7026a358a6d3c7e30d2d077e0ef805c82670ff46d34131826204cc706c27f019e20a265dc0bb08491fd62b78cba8b8f105c226c3690b8e11323f9c60f0b651f460188e0d10511dc622c811d09261fcc3fa87710fa2035c00283769c17019c7058cdc9c330fe43154e17871a365a70ac4011bde1da41b44e139bc6016a708c08d0ed61fba707c137027209fa706c06719ba033c0638e0b86321e8a6c5c4b51b15382620c83f89c0f063c00f4e0584e604fa701c11d08b2035a700c3e900cd27361ea89cc898704cc2614dff862e1a041574dfd801e065a6fdc7a11bf31e1c0dd4df788360fe26f5c35f1bd537be2008dee9beb031c13f4df3808209fa6f8c079011937be060808c9bdb15bc2de858a998b015c662451587c214526f5c571103537a6363875a8ee71d9c3b94009801202426eac6491ba9208e08f88229bcf04b41f38d64907f0fa441f4de58b32169c1254de38ebe0daa6f0c5751bbf15cc3154ddd8326065427d82629bb71f443f4474f8e9e153a6ecc41706ed375e2e2862b0aea0eea6e8c05507d217fc2b884f71ba1375614d86669ba700640ca4dd189e2372a6e7c46b0c55373640287e109d9372e1e585ad1a631ad435285c51a6218aa6e4c3131af936ce2b881d91b6536f61df8dbc9b8f0fa46b14dc587c633726e1c40106d137061e58dbf8d6216b26dec40306d103360ec80cc9b770c5c34086ec9a5b13d46964db98e36))) (q (q (ReplayFast.packedGroup 6 0x382a6ecc0af01a5372612d819a830b00ac0c24d5b83a6356a0c4c027031134ce0148d329b2300a470a4d8587a61dc2563c051158d221e31b888685b31c2416c482388b2208a62bc1d918ad2c961e08b24944f0efc5134919851224626bdccd91dc90cb6382832c9aa30f5c73949cb8396272a6a7c60d1c69353614b8e54807f00fc6c247f783b21fda633c02918cd079e1e781e6926f0c3c49b48918a5622423dbc2890f6d34ee17f8ef29a6b0f5c73c4d27860a3b62692c5311d29342e31a8e9893af0f844eb4a2b878628aa681c3c11c5133ee1f48d9080430f1c0104819824a206267ac5311a7533b61718ec884c30b9413047cb8c9e392a2bbc0b30f9513c62bb84f0995b0eb42d94c8787963b0a632c3450495315e1e5860d09ee066c6d9819502e205cc1d286b118ca003c62b4c658716149c6ea856498af01246a4856a84230c341084c0d8c46199a5fcc45309252f661fe83851d212df632984fc930f261c2eb4b69808e00d45aeccb30095079e0f3805c964b10047144b0d8632082a57ac2a10ccd04ce1df8132944f0ff467d49a3812e007a23bc45308ed267e1b08d7a90831d54420499b83ca16d24cbc6470cc526062ed85d9063a15e44b2c49b0dd106160c2836a926f057c73d45df85ba37222ecc5df075a176248cc7b71a162b2a47fc35f0082321a472c3d31bb1232e05980d2917318dc338857f0d2d22a604d8ebe9123068c2de8c98910f0b242c2869690f718c42a3886585261972423c5b90d9d1e7e1828ed687730ee41d780551a9e0832196c62f0a9a1972177c19f0369094e31d825285b30a3c31782bd0ce20cb43de86968283050416c8847126e0bbc43d860110c90bbe177879f1335211e177899b02820ee41d385c90b5a1cf442342ef82820bbc1dc83a7112216b44cf82d9184a22e449b80551a9a221c300820d11ca087c454488780aa0d54188830f061a268c44388e50de201845b448b99172246415e8c2e9173340c77c893704422392448c2d9028221ec2d08f0090f7265c7748c2485df0b640a083b9074e0bbc43d899b112222e44cb85ad1dd20ba462b8713126d22e644885a1133e0b9c49b870918ae08c4454489187720e9c35985ad0c022194173893690f70b640a083b9074e1e7c35985ad0e7a180449b88659dd630923cfc14107720e9c3cf85ad108f002c0218a27008d1e7e005879e85df05041dc83a7001616d435982ef13361e7e6a4804285df232c77082d902820ee41d385b50d66315c2d882ef05d624da177cee100aa1c5437e89811346211c65688e51aa2221a16cc14107720e9c10a88a905de16c42da860f0c1a1e7c15b86bb0d6e198c4cd829305d624dc1208e5113460bfc37e832b0f721ed43cc8d4110ca0b6448c8ed9091213346ac898090cb0a4c47f88b90f6f18d4128479f802a065446588a900ae27c448c879f126e098447f88b9057e30323cfc05713e2246446582bb185d0bbe0a083b9074e015c0ee81d905de16b44cf823f126e30bc15e82c712323b2c47f42ef8282168417789370b92266c692879f0d620d4467a4261852e09823cfc9971a6a2602130c64f04c11726399829f19850bbe0a081dd03b23b7c48c8c2f057223fc3278ecd04ce39244cd80a110ca110c4b242a5890613520e8c06116b9051e5fc8e3716490506152805700a605040a3893703a2221c43d85c905da0bbc043810c85df05040a3893705de267c0a688a9051608c402981f102f21edc48c879f1df2268c47286f7033e0cc43dc878b03651ede0a68eed057a026c5be42ef85de392477645c9854a05040a3893703a2221c0a6887b11520a2c1188053002a23fc0cb8eed03e20adc19487b90f6e1e643f182db0b92268c44882530c6a18ec4cd899f05423aea448c9370016011c44886ef05e6267c3868709132e266c513c5631405224604382f312320adc47f805700a6267c31d86711d9d172616d8919056e015c029867305e6267c31d86f704a61a640438471021d0746152805700aa074448c8315027602bc77641d180a60a940a08015028e24dc0e8819703e20adc47f8c6509122244454828b0462015c02a82f91dda02bc2e4813b01a6239418e8087033e268c51387bf0dde1bf437b899b1a92267a513c7b90f6a1e643c58d4104a606ec76c86350a521bbc335899a83a3224477680af0136034a0a3c8a900ae014c00a805503a205e40cb82e11d8e07bc48c8215047223940cf8301028e221c187813b014a02bc4328291196e3a5a0a3c06115ea051c0a78a2710c92bd602a8b5c83a3014c17381f0828322a402b801500aa06547768bd903a2050444341d180ae014c02a81d11dde2c2c57a811b1609074646588b903a22c340a78a279302026c69341d1944e07441718c3297b3232c7708015032a33b4776893704823bdc2e48887029a2c340e88bd8961b014c58645c980ae01542e44ef7802a06547828eef80aa2f1c5b0c06f16c10a9677789371dfa3c0c77b8981002a002c15281d50086065c06880cb04c6195478342a5842a3c0c77789371dee260402981f1056e0bb417982db11fe267c48c870f05f219c415287be9e07232c7818f05187e3c260e88bfc9e0f2594324843d13353c160298b289e0700540ca4f0191963b846124eff82ca010a77ec8a904623092152c2a50f693bee2df87010ce6395a77cc0571d89) (ReplayFast.packedGroup 6 0x94646856f07a213946ad8c2f03aa066c081825b18f63bac5cd4d5b804a0f0c6ad8c7b01fa3bf45cd4f5f9d5e3d327aecf09004a0f0c79e8e129eb720ac1a880250786092c0df8f59987a3d5e2738e129eab00dc1c64c6983fa31a2415c82b1ea73aac1c28c369ea311b40714f49870a2db2415c61106a220ac7a880fd004a0f0c7898f489afb35f46ff87469ea318441a8882b1e8f3d1c61c4eab87163aaa7a7c02507861eac5ec4f4d9966327a7a5c1d504953d1e01283c31e8d3d263d58e1e9e8f016c3ac87dd07fa387a7a2c3fd18713d0e012848707f63be2035c06b1849378e02d84e51bc501ae0358c3e9e83379c64283c3004a20a478b8e331dde02fc0648c91173a31841ec84011b8631c43e087c7082e1f343638377000a0232796cb9b177e20f4641406b9e2e01aa630c0310fae379c630406b80d6072c1e180251df210047968f409833306428a8c10823b12e408e4f419e822f4a23bc4b508ed35ae2638d6a9c6700c47194e41987639045d84ee187a63b827a0c07500d53cfe1b18173003d3cf627584e718313ce623180e29e6f192c2814f31852e09fa0c2c4e9030934ce0e18c00961b0e145dc406b9e2e01aa1eac4571a650dfe01e83e306fe04de6e281ab161901ae03581371652039c5d8406b826e2ca479885cf187e0f04080805101fe30bc79b806b189a315462383fd08ae1a541ea87e508f101ae79b8137165203fc6178f310b9e30fc1e081011872115c34a806a9e6f2ca46e38f31823204dc594810118723674796ceef171939061ec8ee09b8700a46e14d61898e1174400406b985e014403581c91c82310266fc5e90ade36f466f8a1a8bab17442ea85648eeb3adc3ba8d609e57281415a4f1b9b7a1fac75bc4571cef100c23a4b5d83921a542c4451987c60dfc2e7851902562d726abc721041d318602a835f07c637142e7812b1aae396c0d58c61070138ce67d80691c5f32cc0214d89849e36222c7c3c106d6337c2c74df186fa15541c043d58ade0f543d24dcd880237c25eac74106b12b2618886ea88a31ec416640b988a202e2551c4171d6d295e6de840314ab39dc3e347f58a3a0e022c6c17309c514362b7858c89ff1b84342439789ae373428641e1872e201467a4137984a3c5c61f8b29026e38cc7178137078200c40218d97071613fc5ea8aa301a6041c0f08bf117ce2fa41ea83fd0fea10942678beb082e12c404e8ac883c32f5401880431546034c08381e11e620e7c02e8ead037e30bc52a8c4083c32f5401880431546034c6cb80551c4a082c0d28f2d03c2157c6178353064232ac44e8235127d13fe5e98d99073e3ab4617805d037e38bc018804300ca02bc6cb838b07ce109402a83a91e3604dc1e0832109fe09cc0698c41020e29562b785e914a913fe057827f054213fa52acc3b071e30e227fc0af04fe04fc067829d01ea102c26784ff043e295c52a842914b138ce6208f2b17f938be79b81371e7238bc71983e31c2d38ce5ea8f309c5f2e34719839f1c5e358a719c02900ba06fc61e8e331e7715bc6204f1b84fa09e40b88f1a9e73371470b4f2b8ade17a47954f3787ce36647158e25026e00c402a820b04ea069402180d31c2e0d7c6554f2981ea3c3209bc1371b8e0fa471783e91c4e01a40988dc69c5f3c3407a8e2f1e5104de5e983e91c4e01a46e381371e6d3cd679a8b8c9e6f386c5c683c11e6b366c5d84f2782e2065a75bc0c10f89366e03c8d90800300047934bdb85da065a06bc0031962035a5eac27b1d6d1fd670d8e251b36041c04d820b1d3e06fc79684e517b62ea45ea856f0fea2b1c4074f338f9212ac2c44bcd89d6139c5e64f3181da3ca2551c27515453cb61f38d991ac638946cd8f2d026d366e1f38d991c5638946cd4f2f9a261972796c09b034a065a795c02b09d607141e84f299c4e04fc6b14f278f9a23923e2c02908021132098c13702621f1208ec41702390866113821913d13c96057827e9e47031c03d80bc8f8b38a409f4137806204dc3e24f218032064a3e2c7c504fd20be103882e9437072450d4f1f88ae11d2720c56f0bd239026e7c007012104e6103813918bd27de1f380311b9d07860f08ea08a2f145c4fb4d5f84b2064a249c4ab0b1d047608e845909250e3e1c786951abd3c762018d8a9dc301447704b0d8b9e2c346e24f1b827e036c00f4f19987a0e1c61b4f178706365a78ac40117093c4e2008b8c9e2310045cf4f0f8336348c1254f0d97a630ec5c68e2318713c2e12c819a9e0f01541af803d0b9e37141dd8cdb093e0e02782c1cd17f93afe08b8ebf02253c0e669805a9c5700e47154f01982a388c60b43ef87de102277ec4011df3016c3af83689def07fc09580649b3b36f46ce8d609de70d2c1254eef819620a2776c6bb07493bae6de875f00411f461f187d09dd30e340234ee583ba321a6ebc3cb1bad32b61cf8cac9dc311643d24edf8c1a3a2a716c45708a62ef23c8c3e7006238b20fcc7870f2207e276cc3e71b9f04d4033446d88da373a76bc0311ae13b3e1d18ecb876a16d2764c65b089d3b1e00e81929d87095c0cd4ebf80fa038a75dc39f075a16d274cc61f0c4a140274bc03d0b9e3a5673983809b6b355c6da4e7984060912739c0bb04fd395606e82f49c971acc7224e49852e3b526facdf5193d38de32585009c53031c4144e15815e)) (q (ReplayFast.packedGroup 6 0x7fc0fd8d971e2e398402a8f91000a0cfa26ecf9b037e2f4c6cb8f17078600947ce84dd0fa20e34306824b02123e2c272836b0f8e334461d8c3907fa362a26ecf171e1a3e747cd81bf17a605d46cb8f1700621374002c38b000913760ff81fb1cc213741c64f9d9f223e6e0ba81ff03f63e6c706ce291c193e6e78b8efd17193a5e1f38e2b1e1e20a4730838d01a63b0c74185930b363c1a739c5cf015e04fc7cd827e867f1aec22e83cb071a0d7c1dd85730aea148415a838109321064243840d0caa39cc19f82f489bb173c1f180f7027e09dc74b8cdb0a4213747a24f9b9d86095c741829d0b3239527c9c38d01a60d7c14c83bb0b26066a764c1dd1f251e8e7148829019e07fc3d14da38ac21d123d5ce7b008505d60ba84c39e2e3e120bac175037e37146cb8da3048905d67648f1703a630fc41480cf006233741f38dc51efe38a4212805507520eb41d5839f00ca3c5c1e180250c1a091412481dd061e0d5c09f807d003e1eac1b5836909ca0fec2d683f90d561a7c26181750c553b266e28d97071a3c5c0188f9b0c1a3b240214f9b83a63bf45ce4f9981c603a41574f938c1e3c2235ccdcd17611aa635486b88b17038c16982db049516262608c788a1b30bc2f1850d09d6162c2c4856f0d2a31fa78ac1f104813b260188065049202bc751c29d01a5390607181149b3b12f47644c579b7a1f1c66886c70806367403c8eb702323a8c046476f987a1dbc7bd4a5580de2dfa3b7cf850c1a1dbc7c48c571f2e390477e83c3037e092c1a88c2f039a305478a8c1f1b7a1a4425e8a549c833e241e180251c823e4c77c4f9783b23c3a7c9c3fd172d39060df8f0f1701315e7c2876f078600947208c571f123e467828c2e9717396c0d4827e97032e2c0e68b809e1f183427b8f0f1dbd3dce13a8f908edf30f43b78f931ee53e567a78be89ee73aac7b94f9381fa3dea7c8c27304253e3e33a86430d813e367a78b6c9f170bac1d24f898c1a3dc60ee8c649e070f0c0128f031ebb1a446bb4b5b861609223b7cc3d1f0a3dc40df876f09ee3d747bd476f8c1a07340df8b5b00de07340df860d0ede2f2a5adc76f16c22d6a3b7c0cb0edd3e1e348847a9f0b074c61f4f8388ca12b27c0ccd1144d3dc65b3806f1ee13df61c5837c9ee33dc461e4f5581963d527b8cc2f037e074c7b8860d18ca2f4a7bcc0c7193d3dc607d8bee9e9713dc7a5476f8ede010a7a2c6bb079616d2789c60d1b6d12561ee8459023e1252776c60d1dd9364615080d29b0b0914125830d101a39ea0e9cd911b0a0f0c0128c2f03a6390602d87590fba3c4c1b44d91878600946c8805b0eb21f741b48f45004a0f0c6c88f7d00b61d5c41480cf1cc21e440788e409edb37543338645032d385613f81fd0492378e18885dc9b2336147b8450d8c223074617850d183d07f60fe8f789b0b15ec3098d8503aa3df46f18d911f063e026f1cd91078600946f18f7d1b0a075476d88290062364430983c300b23b0c0ca819b1ba63d2c069817304ba02bc3c8806709a60e7c1d582f105ae3d0c7a8810e9b0b36441e180251c2613ac6c28d911ed9361670a8f7d0fa220a460880cf0f22305c25c84171b0a03bc5d74f83878600946f18f4a9e130d1c1254d919efa15ec0df8f091b223dfc3098f819b2e136e1c688290b9e371405781ff01a63abc12b833f1d86136c27e861f0c96395415a82f49eff1f4470b4d91837e3c247be8d970062184c1c58bd31efe00161e18025186e3c4c5c683691b3636443e08bb1000a1f344728ed918753b6e1a38eda9eff20a46cb8f4b04b638a4067855f1d3e09fc0ff82449ef73dec5e94f7d9c2a3dee0378b669ef3080413f4e158c262f4a6c6ce1500cd00e600780391b193906620856f1c813dde6a086d08a2f00ec28b4f758ade139c2f283d088df11bc1dd4f73986e3d3c61c4f6f89ce30f27b5c5cf024e31827b1cd9710520e340648c608a1b1a3c286458f89d6163a7afc38518d93d660fd8e2e9eaf00c477b8cb303f63d4e124815f00c91d7e1e180210ebe319a7a3c3db0f493cce3e386c70125184e3098daf9ea63d6a6adc653131d0e761ce8cd108f1184e01283c30c263d5c3098f471ab63bf45cd482b9e660daa309c1d3185e36bc6ad882b068a06fc2bd824b0482184c0fe82011ebe32cc00780429a0334046de4f479ab600941e18f471eb13d761cc88429e8f074c61781bf1b5e3c4612d80cb06ea010a70fc56f0bce161a6d7cf5d1ab73d1c784882b18863d1c0e981bf07863dbc6ad85e31ee23dac7b98f110ade387c3e487c709561b1c61c868d0b0e13941cc8daf1ec5387e0128f451c3d3c461e18f750f8e334461c8f110d1a12f423d4f75804a3c4470f4f739e8e040c7b8c1d3185d3dbe3038d5b9ab630ba7b6c02507861eac70f8ccf1e293bf601283c31df93dae7a580cb0abe012a7a3c3c3004a1eac0128f471c3e03f47894f698196012a5a9c02507863bf45a9476f8ede092a286c5e70a193d9e6ba8d349e9707546e44d5b868a3d2a415cd5b10563d6a7b2c38300953d6e1c180471e7700dc78c4d5b90563d6c2f186091ab63c240128f3d1e75356e7ad86090bc620ac01283c31ab6074c6178103187a139c1b587c70d8e3d5405f80cb1ec700945c68f45011a01e47b0c0e917613d560218f550095356e0128d5b09ce3cee79d83d09ab7) (ReplayFast.packedGroup 6 0x2842506ca0d1f4e283c2968a129f4f151c29d8ae48f7b1ef432e4a0d8a9a14cc29f8a0c979f139c2748bce9f4b14ac7d04fa38c4a140a7d0c5bb16b53e7e5ad8f9d8b72285a7cdc5bf16b71b3c2fd8821109d0ab6156831316b5137e0d384df02ed3e4e0c08bfe9d23048c6b24c5f80f200a46748e90939f0e146a848b9840e317a403c807103d1ef64e785fa8d3b1c3415e832b0f7a22e234dc19f043e06ea199c69b0c361a72197c30f02c6050a134c33304d20cba6a5c2831a96393a537c2cb058629ba695c6351a562b2a599c32b1a322b2a578c4891ab129ce15d82c9058a29ca576cf1d15da2bc45544b1798662c5c4e48b328eeb0efc3ba4f1d8d923c72786c6fd1e191e061e187808b8f0f142e344c3878e130a776c1dd1dd93ade1df8eb69e370efc78d4e8383aa3a0a16cc2f905b10f561df83d489c713cc2714edb8c823b6a6b0c12f1ac13c8e0198f229dbf076476f432d85260cb2633c3bf18cd0026013800881af046c25f83fd077e115c0998e6701ae1f925fcc3d317f10e4608d839098c3080419c82408a37338472d44ef89de3182271c1730a36138a7c5c1e50b610c9e1938c349eff0eb42d64c578052315a699c1cb1a653d660e38f4e97b72f6c0ca4f578ba20c6c37349cb850a3b824e4c9cb13913d4e1fe84bd14713d06754820a960710041fe8b029e6b0c3418c816c9e532bc45768af395e22bca78ecf2915da2bc478e4f298df21c043798aaa95e71c345794af18e261bf45784f1d8df21bc45534af18e122bc2787c6f515393c3637886fb153d1e06012878100b53a661df8f1c9ceb0efc1c284b11e352fe620b84b117b239d45fc4a1b9d3216b22f4c56f078a17a450d4bab89922eaa55cc6b315713c1e0d384df0a451f4e002876e87b70f6c20b87d318053c062a68aca9def0a7c322873f0ccd3b861288e3f03713b6e143808904a9078626b81e09db33b6476d8a9d0e022b8276dc6ff0e2e2ab276cc7130e221be455040b1815e02c403349e99db2279410d89e89db3087c1148a1e89c715cc2714eb98e36175a754ccdd0632019a753cdfd009127d61e586b1157102de1fa80b7010927ae323866693cf27ac11b822513cd27ae4f5822113e93a5e188830b0d0939ae1f28d809c3f076470f4e618ae20f2c7214e5b800a01aa714c1e31c3f13dc0cd4e0b8b4e140a0c3c027030d362e1e58dea9b0b080c1f485710c06176a66dc2830572352c3df4c6189ea375a597c6530c5512d664084b519112b1e71f825093b31134669847a908b13d44ec47e789b214140ca47d1878636121bbc02d06ed1d963e687648f473ccc1b447919a46090a3c0cd8b0eb11dc60ea8eda8d730efc61c45c78d1a387a286c2930369136e34a847a898700846698e6a889b008c7534425958e1f921c7c8bb030223320ffc0b30849061e127818683f7077474140db849e1e0402d40958ffe2d22002c0db000a20a406780c700621e8c3ff839f1c1500160fd80db1dde3c5c04a8e61183a001478b81ff199e1f2425583c101b620a40678e291dde11320ffc0db1dde3c5c0ff4095812a07ee7bf80da812b136c06d8829019e38a40ff856f0782001408380311c161e441cf83a900ba04140768095037e07ec032813f0986178c60b8c1517960e3c61744db83fe333c3e484ab01b620a40678e2907820014226c107006239847058791073e0ea402e810501da02540df81fb00ca1434261813e83ff336c60d80db1052033c05f8005020e1f4466d802b18e22fbc63e8791077e0ff425f85c7190907ee02a81ff1cb500167308005165e3a5c66d8a2b01b63c5c3e88005105202fc0678b1b168e2cf4588802b0f2215bc6678b430f8212e420b8ee1089a2c241fe80f1168104d620b877081b73c5c01880db026a07ec3ff882902b23ae20fdc6b917f904d606d84db1052032463080311dee3ba465988291b2e00c43f381fb0ab204d226dc6b9000a2c6a06dc6b919b61e8c06d8c1b17962e141e084db1b362eba26dce1b01ea3c0206dc84519b600c43ff8d9703ae0f3426d87ff073e20a46b180af1c4e00c41d081d71cc2015409f80db003e3cfc28288291b2e336c018838d1bb20e0414c8c9d0336188c27e44db9db2136c08848459b2e00c402187ff073e358c0578dd9194a0a640eb884503351ae635c8e9780623bdc0218f591d511ae601886b91ce70e0c0234e5599160e1c6384e2b87ce38aa35cc7a3005600c402180bf1caa333c3e386c7171a1ae470d8f289cab336c61f4d8b8fba0dba3c1c6c70f0536161df8b409a3b034c0214aa389722a8a66dc1df0f47001459444dd84be012a261c03103fe0194187824882eb39540874005800a05d478b81d31e810cfe3118d1c82eb00146cb8175071a00c477b8dc503f632cc41441758c1a00147ab8828826b00c47a94005898605d40ff81fb1b2e3e6c0df80050f4604d47878829071a3a5c7394135800a3e6c0df81751b2e1e8c787882903fe07ec0188e6100aa0e341f185cf015e09fc6c282990336336c2cd859307023e4c78383f3084100167cd81bf17a6365c78b83c3004a00c426e83e700ce046400281350fa20e343068829049602fc18f8f911f1613941b587c70efa30e425f8156826b137401883e700ce04d45e98f1707863cd2002cf9b000a04247c8400589ba00c41f38067026a3e6c0df8bd302ea)))) (q (q (ReplayFast.packedGroup 6 0x40f4382870d02d2250a81ec9bb02d21c4c4a3503b9f42233a81cc3b107523af42564d4385e60ecc1d0801d0aaa2f6c6a150378a6614dc45850358c9e065a55fc01107522afa819c3a100ba077c7595031849e2ada133c65504cd40be240809d081540b64cc88ab0a9a2672815d02b117e0afc47a502b85760ae445d502987420b9c02e49d187660e840ee89d0a04f0a4c2a45025870a4072811c07116f140861af80111dd10f462b78f3d07a1407e4b1844912d940761df86c780521b1a75ac0111d6911261b0835f089210cc42f8e7112c13d0e1e18f42a03710b42218860a03301c46154d6d87ce01542338d6ca02f0724612418b8316007a69cc2771a713df601b8f7ca02b2a6c1108a62a027015c2318d8a826b12e409a4b2b89ee2caa747c3bf1d1d295e1df8a56a023370c67f85d6a01f0efc3f78c66a01b1ccc7e34a4d88ce3a6a523c401172d29165238a4d148a1be4520500b986a071c6154a4d8dfe1c445264a47948e292437d8a3e944f14040ec84fc816702cc513500997e6039c5a550078b421cbc36146bf8cea190c38d86bea00b0c1c1128f9aa0070c3c0ad835284a702241294f2f8cf61b123cec8ef0e1223b23a8c04b197a0a640c945499e5e06f2137c29d061a3c9413f80b30959030e143863f0302152412a82df0f3a09bc3a880c29c7f029c17e87a085230a440dc8e3f1db50bbe31d817d04a238fc17750018b0230ca7ffc2e31a213ff60a781d09cfb094473e8ca09ff715fc2fe4ff9850a0b7a7fbc30b1fe10c56386823306550ac624289ee81bb037418a82b09feb18fc1284ff38c6219727e0c2db1f813fc60b28d789fdf0bec1954fed852e0b841a94feb851e0cc468c8cca900f16f444888070bf53fa668f832c85df085c1774fe78c8e3f1a218c79308613eee0c08fba84a70a1c1294fe58c7e06047704fe38abe0e326e1c5d703561772699cf070a460d8c00f4b2d85f6067c1458dfa95c715c42ff85d69463182c34f85ac838b07146998b2c838b34cc0e244ef946213ba56dc3b717e90dbe1c4874f06dd20ae273838910552a8656c8adb0e122a6a527c3491755292e1c28dc2946b2b84571870915410a960b382a48b2b16542d283ba946709cc13b815d01ba04fa518ca3514661bc45184a358dfa1bdc52544ef949e28d43848a4c876f117c1db83ab09dd27464e885b29fc300440234d2b851234aa7efc64d08113a3634f86ab133d274635386b7133d161e3e38cd10f9212ac34a84790736161a363c07908ae100c6de87c10f8e32c43638cd113a1127e24f8e8c9fbb068c2e08c989fb70c3c0a14e39833e08740da4dab88a60f6471c4475880611d43f287e90f4a1f742b68dab18cd3f66060844e957f08ec66e47f9957e32f402587f903253f5e39386e69fab0b9c1ab4fd38712370a7e8cea9027d16462c880d29a270e640cd8d1300853f3e2b886031dc91d3e3a787c89f9b009422b8e669b0315c426784d507ca18046c04f47809e3d1a7e5c2fd19723f127e4c315015e126c0b08dbb00d2050a7e3c29f0cc93c9618c8f249f8b18ec16382509f87191c57a4e4985e2342212fc2e31c91031657382e104fa097c0628d789da719247694fc181ba355273ec7f10f350b7e31f81811cfa06e2158c2df05613efe33e8d290b650e4e1cd839309620ff4239447f88fe10223edc56f07ba1f6a6bacd75139d3ef62bd81ec9e533c747948aae9f27058c0334a198a623e4a4fcc9f914321bdc384870f15c13eee0d08ee09f731e3c41d88649f6f05e40f54fb582b2010a374c4a1063a02ec3748627084d3ece0028fa906b529565808a5516a93ec6342899e9b6336c42814faf874216cc2814fad861a08f41ad4fab834206ea799c3110e4e0d6a614c02918ce100c79941c5985207145894fa9861e0c340324fa782fe2ffa7d1c06b13a93dee79e8c089a6734cc6144775823e1dd279cc3a1076616d2765cebb0fea3b2c2544e8782d61d041ad4e57891e0c2477845e187521782032c03100c938862df8e569c0315344324d13813604425eacc5116e601cc5f6454182d62f5229ac5410a692f5e1e785ac8feb0e7c1d184a88a970824700820a83530c340d48f30812f0a6404b854a808301041f087f495d70f343ff4ae9891e2f5a562c4f70ad52b0e689850c8a4323fc2904a15835a00dc291415f82be37623fcc653135d15063fc8541158a14fc5614a0f89ca28545074ae781363292572c1171e720432560cf7b16512afe1cc8046957b05c40ca454b84c6188c04245458136097a29ac5450a6a2b942a58ae68a6b14e429a8ae88a8b2b0455e8533157d15062a0854515d50b0e2a38a40828f0b0c0a34a158a8e14fc4574a0f916226c42a1899c941b283450a8ae9141e2b9a314c1cf0d2a18a228ec1af105a14747744a2786f6108a472c385144e376c4724e13886a300a6d3c3c51c4135b62bc83ba9aa3261c7224c57877e315a665c6310a7e197233ec67d0dc932ee0128e1297eb01541f48cca979f120c17586c2979b18d45658a819b4e20ca4f0cd511aea333a09ac3d30269277e4ef8a9f029a27824efc155029e277a509ca8105722a7a24cc499197528465e68bcf17e9278e1df847b87fa3a1c23d46298782333c2c787c7073635b22c7c02b0b1d138630f8fa288df29ac03089e282ef00740bb86290c4a13842374a0f8a6e) (q (ReplayFast.packedGroup 6 0x430c135855d20e63d5c30f866d0d022bd434486e910be10e44b046e986ca219c21789748d13227c4a5895110ba253448889530516068431c80a907da0be43bd450f843a310c386836306be41144b5899920e6328c31c8979134e0fb483484d7115e375448381811f8a1e543cd87550fe21a24276421d98861c343228af505f641144b5886b20e610bc4bc414981aa310c0a4850f0e9a087482290c305f6157210ecc430e1a0ecc1d4835f20e62cdc4b2861f0cda2bd4374821d0aa60bec2ed46e987523ad4861855b130108762dc821d12ae227c4a58951129a172c31c83ed03c2254a10ed0dd0b961eb41b288e7115626544338975043a14f437447ad91be22844b4885f20de258410e86e981522cb22aec95f134a0d944b8450f98861c3c1af908911c61ba44b98c432196422445387770516067c10e85290aae15742b189851306253c1b9850f10121e3c0dd414981aa310c38781492112432c4718885114e33c43bbc7ad13060bee3bb82fa99e3087462190cb0a52158c4a790e11f86218c0538b2c8f5b1394453801d104e41d40cb88fd143226120a4c7ad02910bee2ae906a82930354621870d06c60d8482288eb111641cc17d8979015639344cc8645115e2bd4677828b033e0874435892102920af471f8cf09c9b310c38688af1baa0a2c0cf890703023f2a3d6d09901a91dde2ce90d08e9b0d8424090ae82430b6c6ff40d598861c2418f80110752410c84080d5111a048449286811eae01b418f879d21020c5c3408dff056a03a40e8412181aa310c18f8709057a048483c874d0516416a3a6cc430f5a0c7c44690430eee1d34469823b00220ea4033820c8e9b310c840907b1dea125c4bd80ab063e0d7c1b18ca320b20bf482d81a1044e1d343dc814d06511dde83d8167111a0c7c00883a90eed1eb683d8167111a420418f904300220ea42e887778f3a01b40e84121863e310c384908101aa223417e9043051a029c090874d054e172c2e8905903461e72153c19d18860d8c1af852720b2068482d412198861c2406a888d014e052414682bd05fa420418f90430eee1ee41948215054e174477a820d09120482153c31f04421e7206acc43210241ec18f90430e120d7c18e815d20fe425424d86e91c9a1744492897b20b21e7452982bd0346438c436828d01521d343d682a701aa42dc09e50e398860c7c821907b2102126c18e80af216e050a4b2c31d12c9438662190cb12c6157486fc365130543764cc836512d5195632a840ea1b742244a489470dea24d286cd0c712921bfc49f440d8c8e1032865d0cb136a1c5c4c850cb8e1a1c3c4c44be5a1962f92840d0810e121bf44df50d78c9a0d8420450d5885a216c75e893096fb0d8c5be50d3935e010a771cee321a30d8c322855d09f9431e86387170e02264a68acc4309060bc43278d152195410686790411311433e38b8715136143364b1898d088610b44318ebd12e5432e86589930dfa2632865c7150e0626f2864c8a70e0622d2863c9b70e062622862c703125142ae86180469e6f0d8c24190ab1e6e260c38a899ca1570d8c1b090ad13061c0c85589a4a1870d7c860c563071942fe0088e72a17b41cc49850bb803a15745ed507386c20d7c83950b986c605f40bf890b1342194c28150b780220ea40338cdd0ba22cda85ac0bf214d42ce1768ecca163200c2f38cf4a15f191c20450ad86c6191428141d1829a0742855c6a90d7d42a60b590a78022010a852c9b1136e1bc44da50a3803a0a7c7b65035803a192c81a4cd585ca3352850c3b30752378e1868de2a13f15fc4664ed581da03bc07883571daa0c2c75f509d91aa426e469870511a1426681080111a79425e1d0902900ba08fc1ac5095893633aa83ac36306be41d2816c9990b0a26d2507ca0f2059424e849909513261bc44c850958df61c1c4df5093937626f437a898c9f2700441d48f92a12334dc827508f8df22672846c64d081d422e48389090df22432135c36306be173450b41bd830223620dbc1bd04d606da1c7c38f02fa05fc4805089a11226fc3818990a1131c3c37b8992a0f741ec4dd87151321421e2168972a10b229c38b8703115e394445a508388fe25aa090c05f024111fe326847ea10326f437b89ba841f0c74107507f988641ec38486f7166e26f283ec8dd046e23aa83bc8af20ee22ca83dc7090e1e263283cc86d0e12216a83bc705116141d62e5851e8f8709d43e15073892e107a82fc9a90a7e265281bd03720bd41a62959068a0e319d44cf4fc585063f12837c94b0a5e259a836c95b12ba1bc44af479d8f3a237282dd05b116541ae1b1801d0b5e191428050698a6222ba833c01d104e064a832c9a90df226b2831c8eb11da1c14477506187660e842d982392085377e1d0836306c23b1c2808ddea0bf26c429d88aea0bb0e344ab5059a0b226aa82dc89d0e1222c282cc9a90e1224ea82bc92d12b61c244ae50558ac2011a829c555008d3a5e1d983b1053e3a5c1ab5043a08626d44d88709127d414600883a904723372827d04d131a264438289889c830ec400d81591c81413682689b50e2226ea826c70b0e0e26c2825c94f12ba1c2c4ab504991fa1c0c486504791ae234437c88d2a08b4114380870d137d41164db86f71369410e82189470e0a250a821c7130e1a26ea820c713131940fe59b8066a07b) (ReplayFast.packedGroup 6 0x1c2c49f82fb1272097c41381490ac6068c497425f81aa029c0ad8c4304aa24d4385893f0522051447a825f01850a4617d893905423f0c4978365125a158c33540c391ea310c385893f10b6030c21f892e81870bec49c83610c8e143c207892d010e030c44e425f81aa056c0538c4304aa24d4385893f05f624e431b806d1292157449d83b10742121c08180eb1f86143c654885b125a243c143889d0a7a0b047dd425580da03540ad8949014e41cc498874d125e059c217885a82bb232438588d082b7004477f4147936e1c2c4c940a79886051c38380a7216a05a40b28862814f310c0a3870701aa24d40ae80d5028e310c383893504aa216c12f890f052a01b44a4815b042a21f4053830305220a9c18180a7052a0854138878d113a0a5432d81ba8523410c2dc85d10b961e7482c80610939097e03680d5129233ac24b825e84ab310c0a3870701aa059c49a415b81aa056c62181470e0e24d40b3885b18861c1c06a893500da09544a4425f887624c212ac43b2179056e62181470e0e00441d490a92126413c0ad888500ce345c471806116ca087c45341b388e2103a0a3c011008603540b2894280db035462186c904aa424c14890a500da1bc44a1814702d2310c378890903660b3c12f41b38c76085411f823d11a623b445882cb033e0a140be82510f361e340d942cf85a60d6212fcc430de2097c1ac82e718861bc4492825f1a72242416083050c7619bc1b0835f11a60b7c476830d04d63eb44d4827505020a74167820b116221b43ca85b90342350436a87a1091202a4213897a85bf310c378825f11a6242400e88b10326085c6a342cf850209440be88b084bf242400e8011075208fc11e88d30326337484b88b102fa2f1c5b08b12828f095406a8c4300da1bc44a186c905224294849801d02d2097c49282e31a9a34dc21c823f0ca6234c84b8f39032a051a12fc29706160b3c1ab406d98860954364909301aa251c0b48c4304aa1b2414890a5212603544a382df052e0e8400883a91f5a0b8c12f8d3700da08fc02e8ac088730ecc1d8830b1f6110de853837386c2027a16fd02111660b7c4b782551376242c31a828901aa251c62186c90522429429483731342060421b85591356135c2db87870f12200c3f08fdd19ea13b447785b90af608f430a4437937610dc83643ed8f1a1a6a1b9c2df12de095462186c921260d84328848108110b7e12a89bb18861b2414890a500220d7c16f83731fc6011a1b9c8b3121600744d0819706ca151c0c0895d0ab22ffa16fcc4304aa1b2414890a506be0b7c7f1906d04aa11044dd42df935622cc0d089bb0a76242c14489a108020b7a148c6f90de626ea12acc4308720dcc225874d052237541f6890b0c821e4c77b852913420d9412a895c87db310c1b9844b0e9a0a4431c86f308721e4c77b852921ba255c12ac55b04a90a464b786f312d509566218291134226d448588b313560a140c085bb19ea2014200879704a90a46379866f120e266445789a7050a060426b81a105223af44bc83ed0eaa1e543fe82510d1e13b2148c907052221aa225c44b0de61bd44c4444b936a1bfc4c843738872318c17d8373134210e414f895d06ca27ac4b7437385f6310c37a837313061d34861896712a2112c75e842b12e9112e861853686e710e46318c430dea10e414f844b09320dcc4f5896286e710e414f86c9003a0d7c3a68dd511f214dc0b58a031f5a3af47b685570bc2237c450896112d217040c08373182514de00880488933253c3a6894a8897310c37a843906c20d7c1b2894f0f2614a42ab8953113e06846ea88f7050a0604225894d08463af424c80a510ba21fc76d83091971112e0c082850342310c37a8365129e18dc33783ed08961d4c3c7842f04a206d442e82b7042a1502225c4d70c3910e636480d51886251c86d86f30e9a24fc10ec92f05f6430c49c81a386ca24b206acc43063e035436486f721b6420482290c30e9a0bec4ae896f06ca268206ac31f188603544df8439208626ec29b89a1034614a4296907520b1068e06a89bf188610e483d831f13760a3c29b89a120e625f48218361043a17440d1879d10121e3c21d842d10de25bc04f905b1216060471c421d81aa26fc621843920f60c7c4dd828f0a6e2684225905720e625f4821836106be3874493843b085a0e34437896f0ab2027c82c905b043a242a225c9bb06ca10dc4b741a3a08616e42e885cb0f3a41640d18c98886f0d7c225886f086e15dc4be45378a6e3f822a8c55120e914de21c8c43063e410c1af8fe2887303544df8c4306c60d841af84390c8a154c17d88b319de26ac86589b5051608cc0d089270a6e41cc57a82f912fa21bc0548dfa8873035462189a10872432c4da874d12de18f41b2895d1d6a14a42ad88b31baa26ac14582330342242c26b8181036a38ec8588786887303544df855d135626841b183610d02158c459895d06ca25bc3238cef0872249a340c0d5137e15744d588271216268400e88b3032e28622aec55720e9143e2b1899688733f0c437828d043a3754485421d8a62068415c8fe48293191c21c882681ab310c1b1835f0e1e03540a4821d2112432c6518f5705f6261430f86811306245c4538777057a0a2c0d085310ac6253c8708fe511fa10e614d80a104c642ec132421d829203543a6821d0a1e))) (q (q (ReplayFast.packedGroup 6 0x3b1c0d789ab1e6214ec0528cb70a1909c6477806d137e029c70e8927060203544a383110dd622cc0cf8c430526196482789b5166e125c2a6888f12fa02ac1f68270889319642248c4301aa029c0368947137e0c44375844b047e413c24b897d087610b4437902f12dd112e45989a107660e8400e835f11aa01740ca85b502fe2c4c5fd8c01070a074a224c8b3089223bc0cf89a10a8e112a224c8b31342151c32c821506c60d7c22486ef10f620e44108499033a06844d5852704d6328c2dc89b50e8a17dc11c858111a912664d088b30cb2151c224844b8dde21ec41c878d052608540dd4449934222cc1b1801d06be03540368947137e08f411c8ca30aca23540ca8fa681b7009c06d4441870a2a8a21cc311087110ae25790d8872f10f4224438f8aea28c2181c3cf13350b261648a6e828f1c040a3411d87a60472061c0c10185057e37a8e56815b0a740af4097815a025a177c739179d0b7e1028516852b190c806428787e6127a140c3111aad0226343808882633bbc0984265877e34020c4c0290f45036e0e680da80770efc7334039807600e20b1c3c519bd051e2f18af282130f1426d40c380523732054c1c10311029e04488b301aa251c05389b50b720ecc1d083a906be02a42bd85b30b5a08e447785db0aa626ec149854d042a17e440f878b0d3502a60548089018623bc06a894700da26fc0848011107e42fc7c28af900c2223c0b1849b09a5042604480d5128e01b44df8311002240a40b487aa8187022406a894704720e8402e8fe107063e1459440a9811203544a380a7136a310c1d983a11322413405482390b66030c3228fe10ac23f1a061c8d5116600744d081950b0205fc60d40a9814e310c0448991209a0ecc1d485db07420d7c2a985ad136a02241af85531342004445985430152156c02340a9803a209c64581971e79029e30390208113030c62180890152424c053904f214e0a746a282cf212e2b02054c0c3014e02a4853829d09a6042411f8d451d0e0c3c81c41098152030c05390a7053a3eb47f0835f002200741c68559035e425c2948fb309aa134c7f183611ce20e0c0368c43032a3ce414083111a8a126c73d827f0c0e1dbc15b80f71e461b9c30f8265028e042427582a68503269446b8585054e275212fc181134902a662180a90e0a01b4044825f216a21ac8398979085a40bc4b540a98186310c036808904be0c44053828720c602a41ad8275052a0d8c1af8529206e148c4d440a998860224061806d04be0c440538011015227443d540a9842a310c044828720c601b412f907312f626c40618311014e0e8416f902900ba3f546a68e7b050241dc484886d0242067c054892505820c0461987a10bde37e216fcfe10706004414383a919ba3e140448c4320c626c4036825f01860ecc1b1835f05be14a42f785eb15f62d4403085db111a148c24d827d065d0b7e7f0838300220a1c1d48cdd1f0a02244d88c4307660a9c34785e70afe160c4ce909d1692176c2aa835d03aa2cea143c0891362310c036825f1fc20e0c06183a106c600441d4835f194626a4143823920c240dc84d805d0b060a9c41f903e859f00441d4829d1b190a9e3b78b46850f02240618c4300da097c18880a706b60a5c484863b06be0d8c65189a920ee068481b828106b20adc770817d050d0a5604480c3188601b412f8311014e0d6c14b890920ee0a041ac82b705de0a1e759909c84bf26f438289b68113004485580c3053e029c036836306be022474b835704f20c4418590a1133e375448689290a4e18b432282c102b9022604480c3053e029c0368c4307660ec41d083a900360adc7f083831d6a156c2b08dd50cce428c2d6862d0c3e05741888f3312ca3f5c2ed82391f0a40a42c58109043b0e3c455889903062252084cb2116162c141e0868d1b362c740848afc82bb26dc45a89ad134a24342bf8285030239f20a3c8e711562334480828505dd022604481471f8614da0a3cc43043a022482580a701860a7c03681471e660c441ab89d1003a057485681d51d423b1c3228ffe82bb310c86e870b21be258a044c0a701860a7c621806d043a051c799831107660ec41b083a906be02243c98e710cce156c30f8ce30dce12942ed80af03f90226061829f13d6029c621806d043a051c188835701120b8c47e870b120d022612680a701860a7c621806d043a051c799831106ae27441d883a10036121c051825f12c6218c4c48089050e1a347ea815d1d8e42b45c3818313050a1e5d2857f0bde260c2b08ba284bf1c2c12ac96b087e21aa10ec0c30022318c02341a3833e068447440c380da0354621836306c225240d188f504aa087449a870b127e0bec2ae8291127224ec42d828701860d94297892f0c8e33bc487889d058206847f240c381aa0954621821d126a1c2c49f829110b6068c1d883a1125a143c24381530185087612a80d5034623d431d8c43043a24fc12f892d1d6a1584294855b113a24e449d8285030206842bf84d71c7617b41cb425f81aa01b44a4907312621d34215892e843b1d3410e42559886035405389430e0e24d426980d51886250c383893500da25240538497126210b4497848109a9068e06a8c431baa250c383893501aa01b44a48149125e250c839842d126105261b080a109021952053c0d502b6029c6218255126a) (ReplayFast.packedGroup 6 0x1cb475e85290dde0854052827d033a2b9c24e897b137a2234484866f01560c2424882851d250296053902104e2048400280890a52004402383830e5a184410a83b30742029415682390b660fb415342ad87660d8c1d4835f0bba0cb42938448814b40840538271024202241a88ebd07620ea439684ad099e08541a386110a520ecc1d0836306be1ffc02e810701ea15148178239194a0ab42ee80a50a4e068c24c849d11da2234484892513720a143d48850893b0a4c7f44499937a25fc21689708893022437785fb089223c4225c5bd1359112604486ef0cde40142dd88e8865b207c40e88351a820cb447689b9137910de04486ef12f226c44db888b0c5e2194337830909223ddc41843ed8a52022437785830afe21d446b88cd061219bc2aa903a842705e42bd850283ab249466d89088243029c04490210c22092413885290dde08541b1835f03aa1d146518121127e26c44d3828b0c5e084c432412183aa408405380890c220d7c1b182490e8a328c12582710a5208541f6812103c30a2c0f887b903c210dc7f4892483c30a2c0f04437851609b40d08315057a24721f6c94312760a4c19682138342347a0f8c8350f160cb40dd81a11351078617c82bd062907560088047042a029c04486ef20421844138824b04920754392836306c2197c31583b307621a141ae83130cda14a41d0801107520d7c2b0855b000a010c2d685d704263af413e819d03e224ec4988949127216ec31b857f03c2105463b41f18496022439281f105fe0bf47e0889283e3085414581bb0f161ee404486ef003a396418a8145056e364415680ed03e226bc0cb435d8a5224fc4db82ff1fc2156c4d381a11cb205347e0888a83ab029c04490210cbe184412482710a521bbc10a836306c20d7c3a38ca319de07544d3893f131224840d0815505f239620eac363014e0224810865f06c218443a38cef06be0924651862b049609c41ae83ed185e07740ed81d509c224e42b3857f07063e145a343ed86c6029c04490210cbe0d84677890f00220adc16090d311e90d761b183610112197c315852900220d7448b815507da0adc16390d311e50fb604486ef042a30bc13481dd03aa1eec27088211ff6246a1aec28b042a0d8c1b080890cbe18ac29486ef05f20af434e8c2f065607740ea87b909c21e2c7d58994860f0be415e832a84e34084053808907660e840088043060e227413887f71d920fb2138c307113a029c04490210c22092c13880110086011c1d0835d0ffe076c1f6cc2f0a8a0b1c44c435d9d7a228c0028167113a0e0c0448611115e14a41af876f16222cf45a3814d082e15fc4398b431156126c6d1430784e2004402383832042010c00280a70112184445785290dde1cfc39688b1116a19bc183835d054e40142c18897047222521aec089068e1bbc1d087ff00ba151411c8899112e2b2c42489b8860f029c13880890e5a22d433790210a52184445786ef042a0ecc1d085b304720c1c44b42718022010c81080471d7a228c05380890c220ecc1d088a704e20fb42d6856106b90fb675e88a305360d7621988b0853722bc04483b307521c9c2b0855b116a22ac45685d70b7615fc6484271915e02241d983a106c60d841af874b0e8e197c2b0862b0b5a22ac36c857f190a105c638423d91320b1c44e41439d3a050a053c36306be22cc13889a105360d7411e8bff0a62150c4d589b50a3e1824053423d86ba09c44d0823d137622cc0c08ed112150d76294829b04e2268411e89bb11660ecc1d0835d11aa01742da817f1fc20e0c2b189b50b021f4c590435d853609c44d0823d137622cc1ae818107d90d7614d8271134208f44dd88b31fc20d741f6d0b312150d7610a83010f0e1e243c588030fc21ee431f821506c60d842b1855b136a26ac4488ca119ea23bc2f385bb0472310c4df89470cbe33bc3df8926860314a40db429b84e208f44dd801d032e0a6c32483010cce184411e89bb003a09c40cb8649053622cc0bc819503aa0c0433386ef0a520d8c1b0862b0cda08544da835d128e092421b83ed137d10de377836306be328c6ff87251356249c4c881a105f2055467c43ed86c60d7c17f8b5b1f4216e450b89aa86bb1bbc10a82390e4e23bc4df8307860e3e6a180c23d137600741388ed1032d09c611e89bb07660e841b1864504e20c0451384fd0fe6419a180c23d1376004482a4271847a26ec322836300224154280423d916608541498449047a1bbc13888ef033e0c044da8249048a15341a3834d0322242c68f8f0086031bbc10a836306be1824307861109b213f41ae89ab0c5a05e429d8ac310c909c611e8449003a09c4307823b0c222df40c9835c84e308f445982930cb208541b1835f136a153418082390e8a328c4d581a11a3e22cc4da854d0dde0a4c008865d159618cc485827112dd0c0645989b50a9a08f43778449052608541d983a106c623542d9830107da3ebc316854887db08f445983a1076616cc46a8301136a15343778293042a3b1c21b896f0c661522138c373008508f62248659188603540368947137e0c44138823d0472413c83083ed1a9a3b1a1f6c3b306c613847d78ce50ca225f4216896e860305e485c427181aa251c03689bf062211244598293042a0d8c00e801111de029c0cf8e1d0dce249c30f830104e236c411f855102f2)) (q (ReplayFast.packedGroup 6 0x207c02185fd065a3ef2053d0210a5202940ae84d7087614341a888651076341441c878d052600440dd826d0342029c02385551276240c4d382c70629029e8108529052602940ae84d7217e10ec286835110ca20e43c681bb033a14e44188d4118860ecc1d4872d014e15542eb81a3859e068a053c26d033a0d7c4af80a71b2514e681080a502ba135c21d850d06a2310c008874b0e860c44021852910ca20e43c68293014a00441d4829d0376067413f80b120a606840ce82930346269c3de85b904211436052815d2042135c85f843b052614a44da890b12ba3c042aa84ed907226ac3c68faa88771bbc821904f011201b4188907312fa13b421d886e89db05ac660443989ae4084294815d014a10e445989b5121626ec85f895d0aaa26ac0d0850d0f121e3c3cb883b0f6e2b2c15b86ef2086413c81e835888734084294815d01120d4437784ed01121bbc810852902ba029400884391162246415b82c1047a14de44d830b0a1d10e604486ef02ba0d4421c84d7204214a485f9027050a022437785291362256c2aa89a9034206d43c4878f0f2e209412885f7056e0b042dd89251bfe26f221cc0a5180a0f0426b84e5217e029421c8c21074200740c98ead037e32ec59a44ed9132409c4844439856e057405284ed09ae0294810852902ba0044377853709f2010c21c81b70f1e20ec29c890b159626ea29cc2b706a2409c48482c1058e24947fb894288730adc11e84391fe114de0528c0489af02941d983a1003a16b40cb84d703d6029426b815d20421594283856b070600740cb83b3074216b41b1801107520d7c17380d50e8a1d2c65184af19ba350c085810501e614dc29c8bb3176e2d5c7b38cce8a73309c78d8b888a6f2eb46038f1b1705135e00e819707660e842d684d68a5f22cc11a89b48a5708d41128896847b08f445941d191da250c0e8888c8a2f40dc45689a70a9a26a2287cff1008513b6621909101a905760ae84e18c8a004402380430ac2280226bc0ab043a3022224c4490302241c2bf890a889322cc2bf88ae82bb00740cb83b3074216b40ae82b7014a07ac00e819707660e842d680ab043a306a180c3b3002e00441d4801b06be370c69985d685370a6c4578231127d0a6e11a8237113905761d983a100220d7c023838d0a521584180855b0b5a11240ae8235046e0a6c44e415d8022011c1af838d0a521584180855b02ba11264578999120e269c0c086370342272a0aec011008e0d7c1c685610602022432f836306c20294315866d0dde0ecc1d085ad0ab6010c75e815d113222b445188ab0c76135c2bf8c490d2e1054420415d8022011c1af838d0ac20c04044865f06c60d84315855b0a52010c75e80a5184202241d983a10b5a0d7c6298c470afe01ac4808975132a2dac142863b082e068422481bb189e24e43c386d91a8234ec0ae4301916626d448589a1046a0a1431f8181158e0c0226dc8d10596241a26cc5290a724172167c01107520b3a269c30d065913161b18361165d127661989c9138e28a224cc499093a26c224fc99d10ce10ec4ba449d8932269c29689988933417c2958533133912465da8c5516d6313c08f843710ed12360398071162111268148349087f2cd40378bdc886f2d9c0fb8c24886b41f41108225127d108e49a88e303a222121cbd01f072e110c21f898c872f218c1cb886c865f108c430832f10bd108e211832f086a258a211c973087e258220fc3b106c20ea41af841f084602ec254442786c20d7c05d8426885f0ec41d4812509510fb64de848b13190d4631d862f12110cbe217842910c50cb68148ff086130c240a8815312690c2642d815510c50b3e7a0820c855b26ec7f989a084e30a3c19887b9106a19743178631134108e668c833082770d7c2758c4882433d0466e40d581aa02244a3406d811201b44df40ab8156235484f88d0815740b42c185811341029e2dc8e52814b429c053808902420d441a382712042184429486ef07620d8c1b083a91d7a029439f87270cbe128c167862b0cda0a9c055899312e6221418484911de230c4426878b01121cfc1a38215036e05e476688fd050a0b2c0dd88c9033e08e447140ab815604ea153c0af1fb504ee1d0835f1116220c449848b200a31b443b83850ede08e402e8b428157053c5f5848f091a25fa052c121014e02248108611014a1d0c1678ebd06a20d341388529002202ac156898d054e04ec476832d1ffa22346ec80af008e021c573855512123fe44ce432d91da0d441d9801d00220ea42ed89a9035e16f44068bf1015e053c446413b814e022409090210c2214a41d983a106c60d7c11c8ca300ba16cc09d88d2854f09c40cf81a1054e23b2156c215014e408429480890c2209c475e80a50e8602ac09082cf093a067c0d082a711c610cc47042a7814e022409090210c2214a41d983a106c60d7c11c8ca300ba16cc467813b8ad2160c1c182a6815726244bc84331361029675e812104e2029c04490210c2214a437782150e5a001405289b1136e10dc149862f10ca19bc057883110720cbc6a0878d091206ec13686d0814b029c81082710242001404483510a52004402383830ede1cb419d834d068e184410a83b3074200740528dd9015e04ec19780ed098a30bc5a08695054e16b42d98555047206bc15640a5814e408413881210112) (ReplayFast.packedGroup 6 0x14c406a81a10022010c75e897b0112011c03680c5014a0d840af8c05030204ec0bf8909082e234c04f81af12da250c214828b131a06ec3948787137a350469d415f815622c4056853101aa18dc0d080890022011c03680c500860294114821f0462029c46988ed12862424269818113960adc0f940a7814a08a410f823111a623b44a1830d014d02b605580890022011c03681b9018a029400e88ad13521cf42708563127626547688231015a065c7bd40ab81120044023806d0372010c75e80d50dde18bc0ce80ab02be06cc0d141b986be15641c641b38526068429d8fb90375068e4c2843312ed057e0ce801100863af40af40ab833a00440218ebd0156057e4518433114d03161af860b071902ae1188293033a0354317806d0dde00440218047011202940d190210a5215642af886510721e34114821f015623244c28983047a16dc0c0830d02f2031447e40ab80da1bbc06a862f204214a443288390f1a004402380890abe1564305819d0086068c14980a5043e057c0d081b902f206cc26980ab03da2332055c17900da0224395865901aa1bbc0528181015622ec17381ee836705e445b88e7035e06f20afc0d500da057c47441a3833a00440218ebd126a10cc498419d81aa18bc00880431d7a01b4377804701120d7c3a087291fc60e34294860b0c0a15640ce81a30526219441c878d046224c449c893b0b6e060447a8373085a24ba0d1c0a5113a088444b8e5b0419067606a862f00da1bbc0ce889d116a22ac147866f05fe19741388833107605343f18d0510e6221c18388951f82226a0cec0d50c5e01b437780a50526219441c878d037606740d140d580da1bbc008804701120d7c45980d50e761d044dd8947071a3f8c14982310a52156427682ac81ab00440218361132203540658ebd12fa10cc21489bb081a25ba06ac99100da0044021808901aa1c8c4dd8ebd086625f206ac99101aa251c0aa88b3046202941d883a9137e06cc20f84a317c1035603680890e561cf40f889ba80db00440218089014a0354036829d02ca351211ec8e30e8223720afc6ef011209ac49d88cf0e561cf44d689a90c5e21944188d4102be222411e8d271f82247211ec4890916109c4bb41f1932210cc20f897c83671224247848b111e109c4be40ab835e232446988d710f620c46a0815f10ea0b8c05541af85c207aa0aecc51188e142462a40ad89d213ac62c40ab852e400a044c0ad011202941b080110086027c0558c530022010c044829907660e842d982ed036502ae00880ab1d7a010a055c57b02ba03540568089014a0d8c1b0801101561d140f8865316fa131467786db0db21b5c02380430aaa0a642bd83b1003a004400d806b041a06bc13f80af01c61242055c0891da214a40ae80d5015a004402384e10ab602ac45989b512fa251c4d0896f13560a2c21481a1132206ec3928787137e200c2dd8cf48157138405580891da20044023855b02ba03541b183610c9218ac33685290dde02b41d983b1047a22bc4bc896b08522624392835d0d0908f6377857f115624e44ba8967132a0a2c21481a1130606ec3928787134a350417f85bb0d9d07c60f8823d04a615fc4be842d1375094e4d8842d12f108f64b7857f12d507c61b0899d12ea127c216809f12cd078642f8151125d057604482e3011205740448297014a0d4c13d8ae7214d06ce1d983a10b5a06442d9415d8022010c0648ae6815b02240528011053602b4457822f0a56225418682e10a1d02b614d8229046a087c46888eb061a0a6c0528089014f0b84008850e811302941d980110752029c14d852f047a022415b82c102ba08d410f84db124202b4475415d814e14bc11e808905820b2c15b829b014a0ecc00883a9115e225444d852b015b0c2c0564089814e08f429780890dde4084294815d03c22b2c41987e30f2e0a6c05283631a562464043817903e240a413482350a56134c42a8253114206cc61984491aa622aa0d9c0890dde0ecc1d083610af616b427a81b3066509a6053829b014a4084294852f02ba07840f88011115e087c47584d3008507c604486ef047a24640bc81f104d222bc11481e911a109a604486ef123205e4117823503d2225211ec899046a241a0f8c0890dde24640bc83b307420b9c2d981c5112a08d446841e1916208d44d840ad9bfe3f04033854b1b860832053c4d7204205740528011014e22cc44c88b106a2078405682b7058214da056c8b3011222bc27280a50a520d846109029069202b458781f10cda19c4696889b17c60b442c1889483e31c1469582890cba20cc3f18699179a160c3af40ad915e22cc38285291a56021c04480a5184202b439688b50cde2f342c182e7112902b600888a7029e010c056887283c34084294815d014e22c445788b30e0a226414483510cba20ec68280890e8a1d2c11e889d166609a47f787bf05fa054444b889b10e621547e4849b14663c92053c43909ae4084294815d014a42fc05389b1137624244ad817d0aaa234c0f88943058e308416d81e083e30574053902109ae42fc4ad8555135226ec04486ef12120a144d88529014a0ecc00883a906be09b44de85d70cde16ec62581f1109a010c3668ebd082e25ea136c15d014e10e4484817d11a6408426b90bf12b6155414289bb136205e42948311014a0224377801103e2))))) (q (q (q (ReplayFast.packedGroup 6 0x24d20ddc06d06c60d8462186a31886074c03682130e5e06ec5e9423f884e25ea109c1b903a6310c109806d1d1a08fc129825f04c308ac11b88d084bf05545ee4253812a22fc61790171f4508fe621806d1d1a07ba11eca171275084e04a806d06c60d840088935131a1cbc4c48237184218ac33d8917057202cc47e41d383a62f4a0fcc67b0c5507c603681ed86c60d8435141d380da0254184819f0cb206da0dcc09500da193432181b9061206dc0ddc095128605544c641b980da190c32681b9037606f61cb81b7a03e3af40db41bb812a310c5f2806d128626348678e5111da088425e8bde837301b432786430c9a006c35781170146407c75e81b7131a10a44bd41b7887a421a0dac6310a5a19720d9c09500da310c0d9907117c906ce6a4806c835f24c42458948834735e4021416b8c8641c20adc36108fd031686b806c81570d84841409580da0d8400d82eb02b605ac04a848305de02ac81981a31a9a39ec7ef80a2812b031403680950022258c0cf804282d70314036809506c21ce40b5896283470bac1d983b107420d8c00b83a906160c3c6988ebe818b429c257815b00da0bac04a819f03460314399901e818b25c425783b1075224dc25480c51101068e3908e7e833f0274326813a82d71934242840882770d84242840e818b053c57440958022025403680b38f96010a052c0c715cd0256062809500da02cc052806d05d6006c09d90a7053a059449b8357212e0c2c572413b8022010c03682eb053a059449b816b06ad029603682eb018a02541fd801b01460a740b280b3126e0d5c052909702d502ce39b8733131210f44d840a580360fec0518165053a01b41758095014a0ecc1d883a106c6005c1d4893706ae3b541ac8311022634c481c816b047e02cc09d416b861a0ea40088067018a0254475888b1ffa262209dc01d00220d7c0c9804707063e145828b19161604d458f40c587f601b41d8801b0e720bac0b4848305de02ac81981131b5a3b52059c01d03260d8c10e864b0a061664483817d11a1025603685c9012902ae036873905d605a424182ef2066045a04ac13b0a52029411a806d012a068c05580b3121205ac062886c82d7067c76d40c5814a01b404a8739027614a411a81a3015602cc48485e3050a03140b582eb1cf5067e3cd878d036d03161b1835f04f20bdc18690a1061e0c444768527111a067c062806103f206d2059c06d012a0044059827b15ce010a059c7391a9902ae03680950e72310c37c85e307660e84059864b015606fc2d882ee81571ce405583111cba10b480d88c5053a05ac174835681671ce462186f90165068e39c8c430bc60d8c0bc82610342068c325850320e2169c845817d208d06860bc8363121206040be899d11a6192c705413b814a01b404a873918860a5409d817904c2068432581a3121206044ce41a382f2098439c8c430bc61be40d18e5d035e06042168974835f10b447d41a384be422a0d0c1790bc60d8c83885012116060484789a4827701b405285e3046a025439c82950346310c09d81a083470d8c1b08517141e06743258cf28343178c0368739217e0a5462183a117fe40d483889bd0602067483285bb18b61ffc5a6806d20e20c0439c80110752074c3b78c971d523e4c8288cd51bbd04ee2a686f917fe40d4059d0710157110c438842d1d7a25fa04ac0a5046a01b405580950a9a0a4c31980b3027615242f1806d014a02ac04a80b30342067409d863306c605e41308e37046a06cc4ca81811205068604a843d014a0254319806d046a02ac059813b1c0220e4410878d10623504149854d06c6264c0d181af037206ec4c281a10b7606d410985f683770d8c1b0835f142e18ac471866d200906e62dc85fa835f178c1b1836106be1594315866d0cf6388448b88e3060a211c50b41a3814a0254319806d046a02ac059813b05261534325864f130623f40afc1810a9104ee37c8711132502ce2a685e307f60d8439090711886192c32790350e22260c47e83650302253c5ff8565072e10b40598972812b02ac05282350bc601b400880950e420a04838864b0c9e40d4507899d121206045ff8c050baa20fc476824516c60ba4030888d126e429a04ac0ab131a029411a85e300da0d8c1b089bd0dfe310c04a819d0a52057c09d8ccd0ad506761b1835f0602147a0afc0a5046a02ac4c689bd0dfe310c036809506c60d842948555133a04ec31586ad0c9e40d4484818107fa305209dc36306be19b433d9005124a23b41828f9e812b26f42f1806d07660e841b183a90bae145c4d485bb18aa323474685690aca32441c1864b03a6025428140d58cf60c2c16a82ae818b031422589b6818b16fc2e089a68157172403640a791c6086c46440a580da0d8c1b080ab116a19d405388a70c56190c05240a780da02ac45a8311014e1bbc1b183610022010c0b58e7b0d521352055c0a70dde01b405588a7015b01b400882a5008502ae37786fb0dfe22c445782fb052a22ac2b18365113d029e0368c430e721ccc45380a5887a22c204fce8d03d50226118815517bd01b6008804701120d7c86080890022011c1af8fe3015600440218ebd12f622c405680d500da022400e8361133a14c40528179032e027c053896d036e10a43c3898d100635043a087291a4a250c4de84171a75029605680ab1162) (q (ReplayFast.packedGroup 6 0x26340d081b9856206f20dac28305721efc12882151f6d068603b816d188601b447e81430e3a264c1d0801b00ba0bcc803898d0c6a187c33d8917057206f404a806d0276067c04383091a95050e03683a10036017417981a10286245a0d0c16d1886060c03683a10036017417980950cf606846bf416d80da0e8400d805d0dde06e40b5407780da0e8400d805d05e601dc37787030e2a1c5c0dc89b71f1e26c203bc15500da0e8400d805d05e6310c0c180770cea1c74362816d0342050c03683a1003601741798c43030619d4158871b037a24920d0c06d0e3a0e8400d805d05e6025418b8d7c82db01b412a82fd05f221e406e88f2811309a44834077a14e310c0c1808900da0e8400d815500ba0bcc02c836306be19b433d80c502da01dc141814304be248449483310f6a350471086cf11b616e42dd8a17123901de0aa8907121a08dc130884f0ec601da0b6c15500da0e8400d805d05e6401c0d081ed02da24220d0c06d0cf608e2044c15500da0e8400d805d05e6025400883a90d8a190c044890902da249406e85df00ce074407389f082db0a0c4de82b91c9e1ed46a08d270f3e12241f6823f11190226036864303d9006e044806d003605b40da82530c5a1934321864f034208f462141a1842a025403686ef17ca39441208d1b056e0b740f8815505161c545298909034233f2129c01b01120254036801120e208f46218be51a7a0254621866317c908f63089020836b006c044809500da00441af81b520e222748648c430c223ba20dac16d00da190c32688b1087a22820b6c01b012a01b40b68309033e01b4866872f1a9105b600d808900da05b447e80a10c9a190c86640a1812a24d4141821500da0d8c1b0907113260bfc315867b122e0ae419487b90f3206d40508c4317ca0bec453898303023fd20dac5a10b32232462e898282db006c044809500da193c838816d0c1e1834621882717c905b600d806d0c9e025449a808901420bc436140a1a0e2264c17f821506c60d7c37786090c221cbc27e851f131a260c0da89848037025403683b106c60d840b58c4303061a8c00d8d7f0cf6028411e8935122e050c47e8ebf0f9605b211ec06d02d6310c04a818306c20d8c351801b1afe19ec617809500da107c86b832f0472075415c823d08521f2c47c423d8f9623ea0eac931085224ba050c06d011208540b58c43012a060c1b083630d46006c6bf867b0cda1d24321835f014224fc4a4890f060a0754294900516b63e8446e85b9047907564a4893f06c6067427e893b1f4a24e2050c01b02d6310c04a818306c201b41b186a31afe19ec05081d50473107c86b89150852244a0eac16b18860d8403683630d4630bc00d816b188602540c1836100da0d8c3518d7f0cf602843a4864305720aec11c8089003608540b58c43012a060c1b0806d06c61a8c6bf866d0cf602840aa80c503aa094c42c828d06621ed46a08269921a09861b1835f1c421b3c46c85b90b76285c481425386be05645f38f951621075603687cb003601b40dbc41f21ae0cba050c06d02d6310c04a87490c860d841b186a3126a245c0a188fd0f96028420f832e82870ae4617401b828601b4838864f06c205ac62183630d46060c33a89ef07620ea400d81b7094a075408b8ebd014507561d883a9094a025475e816c836f0d84044816b188601b41b180950d46060c33a89ef036e05b40658dff1c8106de03690710c9e02541d8801b022e3afc0518e9d019e0c5c41b8dba828701b404490710c9e0d840b58c4306c61a8c0c1867513de004418e81b70dda20fc0088fb50286045a0dbc25300da022410a90710c9e18b41b0816b18860d8c35181830cea27bc38d801b01ba098408b8087014606dc0ea4261803605640928a9884a701b41b0816b18860d8c04a86a3030619d44f7871b03e324d44a1843d125d05ae04a806d03a605ac0dd41839d1a01b2044c06d0306310c7468183188602240f881ef04a5097e04a806d086a08dc2ef89208113060c621806d1d1a022212ac06d0c96190c32789011212241c11b8fea8473241c3e580a104a90226036808905e607ba044c08904c23092109c909058a234a0f6c19f036d071631988f8836b0a3c11c81b4818b0bfc17c8928811301b400880b304be01b41b1801d0326022410e864b04d10226044818304be0314135801d0326310c036871d0e5e02541b081ed022a084c217861f0d5609b4409816d193a09c44e4849d038a2c5a138c8d3118610b446241ed83da310a109c183018a09ac621806d00220d7c13682131e5d09b604480111c82010a135c0890036032c05142698b32140a12fc25f00d90286050813a84bf0bcc68742138c163ba20e2c1c91629060e04a806d003a1bbc0d98be50cea39240dd81b91ca21af40cc80a7127222fc47a88dd0306086c5fb40a780da02545f281bb1ca241c405387151212234c11581c4814f01b446480a711fa07160e282c50d6e30820ddd041126a250c388893e83730bcc68d41b380da190c37780110366010a044c09500da06e40dd86ef20e22f940448d490611022603686ef042602548388be504da097c86482fb04d212f4044426980da260c134826a84db0bec00e85af17b6346a135cbc9030223f41788ecc84d308841189085112d097e04a80110522010a109c09500da41c40e9c42b218e) (ReplayFast.packedGroup 6 0x1cd40c1801b05fe01dc147801100da005c39a86ef012a022404f884d10a220d46828acb066214cc0508920813f006c17f8077051e004400b806d0e6a1bbc1af809f1242028419887b9106a136456540a1829a0374445409f80ee006c17f828f00221bbc2dd85330da62b2c244883b1a0a0cc40a2801700da120c2674089803601dc1478011002e01b438f87350dde241c4798533013e022430d865d10763414198814d01ba21e204fc28f109a214441a8d050cba0cc4319815111f240bc42c409580360bfc03b80110a0e005c03687310e6a1bbc339809f120e0254130409f851e0d8c15c87bf16661ee429484990f32192c28081790f6d0256147884d10a220d468287bf0662241c0a8853310b2197481781c480ef004400d801700da1c7c39887350dde26c44de82370b760bfc03b8909012a24943398edd0f7d025600d801700da1cc403b871f137a004439a89b1046e141c377836306c219ec04a85df11da18ac3258499100e267204ac67b12120a0c17f86ef06c60d8410988d306561ee43cc8c5d199a267203bc01700da1c7c39889bd00221cd44d885bb003608dc377836306c2193c03b81f9124901de17f86730d9e214468280a1051622c2008c01b002e01b438f87310e6a1bbc1b1835f002226c44de89a9046e0bfc04a866d0cf6249404f890911620a2c03b80a1866205443e5886c812b005c036873100220d8c1b080951212193c3154095802e01b439880111352006c39a89b1046e1c7c4de86ef06c60d84126809f124a1a8c746862b0c96267404a85df0426400446940958022005c03687310c96267400d8735136208dc38f89bd012a0ecc1d485dd11da16fc81a824911620604605409f85fe0d8c1af87bf0ce601de3da8d411df61b3c7ce88ec8023005c036871f0e6a1bbc00889a7033a14a403b89070c6a2b2c419883b0f2e3414050806d002e1cd4483801b0dde0d8c1b086a31d1a18ac325899918ba23440da89210bbe027a050c01b002e01b439a86ef012a19ec490829b0f7d01de03680170e6a1c7c0ce8529003626dc17f828f0dde02541b1836106be193c315866d0d4201dc418883b1a823414367801d0b72285c21a40778cba18cc502896a803b0cc40a887cb10d5004600d801700da1c7c39a86ef00ee029c05080b302d60074486889905fe0044480887b1fd620c40a68d4110f2022406e867311e500460089052803b05ac00d828f00da1bbc1b183610c6a2b2c41d8d050f7e00743258e8d0c56140c33d81790a92226a00ec6ef159620cc3cb80b302d6006c00b806d0e621cd404a83a1003a065c2b5838302be0174125821d1232342c58a82c51dd6120c603415f82d6006c3778acb107634143df8635051e01b404f85df1136057c48d409f803a065c00b806d0e6a02541b1836104921a8c04f416b846e006a059c06d002e1cd404a829b002e01b438f801b0c9e0d8c1b0862b0cf6031414786ef016620c441d8d411a0a0cc4327836306c218ac33d80c50cda0d7c0a887cb10e238843678f9d10ad04ee04a806d0f960782059c06d0c9e0d8c1b0862b0d42006c14786ef0022332c32e8633140a414c4b340a180ee006c147801700da1c7c37789ad046e0bfc050890301660cc43dc88350cba18cc0ad8968814f01dc00d828f002e01b438f87350dde06744d6823705fe0284481864f014e20ec6828331016705443e58868814f1bbc1b18ccb0cba265431984fd12d21ac486b40a1851e2b2c599883b0572341448e833101ba05344444077802e01b438f87350a5215340ce88ac8037025403680170e62250c1b1836100ee18ac350801b0886435203bc6ef012a005c036873112861cd449f864f11ea192c49c82890a7e18b414d815f1139006e86b892e802f01dc04a801700da06cc5f2894320e219340de4017802e0d8c1d9801b012a01dc1d483a100da04ec1928d3102d60adc37780a700ba040405987ff04762afc79b819f142202843038be5041e0682059c32506462f42053c01706c60ecc00d809500ee0ea41d0806d027634c40b582b70dde00740b680a7016634545f286751a1a07bc0cc41a183a21c5421140b380da007400890d10166065a053c16d002e0d8c1d9801b012a01dc1d483a100da04ec69882b70dde0d840f9819f014e40ac32186bf0c56412433d82c5117905b600b83630766006c04a807707520e84036813b1a6205ac15b86ef02da067c0508be500da394404a8f148143005c1b183b3003601dc1d483a100da04ec1928d3102d60adc1b086430d7e18ac824867b05724314050419f9d9a34520b6c01706c60ecc00d809500ee0ea41d0806d1a6205ac377801d206a41c47718be48277006c036836306c21aa46174077803601b41b1836118861ab4350862a803701b400d864f0f9641c40db401b80da0e8400d805d05e6025403b813b1292050c0b6809500ee01b41d0801b00ba0bcc09d89490286250c33a81b88307025414d416d8b4206ec0c18c42828719d43218db88277025403b89350742006c02e806d07620ea436481430b42074c62186ab083e128c0d7813a82871b2404a8077126a01b41d0801b00ba0bcc1d883a9083e128c0d781430c3e04ee04a806d003605b409d819f01f20c245f5416d812a075449a414380da025415881d480ef01b41d0801b00ba0bcc03b88fd02da310c0c18143200e))) (q (q (ReplayFast.packedGroup 6 0x3d645b7417f82fe04520f9c235011d05fe004817d079617fc2b883c303d23e442d884e5070a32ea0bec18b15f1002600485ff02fa002467082e882fb07647cb8d4f048a0c34052400980120b6c17681df00120b6c17681dd0ae217fc772805f049609140fd8ec9066a07cc58d8b4116222d2c0fe84c109aa3de42058b0314aa3d4c4ff80c102fa05fc61441f38a5207ca176c1e701290b6e0048f8905b60022174c20f18490b8e0388c2485c303fc59442db984a03fc107c0711651002600481df041e0b56612823980e62f4a107c00901f204040738c2f187208161c282a48013017c0048ac083e7017c0d6c3850edd00260048b2900be17fc294876f0706054665e804b0ba603240688cb303fa06b2004c009012b123421f4009812a1f44617802f07ae07cc1f2800901ca0e141028b4116362c241fe802b08ae0da401d87c1097a1f345a5823906f100260f980950fa230bc0a880091032081459a8b4116362d2c5258323041e1f22004c1510fa230bc01780091682409458440098052013c03882dd00b630146268bb50eae1d64201875f00f21d9c00441f3812a07ca102c07105ba3d3c62641f3805e07cc0178071189a239462741f3968223945a141bb86461a446bb87b103e502560dd848d166a02545ee41bb837603f416d409f813e01c416a409f989e2ed404f8c2a83770f2c02f85ff0ae20f940dd8d61098e07a45b489f50b6215542b082050f861db480c8b4a85b703ac0a88c2f070a0b6c0df89f505ba0b5616a8b4285bb01c40e68c0485b70b6c77e8b4285b700a477e8b1b1612093c03c8401139e1d9404842d596122d2c04fc459013d05465808071171d05260a88148826b0e1409a42d1870a00ea09fc101027d0b3e66480a8859b01640c542cb96e6196c5bc42c59ba2062a04ac2c5180a374404a42c580b205e40c58094840704bc400419d833a080a06fc18101be094a15dc25316ce037e07f83cf01be07520fcce751685024e0fc87ed0fd21a1c3c2876717ae139404942b196aa060458042ad83862ff2152cbb1203a2e3214ec4ef044e2aac7878aac85372ae46ee429982260a4602b807d003d08162ed8987041105ce1488b38813300ac01d403982e6015401c8f3f0132065a0bbc81707d2015401c8177013200420bbc197024e3c1c75c4127832e3c1c50640df87d201540188e631ac6081406f81111bce049c0bb801f052b0fdc042429383822ff2148c27919fe261a147c3cf00b90a36688824a8517032c732412180620482144c1e31e890a161fe84e706cd0a0e2b886010bad09ae0f1826a849b0f2c300824c850315cc2c6416b82d60eb40ac8d64815702ac699427187fe3f62136c1231cd109ae3008e8484d30c7445c426180f2024212fc10303d108e636e8238825704ac03240838106038a12ac6e30bb9094e0f3811084a30e64774419d87ca067210bc21714b106a60f18dc88067003c01981a90325067623385790369062e1e585710bfe05440ea819d108a062a078caff01e22c1a126c5711b7d084e1098c2b064a308211fc0531c4a0f9c08380311b32082c13a81a5047b07b4021423b88ba0f9c0da4093804e070404942398a0e2b8a10ec24f0005084e1908326841f1ebc0f9420387ca331c0da41f988a211da0f9c1c1049e1a44166418b8d7616b2008c011031507c60088d6c83df00442ca40b5802202d20f6c0110b21078600889a283ab00445fa41d3802239820e8c0111c0d07160088dd6837b004433b41bb8022390a0dcc011198906de0088410836b00441dd41b3802232aa00fc011003d06be36e84ce835b129c41641a783c63a2a0d0c0311c52010c70682571bb102960ec84f71c3e3c2c0528c9e833f00140ec860d09ee353c1228abd1969067600885ff07962fd41db81e91c79061e3f78366827f004407a83e91c4e00c46e380531cc204fc0c1c0b1008506060088dc7079e037c5fa416d8d060aca0b5c60b1b81057e1fb8e9a82b71fa43b38002829b00442b883cf17ea17fc1f480531cc205341db851117ae37046a88ae282a318346c28511029905260ec8e1f1dbe18340a482030f210536008857107d201541e58adb1b9505261f485ff0ae2387c10181d90bba090c33a8f4b0e42342209dc7671b9d03761f983f51bd61482062c6511021024e1278dcf030d023e1fe84011721000e0498003011d02ce3e18210815b02b4059807100d62d7a059cbdd015b01bc03a8e5b16d502ae00881a7035a007a053c01106362e2a050c4530f9d027e08f84b707b502560378b6a811328f451d853113c901de13b8da080db12f460a401d89ee0e3a00dc62f051e2a0432e4017870a31c2008c017015a01b400b87350e6200440449037013e006c03b828f0dde025417f80a10662052409d8633003a16ec3de40a18f6a35043dc883500360bfc03b828f002201b400b87350dde197430d86330d9e16ec055409f80da005c39a8182812b022400d8077051e005c036871f0e6a1bbc4db8237012a027c41d8d05066205443e58870813f01dc008801700da1c7c39a89b70a66006c14786ef0cba18cc0ad8970812b01b400d80170e3e0bf404a80c4811301dc008801b002e01b438f87350dde02244db890d0a6608dc565883b1a0a1efc494809f05fa025204fcacb107634143df8929051e0cc40a6809581ba224a044c06d002e) (ReplayFast.packedGroup 6 0x17720c2c18516890c561f0830b0dc601ea185c31d06321772184c76f16890c1e01b89b2860b009c0ec860304950b3e01380cd059d0c061f780bc85ff00540c942fd9db2339c56c86fd1535080630182011c621b7c68342cf85fa044a03dc3e10bae0dec256400d801a006403d819304b209fc0fe8b92813b027417d42c9859e288c1648a7b057e2a2217ec027019a0bf20a3cf1d1e522bb40a3870515590bf608b805707c2009c0ec807d11fe091c17e82591be90bf61f0802703b2091c01b829100ae01f447f82fb006e027604e804285f7369474e8d72859f0c7c5398a22848f180c1008e310622091a157c4e9059d0a4e6ff8ee7055d097e2b88601102e367a0dcc46d1bd504fe2508380804f009c09f8b29037201d417c8026837306e45e9829304be009a0dcc027000a06e45e58c05163630546f383c7182e0ab401282fa83730a4c01382f90fa22ca45e981c3005614546f381b918f6320c17dc05b1f021d6a0dccc3903860bec76b838303710bee0e184e90ebe2e3217cc0051849097e02a8515006200141f48d6504be3372152cfd100cd097e6c58287079615c44eb83811a62397c12f8e46804f0a9401381df04d9062e5a2865b1695025604a818a8277008c1ff813a859f0b3c63342e3877e0b8a179c4df07010a960138ac0815300240484027815203fc07c810101ce077c1498515185e009c5ff8c15170a0bbc5d74027854a31ec5dd8b97189a13a403c8401004d0a9661e838905490bbe1c4901c85d301c45aa42e398ce1fac73b41c1985631347818c4e830b31ec6478f0319050366201900e81530364081829301b2145461781c105e602a4171818516c50b8e617816f18a20ac60388b7281532c6c5a28b35169613a41c481b10cb617d42a7880b0efe02a407e8b0083830a4c06c90130a2a0bb41778b2907863e440e0811f16e5070601283c300b61d643ee8fd302fe2e1208fcc83177e047c796417f871206e206cc2930a2a03640e08af916c62dcc17483c3071213a40bf8b6a83830364149851503820ac417187d116362d1459a8b41169613a40d885f507120ff432d874f06cd0ac617480d8838306041588b290a2a0704012838900e2313462783fd08a60bde258803a856318047b840d98526145461780d915f22d8c5b9816f871207340dc40d9985e0a4c28a8037056203641e1816f038301c4628416f82de06160388c0482df13a40e682f681b32c6c5a28b35168200ac27481b103820e241fe87d106d62adc0c287c10f8e093c003816f1962334458082911612115c73680d885632ca461e8f9107860ac417b84e9170a0e2477e42b19ae20e0c15842f7871232ea179c1e913e90bbe30183e1006e15c40e98013002a0bbc0648129007d0bbe3eb8e1503fa1472176c03710850ba63018f7085bb010413f42d583822c8a149c009186d091667f85d88123361c623400986e202440048e16806700cc774409181220914136c2d516cd091604881df158102467198b67048a024406682e2848b06ac0484119899204620d5cce1165104661f285710c0239ac36e828303563cd410440df880600a401d40918122037c07f82dd07d200241b8826d1bce359408c82e9048a301458d8b85175e305c15683c3107909161f48d650232379c1368c251652070c1e182451e59037e0488293020203e406f429385ba00246128b29185e0a4c61e824517f90ba61c68ed685bb001404842b19f221f4c0dc8bfc81230024158809085b702d413f42b181960dc4732413b849e113406d813b0eb1024604886031ee202440ef8009056230f45948f9116520e1c77e42b197362e145808b81048b0e1c0dcc4e902fb0f0c65d4091801205f407380ff01f206e2013c027049e02a43c18090837304046178c39187a0e1c15241a1869213320c0c6010d66293a0becb29001205f43e882e316e62dac5b1838709d205fe0e18cba82fb00240818371051630bc5948025078605f45b98b6b16c62d540d88387038213a4818417d878601c416e8c0518a213a41c38cba82a3078c76141318b56024e0de8d08801317fc049800903b23e5c6a7824504020292004c09319c200240a8818b07d201a46e8803100ce3aa409881a1022d05460048e3316cd024e04981df000a2b0404980090bfe05441c1800503be14a43b78af6812700242ff817d02fe0f3c07a80ed00ba03cc0df8c2f0ae20f3c0dc80e7030201645b18b5f16d62dc41588b6f06423a64201824f077e024a0bfcc2502fe01a41f480311d5238340be817f05761f444fb826d00120b345888b4308820ac2166c07517a50aee1e5846303a905fe0bf83710012062c0be8af916c62dac5b781c31e923bac0728b5482ff00240c580eb02fb0aec0f3817f001205f40c5810f07d200c475480691c190aee15d82cd027f0fa409f80df00d2389c70642cd80122d9a15dc17f02fa044a0c5ccd716d505f60bf818b00122dac657817c83f3073477e417f801205fc7778b6682ff0dc400482bb02fe0b343e882db1bce0ba45848b4103f22c02174c2e9055a3092174c3e91aca04640348cfb1bce32cc025838305d23bac5fc8b9885d32e5c5dd883d18f10b6e5b58af916c62d545b781c3070a3baa166c5ff0ae205f416683c307961aec2d684e5190e06fc7a48cba8577002407c8101057505fe004817f1dde2be461780fd16d6)) (q (ReplayFast.packedGroup 6 0xe0c11287d108f63132020ccd900f9003601384fb07c2015c2b883a30b36169400680690082360426a86dd1b8603bc33480bd068e09bc04e807b1c1e34ba077c00d00d2009c02b83a30b36169402084d509f60d0c09280bc808315c401b804700860c540b08cb300f6125c020407d84ae0d0406882a280d315c42cd8057001a009c034807d0746078c1f08037008e010c18a80ef01a609fc0b88ea081df1074740407d804e015c0068069006e16941e784fb03c6138c13a82731d5e095c4d982f500fa0bec0778f2a80fb0bd42058175021e1fd47448cee80d30e8c1d383e103020334101812d19b21b8474d84190082129465981b9025209fc1a082a2801b015c11b800d0342133a006c02709f60a4c334857107c2166c11b8de30b4a0e8c1d382c9001a0d6c3a1807d0dae00640b88e9b04fe106c1fc8f790815003616482930ae20f842cd82371bc6009c01b84fb00ae078c002806904b600347508e9f04fe0bec063830101de04f2034c02700ae0a4c11b8005059213ec1e783a709c6212c15381ed003201a2164c02700ae15c41f0859b046e378c159c03703c60aae021829d81922b9c74f8cb285270c1c11bc0270b4a166c1d183a709f6015c1498669046e1334267874501f601f436b86df081600640b88e9b1bee09fa11bc29d004e13ec14980570cd2166c2d2874b1ab20d741d383e103c60adc2b882ab1856089c425823704b6031c74f82f504fe33ac7734237985605e40f6818f046e0a42155c02700ae166c0f1824a853b009c27d829300ae19a42cd85a50e9635641ae80cd053330ac0f18227045e08dc5164293806e0a4c3eb84ce8527009c2d2859b09f60a4c14ac1250e95089e54d8a3f044e281a149c0270526015c0f185a504ae0bd4139859b079e0f842b88ceb19b20c5c1518e33019e05d42e7429380ae009c2cd8e8285232a7453b89f31536153448c426385ae0b1a0f9c227185504fe1f0841908ca129440d84a3001604fa0f0c465149906e612b818f05b504b62cd83a307c215c46e187f50bba04b469741af896a2fca0b6c4bb09662fa20afc0150b5e262a08ac4ef064e27e408a829d044e3c343838aae822b31342598c4e80fb1b5c36f8e9b1be6007c04083f505b901a608782d31ea1015e0138ce1004e138c03484fb00fa015c2cd80830229038e0b2884a80af01a403e82cf00ae038a092ca011095015e01b802709f6138c2b88e330fae098c425811502b2020c1d185a900ad038e03e811681c300dc00f815f1bd5028e0e882951bd5015e02b8f210555027601b804880fb01f401b82cf013a18044218358813b0f8401b85711bc60bb40d1407d806e009c03482cf00fa063c021884303c2015404a407d806e009c03484fb09c6038403e859b0b32020c08980cb01c6004c0518a0505660272071cdeb02da027203ec027006e15c4271806909f6038474f807d1086044a04ec2c9185d01f61f08037052201f4192809c81c306344218298817b1d2c0d787448137106c05e408380ae06e2034c09b006e045c3eb80691a42020c33580e3024901a6013809b022a03840cd406787c2019c754806881c304942d080270106026c02b80e1006e010c2058a0306c504961f08037004e020c04d82cf0ae2045c08a8e330fae015c0f983a51c7a049414941f3810600dc04d81170fae19ac1f08145022a0b3c0df81f31a42010c023816502ce0e0c1a8835d1ab239bc1bd8a0d06c107ce01381bf022e102c08a8057006e38cc0a28c2f0ae2010c0238c4502ca05640b38383055611a46ac8351061627cc54a81f315350c2e2058323011e2b343898ace81c7010c023816502b2059c1c180e281c3009c01b80110086038404b41b7806e0f842e581b70701024e2d0859f0126066a092c571061604940918e451b8634bc2ee4083804e212c04d81170192020c19e8ae71e4d020e04d86011096009c08b811502ce056419686ab0d3e020a03bc0771d450cb63008def0e961d1c76986df0dae31147cc42c3950e29e41608aa6852734840cc80190555020e27183e10ae211b43158293010507060e08b3481c7026c20581150c020b3c013836301c23b3c6e980e31bfe3b2c6ac8327065a0b0c19940e180ae15c42d1801101c2206a1b1c05709c615c40cd86570b4611b440d4361897a31ea155c3e111fe038c6ff82930bba0aac104435f87c20c2c417435d95420d7456f8713153d0d76386870b0e0a2a721a8d00919023bac5d04333974e2d3c7758c94858727941618a3a8663290c520870914590cbe4f689f314120b64505432da0162cc2195c0251df10ca63e88bc519023f345a5409b85da026a163c46709fd04fe1f085cb027d026e163809a864f28d47868adf0dee2a7204dc09b064e0b3c19485cf01290ca60138259006e01a404a4327864e0b1e167803707c23aa404a406987c2371403485cd1d29026e01b8843013505060a082c7184a0ca411b853f12810ca649e82b912090ac662882b11689026e1f08571013600dc18588b9059e025204dc0370652026c021432985da0c9a112c225045e08ac10d8a5a844b08945108221145d089611b822514390b1e48f853f12450af615e8a1315210af615e82c705822a1215eca71057a29da193c11300ae009c03e88ff006e0274148432586163d441558292863f071c594431980d236d218bcdc30412) (ReplayFast.packedGroup 6 0x242086c82719ee190c0a8819b0d8216ac0f840118146002400680270c060764002819503363c1c4138a0d1e320042077c219042e27ca054c0270146003400a80a901c3168412840a98146003400a80270ae2034c05480e107d203bc0878dc31c62175c29182070c42189401c86c105760432087ce45063a0c6c0bd40ef83c60a243538e49033503862b88027014600fc069c3cf1f1502a6719803f860a00fa051c5710012003400a85a5004e13cc27d80a3033a015405480d30121028e013800d001200542cc80d30b4a028c06ec57107d207540b9901081a7379400a40cf9bfa1f5a063c0311bce04e4058c35902a20d6a054c57100a60f3c0ce40a399c2024204dcf3f1c31025e13c8311061a0912047c4a71dd102266f1834f063102061a380bc80cf00c40c14057904e0e345018ea6802b009c670800d1c2e005200cc0191859005600a803f801a02a2019c3230585006661181c7164d005600680270ae2180c0ec8cad074a13cc12580130bb63c1c2918a15032609f41c68ae70089004e01381d9001a00ca008c76f167d003628a800d0022074c01380150d4a1ad4009845d09c618ac2428e08802b003400881d300aa0f2c0138abb00a6025400683cb004e2aec00881d300aa00dc3eb8015023205643d940159ac2131c08183cb004e2aec0e98d7b06aa262c62140118022006401b800d07c2009c2b88015007e18044fa8de303c6068a01fc027001a0f2c271857106b20a2408584fb0b8a075404a401581c6004600c801100aa014c04a8067004e004400a803f0b3216840ca403f806e00340338027007e004480989f10d6200643eb8d7b00ae120c07e876d1a4230d40a08c8e80af009c00a80370b4e015a033c01100a6015400c8095001a019c3008027049a13ec265829480d3408c5a54067804e00fc008805500a601a40338015006e065c454804280d3006404a4067804e13ec008803f0cc6019c2ce89451885019e0138015006e015e3eb88431bb9004600c83e1006e009c00690130796138c2b88d311036118422f8e9b0b5a004402b82a504ee019a02bc46108be3a6c1818094802300341e5857107c200dc01384e31a62206c230845f1d3616d412685c5007e404c3eb866b00ae004404b804280af003423e8656808312dc627403f8032009c00683cb09c615c4144810b09f617140ea8103012900661f08037004e003480983cb09c615c430181d903be3f3c00280cd1b662aec00c8243027a13ec3528d310c56004c00a803f03fa3774063809a807f00546af810c80330f2c1f085710c0607647e78db31bc627d427d835709c60a5c2e282ff1b15003601f827304f600640068037004e015c0d48d1c807f009c02b800d0032078c55e83e1006e05440cd827f03ce010c05882f1074a180c04a4019804e015c0f1800d04d6138c07d80410816020c03e806900320f84371812f007e18ac20c8f82807f15c435382a9058d00660f18abd09c615c4659827f025200fc00c8081033203bc3154083904e066a03dc21b011d01a612e86b70cad0106013803700ae078c0068abd00820cdc7174041804e003402b81e3033615c402082f10b690106013800d00ae078c0cd82f100820ef4013800d00ae06a41358d59099a078c0cd882707c200dc06680ff028a15ec1d2808319d6172c18d8ea507020e0c209807b00d202fc4f487c5171d020e6ac84cd104e051408a8c2b05ae0cbc114823114590106013805703c60034020407b866202241994069881601a410c808f15a22b3c16c8a8c80d32a7454a84431389010601b8027157a38ba006c02700ae078c0068ab9008201ec26a806880f7015c020807b010609ec1398335061e20bc07080371a3902760d7816d0b122faa041c02700ae078c0068ab900f6010401b808313660d6a041c02700ae003403d82eb157501ee013805703c6003455c804109a2138c27d808307c20adc2b88cd91ab2033c03d827b048e027435385991d360d7c4c380a30eda37ac06e83f10ff6034c070c1050129028e74d8cd91856089c0518933045a231a051c4e302f237ac07080dd07e2063c4fe8233052102761f0802700ae078c00680411572138c27d808319b201ec123827b1ab2134401b8e47013a06dc08a810f01460bd2087c3e1004e015c0f18247001a2ae46158d5900821344092407b804e138c27d8083019e078c1f080370ae201ec35385991c963a6c6e185dd04fe020402e824b062e0ee40ea81d107e23a74087407b804e138c27d8083019e078c55c8d5909a200dc55d8e4700f6027412d818f0479033e12b82a3019e33840874041801a015c020802703c615c40f0881b002600540c98ea10816382474d80ef8d4e098a034c1e30ae2078440d8015032601a42cc813f04c63a6a034c2f10b65010602b8041066e0acc0134041804e015c0f1800d157213340348599004e015c0f1800d1572356427d80410cca03342718083006e02740db8327185603bc13d812d0147096c051412d9ab20bd4092c31313d103be06681e3157230ac01b8e3309c613ec041807b04b6028c13e820913d102764638933114a057c0f9407b83c6064c17a8015056a1a0c6f54069804e015c0f1800d0ae216cc3538e9b00ae00342b8802703c616cc3438ab91ab213ec1f080410cca00dc06680ff09ca0a643b682fd1bd639141f9831b06fa)))) (q (q (ReplayFast.packedGroup 6 0x5200fc1d9010638d200acd59099a0bf2008c00d002213dc00f83cb0b5a19f42b983b5004e069c76f8c43002a00b42b281470f86149a016cdd51bfa1f5c02189eb1d81007e0088e8b001a3b7c10681e5037e069c6178c431ab213340e0801f0bda023a00fca63043e281a00ac38b006e3df40248ac501a2303464e4011802a040400a83cb0022003400f802d0f86019c1f58525010a015c7f38089013a0e3429a80eb01223c6404f8b72813b165c774800b0369022600f801507960044016808500ae1f0c00680670a4a02a41d285b30aea03141c6816902ca10c2042c3cb076a118422f8e9b0b59019e071801e80af05a4243402d803e00441a5802d071a076465e828b1bb900b60ec801f067200dc155401f988600541e5800d005a051c4a286eb0cfa1b947df827b0b5a03ac313861f0c4a06340e283eb006e007c4218084805b015c006802c802b3384008801500ce02243e1800d042214940488c2f188602f40df809c817b1f0c0068211074a02f41aa830f01de01f45958185038e3142077cb6718721a4423740bd852e02c61ba87d6813b07040c285f5011e10dc2848a66811f2d240388b768113019c0ec808386720d2c00c406799c20054008806700ae00340df83eb185e310c0a389450dd619f437282790cfe14940da85a9141a061202bccd900ad01f62f585f518a9019e006824b00ce3bd41128c2480cf092c0418147185600341068224802b00dc77f800d002a00b40ec820d1ab213341ae8c2b202a08d44f3402d99b2009c4138037032e1414331866b0702188c13b8420804f0e7c7bf4015801a0e9427d824b0cc63564266835d1856089c10680ef145a088c50f401180220cdc0f180150682129c14e8eb08023078c07f8015002200341ca83a509f61394033827b04e608343328f11004e051c4a28dbb0dca3efc17a8627077a03a40c78085003e00b40488225171e3c64014836b0f821f340ae837880cf0054033807d011d019e0f183a509f61994757800f1dd100560818014804f08946154019853a327a00ac1e3002a0d0419b8df30555005600881e3074a13ec3318d59099a0d7414c401183c63192006c00d0022009c00a8019001204346d489f70225006600a8de7001100362b880110bfe00540048019004e0b7c715800c80330fa41038254801b13dc0a8827e8013004400a85ff0ae20fa40868027029213c46d484f70012378c006826b00321aac34f862b00ce0d4c14b819b0b5607542358112803300440138015029213dc006826b0bfe15c41f480091bc60434745806706a63fb414f8dfd099e006412f40678ae200442ff800d002a0fa40448008801b00442ff80150012009c0a484f701610026008801507d2043401384f700ce00241358031001a050c00cc5d519b9003600880150bfe0fa408680091c66133c14181190e9100260338011002a003400485ff07d20434013814905be01546d484f71c6602745f384d1021e38c410380bd0032084c51685ab026206f40cb8d6705f6045a05ec6a71c9238a2033c027002200541f485710bfe043416f8121102e38cc05e866100ce09fa090c027002200541f482df09ee0484018804300ce09a466e827f05421752090c0110bfe00340048121028e31d2090c01500220fa457181198ab6365a00ac00d001200542b88011004e0f2c3fb8da90121005600880271b5200240068015012104561df8e76821b053416240e1878a0a1206ec4bf04e1034e002812080371c2400d40cd80a20992041ccd90105031e1e1832a8157073416a40a989e60a02052c3bf08e9028e1e28586812f0f04415407f809e1f6a01fc3c71f99005600a8027002213dc0ec8edf1c3e3c4c17282010022009c70f8edf014a348a01cc4c31729005600880271b5200fa009c1670095004603f80390026009c00886010ae2002400680150d661aac6378031141a049c783819502ee263c021403980fe003400a80110d66180401385710e36004c1f488171b86175c7838523032e00e47694013801200342b880270022180403f80d3002501fe0138ce100fd024e1df818680ff004400a85a5004e13cc35586b30d6201fc0ea8e3308da044a03fc00d0012004e048802703b2003400a80110c0215c40498721002636dc2eb8f070329004e0498011001a005439085710c0240441d785a5004e0d3419d81d90d3e3a6c00984a70bb202ac783807f0535024e01381d9002218041254011804e33840068015004e024c04b805503a60334070800d002a025c049805503a603340138011015202c2049c011002a009c04b80550152024c05180c68127009c00680150022025c05483e900aa033404980b187d215c46f18e330161024e2d0819b05ca024a066c5990b4a0372054c60303b239e204bc009001a025c04840a38ae213cc27d85a50339025e04b83e50022003400a80270ae2180c0ec8de3019a004c66a85db1e0e064a04bc009001a02440088015004e15c430181d9019a025c6db819b1bc6335204bc02703b2180c008800d002a025c7228cd503263c1c00985d88023009c67080a9014600240068015004e00441e586bb03a636cc00c8c751af60e3478c88c1125625642d0871312a9004605480a30012003400a8027002201540868c6f07ca04542d0809305e2066a08aca0d024e3c1c0ca81e302610046004800d0022) (q (ReplayFast.packedGroup 6 0x39c61780510d0e02646388bb9172a115c80e80d9070613942758b69182209cc0238d211bf902661df84c901ce379c5c683850d8e36f45e08b590f821f1c0b187cd19a22f0c60180b908f101461df8c2f099201446388bb9172a1a5422b901d00f200a45688479088e3842028c3bf185e13246f3805101320e143638bc102c605945d58bc281330efc6178f650d8e36f45e08b590f821a543e68ad11c26274a028c3bf173a2dec5aa869500a2115c1c283d701062b542be8186811b111c046404d809a3092041c3fd073901360268b2880cf0ff41c484e7030d00e60e5802507921d6401c87dd17b231ca026c0011bce028201cc75d095617a44ea4009806e08347da85ce8003002408080f901ce000401b8c391c5a2e3461d84b11ce6037a000c001001203fc617810101f233840738020804f093c5fe4021987238b40138021186d009e5de8b991ebe4072010c4b100420ffc01482d080432e141fe8385013100260048b28803b00c41c585188013309405680b100120004621801d09ee05ac414401d89960f2c3588103004230bc27281c70f020fec4228486801302c40568009191231e47778b9908163aac1fe8f5f18da3bac7ac822f045630bc1a48a96801302c40568001001200746498d5919020f641fe80271e2e0ca2013c453009a03947488ba100ce0e7c0df80a4803b00740418eef1b2e20a41c180bf004e2e5c5dd840118bd009e01283fd05ed007601880550246039474885cf08160e7c1d5803909ee20a400e87d71b6e009c0ff81e30d563484622809a8073048c2e7803918723d6405ec0e9185d00e601c81c3182102ce1c1837f1e3102c67b180ad984a02860388b66813f380c3b980c2810b041c5c7403f87120382000cc2500d602145ba803f010a00040808fa2810b0214035826c810b000408083c100d630ec0428eab012203f404f8b0115f235d4525409f839601c47a48b52810b0004080806b010a2be45b981cb09ce0e240be4085800201f6080820e807f01cc5f74001987e30e4000806b04722d9a000c06b007e30ec0008eab01fe30bc04f8b7307fa17c4273807d0109027e0508f6f013d028e07f8c2e814317c461e40019876114c035803f01fe30bc34a80a100022db2050c0ff185e1a541e08041186d027e07f8c2f0d2a114c1e08b5d101e20547a38cd1072502761c289e0812b0ff468187eb010901f66ae8b5c80033d241fe84b1010a3a3c00087e4808300bc02783d3070a273c0508ddb072500fe594806b008230ec04880ad00e22dbc04a807107a61f3403e8f4906ee00fa04ac7c117b1010661d803700d60254594803f839601c45b7804107fa12c46b880e5070600fc5ac4039967a00e463540899f523fc2042c453078a12c434a847280fb105c5b6406789862e8202bc07116dd01065aa84c316dd00ce20180a31b7900860f483a4802b30ec010801f00660f0c00a403381d6008200ac021002a007e0808b28802b0084020807d0bda0f643658015004a019c00686ef079630bc0e38057064601345d8845900b61d5c3d2856d003e1bac6dd8ac91a5209cc01981910b59007e10a8aa900621f5c00f40678206008635c807d004201042f686cb187230bc259871910a635bc7ae402185c2010403e8015004230bc0e38066804303a40418c390bda1b2c377800d0966012456e80fb02d22e34554822b0041020e7168459177501f617c801480cf3c0c61c40579f7e2922024c6eb1dea04aa010c02119a60452020c00d1881007e7d48354802b30ec00a80410092007c2f686cb086e1bbc00680ff185e0c8c02b8ef501662aa202bca6d1592296a024c041002a1bbc0068c5500223074080800d18fe0efc07f8c2f037603e45cf404196ce083c00fcc25002b077c594800d003e040c3778011185e00941e180410a521dbc1c18049002a012c7b484dd017e019c075844d0eb21d9c02b8bbd1b122e6202bc6cb00fa2d5425b824f00ad01f6365844d0eae1f5425b849500ae093c5bd406787862e7c200844d1bd20872024c5290ede0e0c1e18c2f182e2d8c7b48b851e0a208c0758bae80832d9c00f810300820f0c0338309009201ee1c180cb1e760112033c1030059012661781cd01d6047a020c00d0dde004400f83cb0092307460b8bff0d9617ac020405780262a0a024c67d0dca34a450d40418cb62bbc3c9866b1ee6092200fcb290fa21bbc008801f18f2305c0208f89185e356434883fd13b101063778011003e305c6418f71005b05bc617401f8dde00447b88c2f18723c14781401595923bd4124401199c2310c00a80fd002a032c0088067003e00b402080fb067e012412c84cd06aa09ec6768ad68093032c6074041802a0044006804104b634244218679001600dc1f581ee80831334006801f09ee012400885a7005a035400a80671a52291407d8040802b01ec008807d002901066178083063e010200ac011002a019c0068d2900ad020e54782bf14fd01ee008801500ce003469485a700ae348c0c9800f1dfd015e2418056802b004403d8067001a34a400a807d9a4637f477f407b8022019c00f800d041a34a427b85a700923564266840b14c6291403d8acc805b0044016806780ce330c6ea80ce80cf13dc2d38cf7104e02c202bced905fa015c38a870315dd015e17e8ed915521bec552404980fa0ac2016c00d1a52) (ReplayFast.packedGroup 6 0x7c0368b2917fa14a4056808e80db000400f8b2900da30f45c68c39014e0d141c48c571ec1029e1e38c2f09d204ea052c44d185d023e3098c7c80db2ffc60a8b85078e023c1c48eeb037e01b4617834518ae03a45d7406d982a36f43e38cd107fe01b40458c1e80db30540368f86811f02745ff4045843a30ba011c0a71ed1007e5e980fd003e023c000848c803f2e345fe80230a52007c05280b3035a2f9c01b85290ede0e0c306804b017e02c461781dd03f6232c02240b38a5202b67c48c2f015a012c05f80b187861dbc2268de9000d02b629480a787061dba052c01f17a602863098c3e8047008c07b8bfd003e00b461e40238046040c5e9402397fa008c00f409d87123e12011c023185e00b42228bbf17361134200824f0eb21d9c130406381322ca403180a10139028e5928769018502860ef8eab021630bc61f83c117fa00bc61b406380c62d9c1e687ff013b01cc6124085820e03d45c783911769018e5b38063028a2f540858073185e30142748389010a000e01580c1049e10041b687690005018e0ef80628137073c2f2802b07120f4201cc0c1007102464ee82c113b5018e1e6805d037e041c0488029171900be0e784eb0ade0f74027802f070a0274667858f0f921f04349868b09561d843e687a5180634d420a850b1bda1e9c031811b08b5026661c801f803e2f4a048cc3d187e0e247ba404982060764021816502b201246598241063635aa047c00117a1022e3078d8e800f093c012800301160d9400380da811b0e0c26e408983b63c2203ec0f3175101c60e784030029015e0eb87f8801f1ffc1cf81d700a603fc07380f90ff2015c0078399032613e42af828c80d3075c02987510ff2012c65e810503d90086201802080cf073c1fe801480b700dc02bc3a30fae010c064816702ca056412087f5094a02dc053404d806e1f5c6348f4c809305c40ca8d5b1d3d00661258ef3003100c61ff824f018200c2022c6bb1dda18346568df0807b00f41f185cf054a02ec17980b48073093c4e0403182b60422010c0790052115c1718c6707aa052c674401d8062022402140158d2a0efc2758d03002a1f241cd8492802b0efc3f78d0280270e1464d400987ce00c402a8e1b1c4a3664129820b105206940d94001984a00e400480a100d6003400080151dde13dc00981e30d762af475d80d280273dac61781c7002500567b180a08003002400f8021006e002400082ad014201ac00e83e30b9e00341e58015026e132c358805b07020a1c7a14021804200e600f8008804302841568eef002730dc5c683851df9002600980a3002600e477780e71bce01ac28d800d004200246e240398026000401c800d079e039c67081e701f2017461785a1008a182c205809718720834621869114c210dc620404598722e340338f5b203900e661c803900263aac07f8c2f01f2039c1028c368073004c00080151eaa30e4205809701fe30bc01c803701ce011201cc0ff185e3c641c68d830092039c01c404983921a5451b8ab51a421cdc53e8a930572088454585df14b900e61df8e55173a1b1c5e040138002004c3778015009a01ac77786ef1bce003402484cd1ab2102c04b8ad31b2e158c4ff8acf04521bc451c85a115a1005630c800d0c2d004e0008069002601ac6f3801d0c16356463a8c8116960e147ac83fd017a0ca2009cb2900d2000400981cb002a2752009c0690002005402b800100d2004c03e8eeb13aa01c4755803916aa03ec617407d80d201c47558f4880d33d8c026405b80d60034059404d81422ca2013c08d1d6d00563058068802718148114001984a016c01b804d000200546f3800d004e17b40098103185e083421b83231dfe296a009c001004e17b402680151bce003400980f9041a10dc205809714bd004e00080270bda016c02680151bce00343778013086e023c0388eab00a20b2c03e408f809a000400a8de7004e004c21b85ed00b600343778eab0316014403e40138002009c2f6805b009a00546f38037011e0e2c1078b6f097a0ff46b8840b00262b32047c7d10bda1bbc048807116e62dbc5b182cb004a13a40d8808e81231f445a28b1b1682062c27481b10056023e1fe836e804f01340008015004e01340068ce1011d009e026800d000200546f380910202039c0f380f9004e31fa048c00d011f379c047405b80b6309203ec20d14d1016e02680990202000400a81031bce30bc048807d15f20f0c0e3802500b61d643ee80fd14960ba203ec07d0133013400080150132379c5b34099813201c40d5804c8133013400080150132379c1078af916c62dbc0e18f8c8133013400080151bce003437780ff01f230bc1068b6718722e343488403188207dc2f68a6b14be0cfc84640519406375466c8c0e809b309461f80010be6013408080510816025c07f86ef185e1b0c3478ad4812f0ff4523405181f201361078e5b16cd0006612804d0002014467080ff01f2039c00681011bce30e4013c40b185e08341fe8b8d176240741c184dd188210dc0138a5080cf2ebc1578bbe80a3310c02680ff000201340808c3901f2014401b80e71d560ff46178045877e019c014809903921a5404b8457203a01e423c83830fd201143b38ca6812f2efc2f8809681332f041778c8a80cf0efc5ce8b7b17361a5422b806680a303e41fe81010816))) (q (q (ReplayFast.packedGroup 6 0x4c039800a80230044009c00d000701cc00180130017002c62a4013802e004c001801b0109005e69f800380060052008c06f00162d22001c01300462bac083810b01ea30bc00f8b9d0022000c28a8016803f007c28a8021070a2c345ca80a3182100860018b8c803f00445c6400387222f045d784eb0005004600f838900222ffa00fc39117822ebc79e80028027004c612401b870a0e2400d40139872008c009801580163102009c013002a03b45e0801f01ad00560828c2f07fa12fc08480150fd21f7401f802107060e140348c1880430ff425f8105185e04243f487dd007e1f643f287cd002a1a5406b89e309ca00840768bbe804312fc28a8607004215942838d35186d008632c844f017e010c01081d7073100860768bae8027004c61f401f870a0e246388eab1915004e1fe83bf097e004c1c18385071201a460c8d030f8e33440848f1f185e03cc00885151619004e25f83fd01ae004c010803f0f8e1f7c6688109185e03cc5bd8a57003e03743438bc50cb218240404021977e03cc0108c2e802712fc294851500262e540128bb8802712fc0138c2f0c52004c5c6402380de2ca200fc3ff0182367465f8da68037311c28a8c508017007c0398c25001601bc00f401199162efc0518b9a80170044594801b003e12fc23881d70016077c034838301ae008c07681051782344c617869509ca278a011c00b00d20e0c06b8023185e009e0798bb08047002c034838303be12fc61f869514ae2e32010c4bf0d2a295c4f184e71735007e0058bd280372ca40088aeb1871004e0608029097e0efc1fe83850026295c0c487c70d1a1a543ef891901b90046594801b00220ff40ef8105185e2ff400a8c3e8023006c594801100be02640318c1503be3aac63e810518d60f040178c2e80372ca40088021005a12fc1df83fd0a520f740ef8eab0046006c2b784eb1a06007c3e487c7095633442e38109185e03cc5e286110111006e5ce80170035008e0ef84bf170a306c608802900460e145d7802594ae03cc34a8c2e80432ca4008805f0132018c5cb8c1503be3aac63e8c6b0782028c01780251775006e060802b077e0ff425f83dd06d2037c52b81890f921f1c1cd8455049e1de43be87df01ba006c5e686f10e0a055c03085c28023002c59481df002204140838c2f0042009c25f8c3f07fa3cf434a801513c60e245ff402797962fbc04d8bec804331ec63e809b1829004659481df004e0ff4016802101e630bc024838900662e740088c1a804300c45ce8c1b19162f042748020806312fc1df83fd07ba15bc00f8bb0805b077c0058b7f17962fbc0148071004601f461740279652077c02f809900c62e5c63d8c7d182a028c1c484e91776000c012c0f3185d007e2128f1e802312fc0188c3e80170004005814500be004402c801f008a16e40cf8f54801716e40138045001600440a2805f00b2007c238840b006a114c25883fd004a067c0168037008e0e0c01d403583b211c45cc819f07fe022c6418051099a35646b48c88802300040058471008a009c0a2805f0b720ff40ef801f16860764258819f0116062c02884cd159e3d54205400b828a017c04c8059003e011401385b9006a00047aa81d901160144025800b18f62bc42668c81012e102c6b4400b809600040a2805f0132016400f85b9006a01140ec808b00a23d54013800b006e011c02183830ede00440b3800103b2022c2dc804f096e1b2c32d8ae11dea2992027c001006e010c05f8047070607640458ba10802317c0758bc4802300040ec81f504820ce414e400b879600040ec808b002216e41f58ee90fce002c1cc80a909f6164c2e281b48097051402f809900b2007c2dc80351eaa0f0c0138c791732320c20083891fa61f043e689cd18da00dc02180bf18be03ac5de4045828a011402c8099004e03fc61780e701f238b40258c8517822e74258877480970efc1ee804f0ade1a5404140459456051402f801f004e013c2dc8001008a2d0c04c8b4708a612c41fe856f1e8e36ac3e0868d0d2a00fc5a58c2f0ee22d12022c001006a184c04e8c8a804f017c0a28027008a003e07f805300021ffc07c80e700ae003c0eb839f00b60e32022c05f028a009c07c8045028a017c013800101fe30bc0ef80590132012475580e700962f045ce902518e1012e1fe8015170a2ebc014802280932e6c5ff8071191501160a2805f004e016404c83fd0a520e247aa800101fe30bc0ef814500b202640738033178240745ce40338a523cf400a85e500662e1201ec05500790076173801c800f0f0c003400983be002200ac1cf002901061df804080270efc00940279652007c01385b9006b14a400086131d56067c0d68c70804f007c594802707fa00941e384710b7200047aa840b005a00dc0238043070602fc3b78f8506d2076404587c70fbe3674621402d800201141c68f191dd202744fd803503b2022c2928051156214ec55940279652007c0008f55004e0f7c01b804707063e140248c38804f3d540008045071a02746c18cbd03b237740818c38804715bc1fe83bf07ba013c22b80cd00f2008c3d2876b0fca009a011c3c500fd007e5e9800117fa2ca400f802d004501160d68c6e805b03ec016401f97a600045c68b2900da2ff400f83ff078e02847c48c2f014a1d643b38045017e012c1c181f8803f) (ReplayFast.packedGroup 4 0x31c5c683c3089a1d643b380c1000d002605582b7028a2c0459a824f00720c8403b8a24800700240018013000a00046ca8bd280130be40094003802a2ff40098005184a004c00280011cb60a3c00e81e7185e005c00a8bd30642000c5c6824f003603d470d800f1876100c711808d14e9000e00181070011006e0098e5b1762001400081e7002e021c088801f003630ea00fc005047d006e00980050002027c5e940198006002400bc013001a396a00ac51b0027000c5b3400f801e31fa008c0030011003e00185b90011002e0e38c2480132d9c0028c39000201ac61282cd0012079c594400980d630946178bd3097e0c840058117079e0174004801d099e102c04b8a9480172f4c005800919c203b401e8e2d02661f943ea8c371762047461d400b9652309461781c707fa3c5c0634003802a003461f80030022002c00780ff020230bc61c806717f9003e007800280170044009800b0a52000c00080ff0c0e30bc2e98c39002e30ec34a80950082306200bc1d70031002e00b80130022000c00080ff0016015c00d838c8017000c00880ff185e30e434a8e2d00063cf400580d9071201ec5cd401b83ae3184026400b8d2a3cf400540178006039c00840138022040400140118006000459480a10005002e1fe809280072f4c001801103be)) (q (ReplayFast.packedGroup 3 0x5400983fb000a00240638b288013002c5944007803205e415b81450026000c0028007020e03d41e68481090a017400e8009047e00340f54009856e05e400182670026051400482bd02aa054c007801b049e270c6ec80af1c09006e25c8b98801f0af40a781550122277a004cd551d8a0192003c0070012004c0018e5b0796101420380551bc2003c1f1847d0369003e00980031cb60f2c20284071bc2003c5a18087167a04d4078400f80aa08ea004c003000e101c20280750026396c00280ab00060fec02a8b35018e05fc1c1838518a2311c1f18ea50a260712003c2b702f2000c1338013000a02ac1fd81e90012) (ReplayFast.packedGroup 1 0x2000c5e94001800200140094003800e000c61780170022042c59440078026001403a8c248007001c5fe8daf0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26467 : (runProg 6 (evenMask 217) (s26467,get4 s26467 0) p26467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h40 h44 h66 h68 h78 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6417 u21 21) u40 40) u85 85) u104 104)
  have u89 := (R (R (R (R Z6418 u21 21) u40 40) u85 85) u104 104)
  have u59 := (R (R (R (R Z6419 u21 21) u40 40) u85 85) u104 104)
  have u123 := (R (R (R (R Z6420 u21 21) u40 40) u85 85) u104 104)
  have u34 := (R (R (R (R (R Z7589 u21 21) u40 40) u85 85) u98 98) u104 104)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1183,(R Z5387 u84 84),Z1183,Z1183⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z7498 u21 21) u85 85),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,Z2887⟩,⟨⟨(R u65 Z447 65),Z4220,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5636,Z1394,Z1394⟩,⟨(R u78 Z2368 78),(R (R Z7807 u40 40) u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u78 Z712 78),Z4448,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1564 27),(R (R Z6909 u40 40) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2591 u98 98),Z3273⟩,⟨⟨Z898,Z4650,Z898,Z898⟩,⟨Z1817,(R (R Z7202 u21 21) u85 85),Z1817,Z1817⟩,Z2766,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1209 8),Z5427,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7567 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z504 78),(R Z4280 u84 84),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u91 Z1430 91),Z5737,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2427,Z3187⟩,⟨⟨Z749,Z4500,Z749,Z749⟩,⟨Z1620,Z6956,Z1620,Z1620⟩,(R Z2642 u123 123),Z3294⟩,⟨⟨(R u27 Z945 27),Z4688,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),(R (R Z7271 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2794,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5491,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u44 Z2237 44),(R (R (R (R Z7610 u21 21) u40 40) u85 85) u104 104),(R u44 Z2237 44),(R u44 Z2237 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u44 Z578 44),Z4330,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1507,Z5776,Z1507,Z1507⟩,Z2451,Z3207⟩,⟨⟨Z774,Z4542,Z774,Z774⟩,⟨Z1644,(R (R Z7010 u40 40) u104 104),Z1644,Z1644⟩,Z2659,Z3310⟩,⟨⟨Z1106,Z4953,Z1106,Z1106⟩,⟨(R u37 (R u34 Z1911 34) 37),(R (R Z7374 u40 40) u104 104),(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,Z2824,Z3632⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4092,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1355 u89 89),Z5557,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2310 101),(R (R Z7707 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3096⟩,⟨⟨(R u78 Z651 78),Z4392,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨Z1537,Z5851,Z1537,Z1537⟩,(R u121 Z2532 121),Z3251⟩,⟨⟨Z810,Z4592,Z810,Z810⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7082 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2687,Z3382⟩,⟨⟨Z1138,Z5296,Z1138,Z1138⟩,⟨(R u101 Z1996 101),Z7429,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2858,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3792,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1195 u85 85),(R Z5400 u84 84),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7509,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2894⟩,⟨⟨Z475,Z4236,Z475,Z475⟩,⟨(R u27 Z1398 27),Z5661,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R Z7811 u40 40) u104 104),Z2382,Z2382⟩,Z3160⟩,⟨⟨(R u78 Z716 78),Z4460,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u27 Z1572 27),(R (R Z6924 u40 40) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2600,Z3277⟩,⟨⟨Z909,Z4660,Z909,Z909⟩,⟨(R u44 (R u34 Z1832 34) 44),(R (R Z7215 u21 21) u85 85),(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,Z2775,Z3509⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3835,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u8 Z1213 8),Z5443,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2224 44),(R (R Z7575 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z522 27),(R Z4290 u84 84),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1477,Z5749,Z1477,Z1477⟩,Z2432,Z3194⟩,⟨⟨Z757,Z4512,Z757,Z757⟩,⟨Z1627,(R (R (R (R Z6963 u21 21) u40 40) u85 85) u104 104),Z1627,Z1627⟩,Z2647,Z3298⟩,⟨⟨(R u91 Z979 91),Z4700,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1894 101),(R (R Z7294 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2798,Z3579⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z3880,(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5505,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u44 Z2242 44),Z7657,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z596 68),Z4344,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1515,Z5789,Z1515,Z1515⟩,Z2471,Z3211⟩,⟨⟨Z783,Z4552,Z783,Z783⟩,⟨Z1648,(R (R Z7014 u40 40) u104 104),Z1648,Z1648⟩,Z2663,Z3315⟩,⟨⟨Z1110,Z5014,Z1110,Z1110⟩,⟨(R u37 Z1915 37),Z7399,(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2836,Z3639⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4104,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1363 27),Z5581,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),(R (R Z7711 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u78 Z700 78),Z4404,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1541,Z5857,Z1541,Z1541⟩,(R u34 Z2557 34),(R Z3260 u123 123)⟩,⟨⟨(R u78 Z819 78),Z4604,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z7106 u21 21) u85 85),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R Z2698 u84 84),Z3417⟩,⟨⟨(R Z1142 u85 85),(R Z5333 u84 84),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z7462 u40 40) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2863,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1199,(R Z5405 u84 84),Z1199,Z1199⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7531 u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2903⟩,⟨⟨(R Z484 u14 14),Z4250,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1402 27),Z5691,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,(R (R Z7815 u40 40) u104 104),Z2401,Z2401⟩,Z3174⟩,⟨⟨(R u78 Z720 78),Z4476,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1586 91),(R (R Z6938 u40 40) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2621,Z3281⟩,⟨⟨Z927,Z4668,Z927,Z927⟩,⟨(R u37 Z1875 37),Z7232,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2779,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u8 Z1218 8),Z5461,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2228 44),(R (R Z7583 u21 21) u85 85),(R u44 Z2228 44),(R u44 Z2228 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z546 91),(R Z4304 u84 84),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1496 u89 89),Z5756,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u44 Z2436 44),Z3198⟩,⟨⟨Z761,Z4524,Z761,Z761⟩,⟨Z1631,(R (R Z6970 u21 21) u85 85),Z1631,Z1631⟩,Z2651,Z3302⟩,⟨⟨Z1002,Z4712,Z1002,Z1002⟩,⟨(R u101 Z1898 101),(R (R (R (R Z7324 u21 21) u40 40) u85 85) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2802,Z3604⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3886,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1329 u25 25),Z5512,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2276,(R (R Z7663 u40 40) u104 104),Z2276,Z2276⟩,(R u121 Z2980 121)⟩,⟨⟨(R u68 Z608 68),Z4356,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1528,Z5800,Z1528,Z1528⟩,(R Z2485 u104 104),(R Z3234 u59 59)⟩,⟨⟨(R u8 Z794 8),Z4568,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1652,Z7034,Z1652,Z1652⟩,Z2674,Z3337⟩,⟨⟨Z1114,Z5026,Z1114,Z1114⟩,⟨Z1958,(R (R Z7411 u21 21) u85 85),Z1958,Z1958⟩,Z2841,Z3645⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4120,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5591,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2329,(R (R Z7773 u40 40) u104 104),Z2329,Z2329⟩,(R u57 Z3112 57)⟩,⟨⟨(R u78 Z704 78),Z4420,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u78 Z1545 78),Z5871,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2571,Z3265⟩,⟨⟨(R u65 Z859 65),Z4620,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,(R (R Z7147 u40 40) u104 104),Z1765,Z1765⟩,(R u101 Z2729 101),Z3443⟩,⟨⟨(R Z1146 u85 85),(R Z5365 u84 84),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z7466 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2872,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,(R Z5415 u84 84),Z1203,Z1203⟩,⟨Z2207,(R (R Z7542 u40 40) u104 104),Z2207,Z2207⟩,(R Z2911 u104 104)⟩,⟨⟨(R u78 Z491 78),(R Z4264 u84 84),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u91 Z1423 91),Z5730,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2415,Z3181⟩,⟨⟨Z724,Z4490,Z724,Z724⟩,⟨(R u91 Z1596 91),Z6950,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2630,Z3288⟩,⟨⟨(R Z934 u66 66),Z4680,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1881 37),(R (R Z7267 u40 40) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2790,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,Z5474,Z1229,Z1229⟩,⟨(R u44 Z2232 44),(R (R (R (R Z7606 u21 21) u40 40) u85 85) u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z555 91),Z4318,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z5765,Z1501,Z1501⟩,(R u44 Z2442 44),Z3203⟩,⟨⟨Z770,Z4532,Z770,Z770⟩,⟨Z1640,(R (R Z6984 u40 40) u104 104),Z1640,Z1640⟩,Z2655,Z3306⟩,⟨⟨(R Z1013 u4 4),Z4722,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1903 101),(R (R Z7362 u40 40) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2806,Z3616⟩⟩,⟨⟨⟨Z247,Z4072,Z247,Z247⟩,⟨Z1347,Z5535,Z1347,Z1347⟩,⟨(R u37 Z2291 37),Z7682,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052⟩,⟨⟨(R Z643 u14 14),Z4372,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1533,Z5847,Z1533,Z1533⟩,(R u121 Z2516 121),Z3240⟩,⟨⟨(R u78 Z804 78),Z4578,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1656,(R (R Z7060 u40 40) u104 104),Z1656,Z1656⟩,Z2679,Z3375⟩,⟨⟨Z1134,Z5039,Z1134,Z1134⟩,⟨(R u37 Z1972 37),(R (R Z7420 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2854,Z3666⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4204,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),Z5604,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u14 14),(R (R Z7803 u40 40) u104 104),(R Z2354 u14 14),(R Z2354 u14 14)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z708 78),Z4436,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u27 Z1554 27),(R (R Z6893 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2582,Z3269⟩,⟨⟨Z883,Z4636,Z883,Z883⟩,⟨(R Z1788 u33 33),(R (R Z7151 u40 40) u104 104),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u101 Z2740 101),Z3469⟩,⟨⟨Z1173,(R Z5372 u84 84),Z1173,Z1173⟩,⟨Z2112,(R (R Z7490 u21 21) u85 85),Z2112,Z2112⟩,(R Z2882 u40 40),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,(R Z5390 u84 84),Z1184,Z1184⟩,⟨(R u34 Z2135 34),Z7501,(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z2889⟩,⟨⟨(R u65 Z450 65),Z4224,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z5637,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u78 Z2371 78),(R (R Z7808 u40 40) u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u78 Z713 78),Z4452,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1565 27),Z6911,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2592 u98 98),Z3274⟩,⟨⟨Z901,Z4652,Z901,Z901⟩,⟨Z1818,Z7203,Z1818,Z1818⟩,Z2768,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,Z5431,Z1210,Z1210⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7569 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z509 u66 66),(R Z4284 u84 84),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R Z1446 u84 84),Z5745,(R Z1446 u84 84),(R Z1446 u84 84)⟩,Z2429,Z3188⟩,⟨⟨Z752,Z4502,Z752,Z752⟩,⟨Z1621,(R (R Z6959 u21 21) u85 85),Z1621,Z1621⟩,(R Z2644 u123 123),Z3295⟩,⟨⟨(R u27 Z954 27),Z4690,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),Z7279,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2795,Z3574⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z3874,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨(R Z1249 u84 84),Z5492,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u44 Z2239 44),(R (R (R (R Z7611 u21 21) u40 40) u85 85) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z586 u4 4),Z4336,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1509,Z5779,Z1509,Z1509⟩,(R u44 Z2454 44),Z3208⟩,⟨⟨Z775,Z4544,Z775,Z775⟩,⟨Z1645,(R (R Z7011 u40 40) u104 104),Z1645,Z1645⟩,Z2660,Z3311⟩,⟨⟨Z1107,Z4980,Z1107,Z1107⟩,⟨(R u37 (R u34 Z1912 34) 37),(R (R Z7375 u40 40) u104 104),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,Z2830,Z3633⟩⟩,⟨⟨⟨Z326,Z4096,Z326,Z326⟩,⟨(R Z1356 u89 89),Z5568,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2311 101),(R (R Z7708 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z670,Z4396,Z670,Z670⟩,⟨(R u78 Z1538 78),Z5852,(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2537,Z3257⟩,⟨⟨Z813,Z4596,Z813,Z813⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7087 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2690,Z3395⟩,⟨⟨Z1139,Z5308,Z1139,Z1139⟩,⟨(R u101 Z1997 101),Z7431,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2859,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1196 u85 85),(R Z5401 u84 84),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7510,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z2896⟩,⟨⟨(R Z480 u14 14),Z4240,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u27 Z1399 27),Z5663,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,(R (R Z7812 u40 40) u104 104),Z2388,Z2388⟩,Z3167⟩,⟨⟨(R u78 Z717 78),Z4464,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1580 91),Z6932,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2606,Z3278⟩,⟨⟨Z914,Z4662,Z914,Z914⟩,⟨(R u68 Z1854 68),(R (R Z7216 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2776,Z3510⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3840,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u8 Z1215 8),Z5452,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2225 44),(R (R Z7577 u21 21) u85 85),(R u44 Z2225 44),(R u44 Z2225 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u27 Z531 27),(R Z4292 u84 84),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1489,Z5750,Z1489,Z1489⟩,Z2433,Z3195⟩,⟨⟨Z758,Z4514,Z758,Z758⟩,⟨Z1628,(R (R Z6967 u21 21) u85 85),Z1628,Z1628⟩,Z2648,Z3299⟩,⟨⟨(R u91 Z980 91),Z4704,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),(R (R Z7299 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2799,Z3589⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z3881,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5506,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u44 Z2243 44),Z7658,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z602 68),Z4346,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1518,Z5793,Z1518,Z1518⟩,Z2477,Z3219⟩,⟨⟨Z784,Z4556,Z784,Z784⟩,⟨Z1649,(R (R Z7015 u40 40) u104 104),Z1649,Z1649⟩,Z2664,Z3316⟩,⟨⟨Z1111,Z5018,Z1111,Z1111⟩,⟨(R u101 Z1939 101),(R (R Z7403 u40 40) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2837,Z3641⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4108,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1364 27),Z5582,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),(R (R Z7770 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u78 Z701 78),Z4408,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1542 78),Z5863,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u34 Z2560 34),(R Z3262 u123 123)⟩,⟨⟨Z822,Z4608,Z822,Z822⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z7110 u40 40) u104 104),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R Z2699 u84 84),Z3420⟩,⟨⟨(R Z1143 u85 85),(R Z5336 u84 84),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2009 u104 104),(R (R Z7463 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2864,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1200 u85 85),(R Z5408 u84 84),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2170,Z7537,Z2170,Z2170⟩,(R Z2906 u104 104)⟩,⟨⟨(R Z485 u14 14),Z4252,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1403 27),Z5708,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R (R Z7817 u40 40) u104 104),Z2404,Z2404⟩,Z3176⟩,⟨⟨(R u78 Z721 78),Z4480,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1590 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2623,Z3282⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z4672,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u37 Z1876 37),(R (R Z7240 u40 40) u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2780,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1219,Z5462,Z1219,Z1219⟩,⟨(R u44 Z2229 44),(R (R Z7585 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z548 91),(R Z4308 u84 84),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5758,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2438,Z3199⟩,⟨⟨Z764,Z4526,Z764,Z764⟩,⟨Z1632,Z6971,Z1632,Z1632⟩,Z2652,Z3303⟩,⟨⟨(R Z1010 u4 4),Z4714,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1899 101),Z7334,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2803,Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3888,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1330 u25 25),Z5529,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2278 37),(R (R Z7664 u40 40) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z614 u108 108),Z4360,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u78 Z1529 78),Z5801,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R (R Z2486 u104 104) u108 108),(R Z3236 u59 59)⟩,⟨⟨(R u8 Z795 8),Z4572,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1653,(R (R Z7040 u21 21) u85 85),Z1653,Z1653⟩,Z2675,Z3339⟩,⟨⟨Z1115,Z5027,Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7415 u21 21) u40 40) u85 85) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2847,Z3647⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z4192 u84 84),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1379 91),Z5596,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2350,(R (R Z7774 u40 40) u104 104),Z2350,Z2350⟩,(R u57 Z3118 57)⟩,⟨⟨(R u78 Z705 78),Z4424,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u78 Z1546 78),Z5872,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2574,Z3266⟩,⟨⟨(R u65 Z866 65),Z4624,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1773,(R (R Z7148 u40 40) u104 104),Z1773,Z1773⟩,(R u101 Z2732 101),Z3445⟩,⟨⟨Z1147,(R Z5366 u84 84),Z1147,Z1147⟩,⟨(R u121 Z2102 121),(R (R Z7467 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2874,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1204 8),(R Z5417 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2211,(R (R Z7543 u40 40) u104 104),Z2211,Z2211⟩,(R u57 Z2915 57)⟩,⟨⟨(R u78 Z497 78),(R Z4268 u84 84),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1424 91),Z5734,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2418,Z3182⟩,⟨⟨Z726,Z4492,Z726,Z726⟩,⟨(R u91 Z1597 91),(R (R Z6951 u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2632,Z3291⟩,⟨⟨(R (R Z935 u66 66) u84 84),Z4682,(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨(R u37 Z1885 37),(R (R Z7268 u40 40) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2791,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1231,Z5488,Z1231,Z1231⟩,⟨(R u44 Z2233 44),(R (R (R (R Z7607 u21 21) u40 40) u85 85) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z557 91),Z4320,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,Z5771,Z1502,Z1502⟩,Z2445,Z3204⟩,⟨⟨Z771,Z4536,Z771,Z771⟩,⟨Z1641,Z6988,Z1641,Z1641⟩,Z2656,Z3307⟩,⟨⟨(R Z1014 u4 4),Z4724,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1904 101),(R (R Z7371 u40 40) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2811,Z3617⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4080,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1350,Z5538,Z1350,Z1350⟩,⟨Z2299,Z7683,Z2299,Z2299⟩,(R u44 Z3069 44)⟩,⟨⟨(R u78 Z645 78),Z4376,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u78 Z1534 78),Z5848,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u121 Z2523 121),Z3241⟩,⟨⟨(R u78 Z806 78),Z4580,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1657,Z7068,Z1657,Z1657⟩,Z2681,Z3376⟩,⟨⟨Z1135,Z5236,Z1135,Z1135⟩,⟨(R u37 Z1973 37),(R (R Z7421 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2855,Z3670⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),Z5606,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u14 14),(R (R Z7804 u40 40) u104 104),(R Z2355 u14 14),(R Z2355 u14 14)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u78 Z709 78),Z4440,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u27 Z1558 27),Z6898,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2585,Z3270⟩,⟨⟨Z892,Z4640,Z892,Z892⟩,⟨Z1799,(R (R Z7180 u40 40) u104 104),Z1799,Z1799⟩,Z2753,Z3470⟩,⟨⟨Z1180,(R Z5373 u84 84),Z1180,Z1180⟩,⟨Z2117,(R (R Z7492 u21 21) u85 85),Z2117,Z2117⟩,(R Z2884 u40 40),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,(R Z5394 u84 84),Z1193,Z1193⟩,⟨Z2150,(R (R Z7504 u40 40) u104 104),Z2150,Z2150⟩,Z2890⟩,⟨⟨(R Z455 u89 89),Z4228,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1396 27),Z5656,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u78 Z2374 78),(R (R Z7809 u40 40) u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3155⟩,⟨⟨(R u78 Z714 78),Z4454,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u27 Z1566 27),Z6918,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2593 u98 98),Z3275⟩,⟨⟨Z906,Z4656,Z906,Z906⟩,⟨(R u44 (R u34 Z1820 34) 44),(R (R Z7207 u40 40) u104 104),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,Z2771,Z3495⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3832,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u8 Z1211 8),Z5432,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R (R (R Z7570 u21 21) u40 40) u85 85) u104 104),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨Z512,(R Z4286 u84 84),Z512,Z512⟩,⟨(R (R Z1469 u21 21) u25 25),Z5747,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2430,Z3192⟩,⟨⟨Z754,Z4504,Z754,Z754⟩,⟨Z1622,(R (R Z6960 u21 21) u85 85),Z1622,Z1622⟩,(R Z2645 u123 123),Z3296⟩,⟨⟨(R u91 Z973 91),Z4692,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),Z7280,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2796,Z3575⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3875,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5493,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u44 Z2240 44),Z7640,(R u44 Z2240 44),(R u44 Z2240 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z592,Z4340,Z592,Z592⟩,⟨Z1511,Z5780,Z1511,Z1511⟩,Z2464,Z3209⟩,⟨⟨Z777,Z4546,Z777,Z777⟩,⟨Z1646,(R (R Z7012 u40 40) u104 104),Z1646,Z1646⟩,Z2661,Z3312⟩,⟨⟨Z1108,Z5005,Z1108,Z1108⟩,⟨(R u37 Z1913 37),(R (R Z7376 u40 40) u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2833,Z3635⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4098,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1357 u89 89),Z5569,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2313 101),(R (R Z7709 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3100 u123 123)⟩,⟨⟨(R u78 Z698 78),Z4398,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1539,Z5853,Z1539,Z1539⟩,Z2541,(R Z3258 u123 123)⟩,⟨⟨(R u78 Z815 78),Z4598,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u34 Z1726 34),(R (R Z7095 u21 21) u85 85),(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R Z2695 u84 84),Z3412⟩,⟨⟨Z1140,(R Z5320 u84 84),Z1140,Z1140⟩,⟨(R u101 Z1998 101),(R (R Z7436 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2860,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1197 u85 85),(R Z5403 u84 84),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7514 u40 40) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z2898⟩,⟨⟨(R Z481 u14 14),Z4244,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1400 27),Z5673,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,(R (R Z7813 u40 40) u104 104),Z2389,Z2389⟩,Z3172⟩,⟨⟨(R u78 Z718 78),Z4468,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u91 Z1584 91),(R (R Z6933 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2616 u59 59),Z3279⟩,⟨⟨Z916,Z4664,Z916,Z916⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R (R Z7219 u21 21) u40 40) u85 85) u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2777,Z3512⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨Z1216,Z5457,Z1216,Z1216⟩,⟨(R u44 Z2226 44),(R (R Z7579 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2946⟩,⟨⟨(R u91 Z541 91),(R Z4296 u84 84),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5751,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2434,Z3196⟩,⟨⟨Z759,Z4516,Z759,Z759⟩,⟨Z1629,(R (R Z6968 u21 21) u85 85),Z1629,Z1629⟩,Z2649,Z3300⟩,⟨⟨(R u91 Z982 91),Z4708,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),Z7308,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2800,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3883,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨(R u44 Z2245 44),(R (R Z7661 u40 40) u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z603,Z4348,Z603,Z603⟩,⟨(R Z1526 u14 14),Z5798,(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R (R Z2482 u104 104) u108 108),(R Z3232 u59 59)⟩,⟨⟨(R u8 Z785 8),Z4560,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1650,Z7032,Z1650,Z1650⟩,Z2665,Z3317⟩,⟨⟨Z1112,Z5021,Z1112,Z1112⟩,⟨(R u101 Z1940 101),Z7407,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2839,Z3642⟩⟩,⟨⟨⟨Z352,Z4112,Z352,Z352⟩,⟨(R u27 Z1371 27),Z5583,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2322 101),(R (R Z7771 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3105⟩,⟨⟨(R u78 Z702 78),Z4412,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1543 78),Z5869,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2563,(R Z3263 u123 123)⟩,⟨⟨(R Z828 u72 72),Z4612,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z7137 u40 40) u104 104),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,Z2700,Z3437⟩,⟨⟨(R Z1144 u85 85),(R Z5356 u84 84),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z7464 u40 40) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2868,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,(R Z5409 u84 84),Z1201,Z1201⟩,⟨(R u44 Z2172 44),(R (R Z7540 u40 40) u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u78 Z486 78),(R Z4256 u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u27 Z1404 27),Z5718,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z7839,Z2406,Z2406⟩,Z3178⟩,⟨⟨(R u78 Z722 78),Z4484,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u91 Z1591 91),Z6947,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2626,Z3283⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z4676,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u37 Z1879 37),(R (R Z7257 u40 40) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2784,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u8 Z1220 8),Z5463,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2230 44),(R (R Z7587 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z550 91),(R Z4312 u84 84),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5759,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2439,Z3201⟩,⟨⟨Z765,Z4528,Z765,Z765⟩,⟨Z1634,(R (R Z6974 u40 40) u104 104),Z1634,Z1634⟩,Z2653,Z3304⟩,⟨⟨Z1011,Z4716,Z1011,Z1011⟩,⟨(R u101 Z1901 101),(R (R Z7335 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2804,Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4060 u84 84),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1331 u25 25),Z5533,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u37 Z2284 37),(R (R Z7665 u40 40) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨Z1530,Z5812,Z1530,Z1530⟩,(R (R Z2487 u104 104) u108 108),(R Z3237 u59 59)⟩,⟨⟨(R u8 Z797 8),Z4574,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1654,(R (R Z7045 u40 40) u104 104),Z1654,Z1654⟩,Z2676,Z3341⟩,⟨⟨Z1132,Z5029,Z1132,Z1132⟩,⟨(R u37 Z1970 37),(R (R Z7417 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2850,Z3661⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4196,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1380 91),Z5599,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u14 14),(R (R Z7775 u40 40) u104 104),(R Z2351 u14 14),(R Z2351 u14 14)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u78 Z706 78),Z4428,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1548,Z6887,Z1548,Z1548⟩,Z2578,Z3267⟩,⟨⟨(R u65 Z872 65),Z4628,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1782,(R (R Z7149 u40 40) u104 104),Z1782,Z1782⟩,(R u101 Z2734 101),Z3449⟩,⟨⟨Z1148,(R Z5369 u84 84),Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z7483,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2877,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1206,Z5420,Z1206,Z1206⟩,⟨Z2214,(R (R Z7544 u40 40) u104 104),Z2214,Z2214⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u78 Z498 78),(R Z4272 u84 84),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u91 Z1426 91),Z5735,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2420,Z3184⟩,⟨⟨Z728,Z4496,Z728,Z728⟩,⟨(R u91 Z1598 91),Z6953,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2639,Z3292⟩,⟨⟨Z936,Z4684,Z936,Z936⟩,⟨(R u37 (R Z1888 u33 33) 37),(R (R Z7269 u40 40) u104 104),(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,Z2792,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,Z5489,Z1236,Z1236⟩,⟨(R u44 Z2235 44),(R (R (R (R Z7608 u21 21) u40 40) u85 85) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z560,Z4324,Z560,Z560⟩,⟨Z1504,Z5774,Z1504,Z1504⟩,(R u44 Z2447 44),Z3205⟩,⟨⟨Z772,Z4538,Z772,Z772⟩,⟨Z1642,(R (R Z7001 u40 40) u104 104),Z1642,Z1642⟩,Z2657,Z3308⟩,⟨⟨(R Z1015 u4 4),Z4728,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1905,(R (R Z7372 u40 40) u104 104),Z1905,Z1905⟩,Z2813,Z3619⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4084,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1351,Z5542,Z1351,Z1351⟩,⟨(R u101 Z2304 101),(R (R Z7697 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3074 u59 59)⟩,⟨⟨(R u78 Z647 78),Z4380,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1535,Z5849,Z1535,Z1535⟩,(R u121 Z2525 121),Z3245⟩,⟨⟨(R u78 Z807 78),Z4584,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1658,(R (R Z7069 u21 21) u85 85),Z1658,Z1658⟩,Z2684,Z3378⟩,⟨⟨Z1136,Z5247,Z1136,Z1136⟩,⟨(R u37 Z1974 37),(R (R Z7426 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2856,Z3726⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4212,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),Z5608,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u78 Z2362 78),(R (R Z7805 u40 40) u104 104),(R u78 Z2362 78),(R u78 Z2362 78)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u78 Z710 78),Z4444,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1559 27),Z6903,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2588 u98 98),Z3271⟩,⟨⟨Z894,Z4644,Z894,Z894⟩,⟨Z1813,Z7191,Z1813,Z1813⟩,Z2754,Z3472⟩,⟨⟨Z1181,(R Z5382 u84 84),Z1181,Z1181⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R (R (R Z7493 u21 21) u40 40) u85 85) u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R Z2885 u40 40),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1194,(R Z5399 u84 84),Z1194,Z1194⟩,⟨Z2162,Z7506,Z2162,Z2162⟩,Z2892⟩,⟨⟨Z459,Z4230,Z459,Z459⟩,⟨(R u27 Z1397 27),Z5659,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2376,(R (R Z7810 u40 40) u104 104),Z2376,Z2376⟩,Z3158⟩,⟨⟨(R u78 Z715 78),Z4456,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u27 Z1571 27),(R (R Z6919 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2594,Z3276⟩,⟨⟨Z908,Z4658,Z908,Z908⟩,⟨(R u34 Z1821 34),Z7212,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2774,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1212,Z5441,Z1212,Z1212⟩,⟨(R Z2222 u123 123),(R (R Z7572 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z518 27),(R Z4288 u84 84),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1470 u25 25),Z5748,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2431,Z3193⟩,⟨⟨Z755,Z4508,Z755,Z755⟩,⟨Z1626,(R (R Z6962 u21 21) u85 85),Z1626,Z1626⟩,(R Z2646 u123 123),Z3297⟩,⟨⟨(R u91 Z977 91),Z4696,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1893 101),Z7289,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2797,Z3577⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z3879,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨(R Z1251 u72 72),Z5503,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2241 44),(R (R Z7652 u40 40) u104 104),(R u44 Z2241 44),(R u44 Z2241 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u68 Z593 68),Z4342,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1513,Z5783,Z1513,Z1513⟩,Z2465,Z3210⟩,⟨⟨(R u8 Z782 8),Z4548,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1647,(R (R Z7013 u40 40) u104 104),Z1647,Z1647⟩,Z2662,Z3314⟩,⟨⟨Z1109,Z5013,Z1109,Z1109⟩,⟨(R u37 Z1914 37),(R (R Z7398 u21 21) u85 85),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2834,Z3637⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4100,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1358 u89 89),Z5577,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u101 Z2316 101),(R (R Z7710 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u78 Z699 78),Z4400,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1540 78),Z5854,(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u34 Z2553 34),(R Z3259 u123 123)⟩,⟨⟨(R u78 Z816 78),Z4600,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R (R (R Z7099 u21 21) u40 40) u85 85) u104 104),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R Z2696 u84 84),Z3415⟩,⟨⟨Z1141,(R Z5329 u84 84),Z1141,Z1141⟩,⟨(R u101 Z1999 101),(R (R Z7453 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2861,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1198 u85 85),(R Z5404 u84 84),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2168 u98 98),Z7519,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z2900⟩,⟨⟨(R Z482 u14 14),Z4248,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u27 Z1401 27),Z5689,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R (R Z7814 u40 40) u104 104),Z2392,Z2392⟩,Z3173⟩,⟨⟨(R u78 Z719 78),Z4472,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1585 91),Z6934,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2618 u59 59),Z3280⟩,⟨⟨Z918,Z4666,Z918,Z918⟩,⟨(R u37 Z1873 37),(R (R Z7230 u40 40) u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2778,Z3515⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1217 8),Z5460,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2227 44),(R (R (R (R Z7580 u21 21) u40 40) u85 85) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z544 91),(R Z4300 u84 84),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5752,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2435,Z3197⟩,⟨⟨Z760,Z4520,Z760,Z760⟩,⟨Z1630,(R (R Z6969 u21 21) u85 85),Z1630,Z1630⟩,Z2650,Z3301⟩,⟨⟨(R Z985 u84 84),Z4710,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u101 Z1897 101),(R (R Z7312 u40 40) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2801,Z3603⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3884,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1324,Z5508,Z1324,Z1324⟩,⟨(R u44 Z2249 44),(R (R Z7662 u40 40) u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z605 68),Z4352,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1527,Z5799,Z1527,Z1527⟩,(R (R Z2483 u104 104) u108 108),(R Z3233 u59 59)⟩,⟨⟨(R u8 Z786 8),Z4564,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1651,Z7033,Z1651,Z1651⟩,Z2673,Z3326⟩,⟨⟨Z1113,Z5022,Z1113,Z1113⟩,⟨(R u101 Z1941 101),Z7408,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2840,Z3644⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4116,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u27 Z1374 27),Z5587,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2325,(R (R Z7772 u40 40) u104 104),Z2325,Z2325⟩,(R u57 Z3106 57)⟩,⟨⟨(R u78 Z703 78),Z4416,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1544,Z5870,Z1544,Z1544⟩,Z2568,Z3264⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z7146 u40 40) u104 104),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u37 Z2703 37),Z3441⟩,⟨⟨(R Z1145 u85 85),(R Z5364 u84 84),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z7465 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2870,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,(R Z5412 u84 84),Z1202,Z1202⟩,⟨(R u44 Z2175 44),(R (R Z7541 u40 40) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z2910 u104 104)⟩,⟨⟨Z488,(R Z4260 u84 84),Z488,Z488⟩,⟨(R u91 Z1421 91),Z5721,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z7849,Z2414,Z2414⟩,Z3180⟩,⟨⟨(R u78 Z723 78),Z4488,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u91 Z1592 91),Z6948,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2627,Z3284⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z4678,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u37 Z1880 37),(R (R Z7266 u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2786,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u8 Z1221 8),Z5464,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 Z2231 44),(R (R (R (R Z7597 u21 21) u40 40) u85 85) u104 104),(R u44 Z2231 44),(R u44 Z2231 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z554 91),Z4316,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z5761,Z1500,Z1500⟩,(R u44 Z2441 44),Z3202⟩,⟨⟨Z768,Z4530,Z768,Z768⟩,⟨Z1635,Z6979,Z1635,Z1635⟩,Z2654,Z3305⟩,⟨⟨(R Z1012 u4 4),Z4720,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1902 101),Z7340,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2805,Z3615⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4068,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1344,Z5534,Z1344,Z1344⟩,⟨(R u37 Z2285 37),(R (R Z7666 u40 40) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z2998⟩,⟨⟨(R Z640 u14 14),Z4368,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u78 Z1532 78),Z5820,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u57 Z2490 57),Z3239⟩,⟨⟨(R Z800 u14 14),Z4576,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨Z1655,Z7056,Z1655,Z1655⟩,Z2678,Z3372⟩,⟨⟨Z1133,Z5033,Z1133,Z1133⟩,⟨(R u37 Z1971 37),(R (R Z7418 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2853,Z3663⟩⟩,⟨⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z4200,(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨(R u91 Z1381 91),Z5601,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u14 14),Z7794,(R Z2353 u14 14),(R Z2353 u14 14)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u78 Z707 78),Z4432,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1553,(R (R Z6888 u21 21) u85 85),Z1553,Z1553⟩,Z2580,Z3268⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4632,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1787 u33 33),(R (R Z7150 u40 40) u104 104),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u101 Z2738 101),Z3463⟩,⟨⟨Z1158,(R Z5370 u84 84),Z1158,Z1158⟩,⟨(R u121 Z2109 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2881,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3828,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u8 Z1207 8),Z5424,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7545 u40 40) u104 104),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2931 121)⟩,⟨⟨Z501,(R Z4276 u84 84),Z501,Z501⟩,⟨(R u91 Z1427 91),Z5736,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2421,Z3186⟩,⟨⟨Z739,Z4498,Z739,Z739⟩,⟨Z1606,Z6954,Z1606,Z1606⟩,(R Z2641 u123 123),Z3293⟩,⟨⟨(R u27 Z941 27),Z4686,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),(R (R Z7270 u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2793,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z5490,Z1242,Z1242⟩,⟨(R u44 Z2236 44),(R (R (R (R Z7609 u21 21) u40 40) u85 85) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨Z1505,Z5775,Z1505,Z1505⟩,(R u44 Z2448 44),Z3206⟩,⟨⟨Z773,Z4540,Z773,Z773⟩,⟨Z1643,Z7005,Z1643,Z1643⟩,Z2658,Z3309⟩,⟨⟨Z1095,Z4732,Z1095,Z1095⟩,⟨(R u37 (R u34 Z1910 34) 37),(R (R Z7373 u40 40) u104 104),(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,Z2815,Z3620⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R Z1354 u89 89),Z5555,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2307 101),(R (R Z7706 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3089⟩,⟨⟨(R u78 Z648 78),Z4388,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u78 Z1536 78),Z5850,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u121 Z2529 121),Z3246⟩,⟨⟨Z809,Z4588,Z809,Z809⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7074 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2685,Z3380⟩,⟨⟨Z1137,Z5266,Z1137,Z1137⟩,⟨(R u101 Z1995 101),Z7428,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2857,Z3727⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4216,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5634,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2367,(R (R Z7806 u40 40) u104 104),Z2367,Z2367⟩,(R u121 Z3143 121)⟩,⟨⟨(R u78 Z711 78),Z4446,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1560 27),(R (R Z6904 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2590 u98 98),Z3272⟩,⟨⟨Z896,Z4648,Z896,Z896⟩,⟨Z1814,(R (R Z7194 u40 40) u104 104),Z1814,Z1814⟩,Z2764,Z3489⟩,⟨⟨Z1182,(R Z5383 u84 84),Z1182,Z1182⟩,⟨(R u44 Z2130 44),(R (R Z7497 u21 21) u85 85),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z2886,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26467 ok26467)
