import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32737 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8658034785) (lf 1044925280483409956) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1026943873429831776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241696) (lf 9298194964217533874272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134706081079461) (lf 6493920524759159963662) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5436219407) (lf 3391803) (lf 990899676335702084) (lf 5436219407)) (node (lf 59927477723149) (lf 8265042150715703230492) (lf 59927477723149) (lf 59927477723149)) (node (lf 99740291233317385855844362) (lf 135799618797588) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1958123) (lf 891790796914212878) (lf 1958123) (lf 1958123))) (node (node (lf 1269787) (lf 3506557) (lf 9445804943405474496604) (lf 1269787)) (node (lf 134702859460757) (lf 8486403086197690269736) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 135805524607056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023651) (lf 9932767252) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165839) (lf 107214866432044) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 1144050653250650156) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 8191075021639542636556) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 792721500716531744) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483200005) (lf 1157564758855778496) (lf 8117450194722365145136) (lf 2483200005)) (node (lf 11342766243) (lf 6198817663272125448220) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 806229005090111500) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 8117261024846317568014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46731190542357) (lf 3162439) (lf 9445777908613570691140) (lf 46731190542357)) (node (lf 12819226767) (lf 9371954881531346681884) (lf 12819226767) (lf 12819226767)) (node (lf 5436448781) (lf 1112511164489383968) (lf 5436448781) (lf 5436448781)) (node (lf 138554371817676) (lf 140747018862606) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 18143888236557) (lf 954870333587488792) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 900815587817930796) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 1153057309057876060) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 9445777882225291624468) (lf 8389566517) (lf 8389566517))) (node (node (lf 7010483411371519295630) (lf 1135014320159031342) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311901) (lf 8412580087702768582708) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 8781532972581023940640) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13490266247) (lf 3277077) (lf 127555160834096) (lf 13490266247)) (node (lf 97318121824421) (lf 9150341751067296202780) (lf 97318121824421) (lf 97318121824421)) (node (lf 1859779) (lf 1112516660705427468) (lf 1859779) (lf 1859779)) (node (lf 8121032805) (lf 6493992582353198022670) (lf 8121032805) (lf 8121032805))) (node (node (lf 810733705035423890) (lf 3211615) (lf 9445777909713082318918) (lf 810733705035423890)) (node (lf 3288703017) (lf 1144001175226777630) (lf 3288703017) (lf 3288703017)) (node (lf 6376005711) (lf 16577331248) (lf 6376005711) (lf 6376005711)) (node (lf 7449976937) (lf 7231817312605183361044) (lf 7449976937) (lf 7449976937))) (node (node (lf 51129237020685) (lf 1008913529384468508) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639449) (lf 1135009369000722476) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 8117206980551277395980) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 8781442897289941483546) (lf 1040503) (lf 1040503))) (node (node (lf 6509830169) (lf 1008913531397734458) (lf 6509830169) (lf 6509830169)) (node (lf 139100905971869) (lf 8486529196882861523002) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490593) (lf 8781532961585907662860) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747966) (lf 129753110380576) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13691486349) (lf 3424553) (lf 120958896275516) (lf 13691486349)) (node (lf 8560118009301034123428) (lf 8264925057125391384604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 1112496869630050318) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 8707655914397899292686) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642887) (lf 3482023) (lf 1153049056546455632) (lf 14429642887)) (node (lf 483379) (lf 1116985074618040360) (lf 483379) (lf 483379)) (node (lf 663631) (lf 1112510067393658948) (lf 663631) (lf 663631)) (node (lf 8657903697) (lf 90169885884436) (lf 8657903697) (lf 8657903697))) (node (node (lf 103914654638221) (lf 1116999920575774750) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 1117009263874179116) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715324264476) (lf 8707529812508821061644) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153058410315284664) (lf 140747824168986) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1008911880453079192) (lf 1035937878545055816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 9150611991234194735176) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971941) (lf 127552744914956) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841401) (lf 792723699739787300) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548883) (lf 141304359002361) (lf 127554355527716) (lf 548883)) (node (lf 125905424130211) (lf 1144037463741677664) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421873) (lf 9372081019704308629600) (lf 106115691421873) (lf 106115691421873)) (node (lf 8707908163813707907236) (lf 81373390077966) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5436219425) (lf 3350935) (lf 1153029265336959044) (lf 5436219425)) (node (lf 91277957943850287122137102) (lf 9298059818845317169180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925325) (lf 1112485875318915098) (lf 1925325) (lf 1925325)) (node (lf 7315742821) (lf 9530114062) (lf 7315742821) (lf 7315742821))) (node (node (lf 85232590957988797898440714) (lf 3408255) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857885867424759956) (lf 9298113868637915480104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 140754065293392) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 1062930883168305172) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282395) (lf 117660831105068) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 8265096203806836424750) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 9445453618654073847820) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889361469) (lf 8781442900588476366880) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4764852231) (lf 3227907) (lf 891809488611885104) (lf 4764852231)) (node (lf 11745419427) (lf 8412426952121298173980) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 1112479277309526028) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266164902) (lf 6051252710184853962766) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980732527781374738436) (lf 3293515) (lf 999907975236288582) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 9150620974244193681436) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315628109) (lf 1071955128343183392) (lf 7315628109) (lf 7315628109)) (node (lf 8523735143) (lf 9445723835731228196878) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537051025429) (lf 1135014318682636312) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466535) (lf 837768490630152236) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951430) (lf 1112519965682810988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 87971265249306) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843072142) (lf 900827139937992756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570745373) (lf 9298113875234985246772) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329681) (lf 8117360102938608271372) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527069) (lf 8707755003485306273824) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13423149190) (lf 3424537) (lf 8560280138883256778800) (lf 13423149190)) (node (lf 128104984289447) (lf 810733698323677212) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 1153019920293822476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 738668409583337486) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954862087519273109) (lf 3539297) (lf 15838576720) (lf 954862087519273109)) (node (lf 401453) (lf 9298113863140357341214) (lf 401453) (lf 401453)) (node (lf 7449731143) (lf 1112518862144634928) (lf 7449731143) (lf 7449731143)) (node (lf 8657952873) (lf 6493974571253223391252) (lf 8657952873) (lf 8657952873))) (node (node (lf 88521223397517) (lf 1135014318951071772) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705081) (lf 1135012667535654956) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 8781289767206029213708) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 8707709964190497603610) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910173) (lf 1144021520219095098) (lf 106113677910173) (lf 106113677910173)) (node (lf 1135012671898730652) (lf 9372080998813587701818) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564941984) (lf 8560181039900245147660) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 8560280130087163756576) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 3154370575) (lf 3408175) (lf 130854501072956) (lf 3154370575)) (node (lf 15704998062) (lf 9371729701549977747484) (lf 15704998062) (lf 15704998062)) (node (lf 8486466154191170060422) (lf 12013649934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 103363622961166) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10330428900450345598996) (lf 3424633) (lf 129757136912476) (lf 10330428900450345598996)) (node (lf 1466515) (lf 8264925063722461151272) (lf 1466515) (lf 1466515)) (node (lf 794705) (lf 1112518863486812228) (lf 794705) (lf 794705)) (node (lf 13577380159482921549872) (lf 792714903646765076) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 121506572181645) (lf 878297596123529256) (lf 121506572181645) (lf 121506572181645)) (node (lf 11585104751533025091634) (lf 1144031961552699436) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218701) (lf 7231817308207136849932) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523849851) (lf 9445795899922336022554) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 963886881576763476) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 9371909876321398472788) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 8560280119092047478796) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083961) (lf 8781442902787499622436) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 1597575) (lf 141304358772929) (lf 8707854084876131860516) (lf 1597575)) (node (lf 125355601207458) (lf 1144039662764933220) (lf 125355601207458) (lf 125355601207458)) (node (lf 141300197744817) (lf 9298276031209849946212) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 8781316789903305113614) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3522881) (lf 130855037943876) (lf 10403094675)) (node (lf 16040468655) (lf 9298113862040845713436) (lf 16040468655) (lf 16040468655)) (node (lf 1794243) (lf 1112479278651703328) (lf 1794243) (lf 1794243)) (node (lf 7315693613) (lf 1062927584633421838) (lf 7315693613) (lf 7315693613))) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (node (lf 466983) (lf 9150611973642008690728) (lf 466983) (lf 466983)) (node (lf 1098999269653364932) (lf 16577822828) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 127553281785876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282383) (lf 136352529055788) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 9150611976940543574062) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612319) (lf 738667310071709708) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768237) (lf 8560136014899087638560) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1630343) (lf 3383707) (lf 11811815472) (lf 1630343)) (node (lf 15503515783) (lf 756690502258327580) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 1112496869495832588) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 720654011073822734) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86321931657363) (lf 3359063) (lf 120959567364166) (lf 86321931657363)) (node (lf 35737416622125) (lf 9372080982320913285148) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480325) (lf 12013830180) (lf 15906480325) (lf 15906480325)) (node (lf 131407411994799) (lf 8781695092272004923406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51131384569883) (lf 107212853051420) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023615) (lf 1035926877187244076) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 5903597691702104670220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 6493992588950267789338) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793625) (lf 1026927929504596020) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 7822320309438543102010) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 7231970430594467725324) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131228) (lf 999887084515360800) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 122891) (lf 3195163) (lf 8781695110963702595632) (lf 122891)) (node (lf 128104984289445) (lf 1008892084880769052) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026932878649893058) (lf 806232303759261710) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047028777) (lf 8707601871202370748430) (lf 7047028777) (lf 7047028777))) (node (node (lf 10268893331) (lf 3408231) (lf 1044956066809086032) (lf 10268893331)) (node (lf 532529) (lf 9372080983420424912926) (lf 532529) (lf 532529)) (node (lf 7449731087) (lf 1112516663926652988) (lf 7449731087) (lf 7449731087)) (node (lf 8657952817) (lf 720657309608706068) (lf 8657952817) (lf 8657952817))) (node (node (lf 103914386186389) (lf 878300893987373086) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622761) (lf 1026930672914726956) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 6051198665889813790732) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259515496) (lf 990876586591518746) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 123708011454623) (lf 1008913531800387648) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 9298185939426093072448) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 990868890010124300) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824383) (lf 8560289137286418513952) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 113261375774854) (lf 3391797) (lf 8781695117560772362300) (lf 113261375774854)) (node (lf 26941055082509) (lf 8264979100320919928860) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1112516660839645198) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 7305793436785970806798) (lf 1925227) (lf 1925227))) (node (node (lf 88520954929301) (lf 3539321) (lf 140752387571806) (lf 88520954929301)) (node (lf 93091568025198314593337380) (lf 9371729708147047514152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 135802974240838) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 7231970434992514236436) (lf 958563) (lf 958563))) (node (node (lf 8117288054694580748428) (lf 954870334661230632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105016045559963) (lf 1135030259721961516) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265136760400524181660) (lf 8559982881516640485388) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114833147) (lf 7305649331493499338784) (lf 17114833147) (lf 17114833147))) (node (node (lf 1859747) (lf 1117009268907638868) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 9150621005030519259220) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 8781695091172493295628) (lf 130307497681061) (lf 130307497681061)) (node (lf 8658083905) (lf 882795692287361060) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 106663500726406) (lf 141303956119745) (lf 8707709976285125509168) (lf 106663500726406)) (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 9372081032898448162936) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407277777095) (lf 6493947546356924235790) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161240211) (lf 3227973) (lf 9445723865418042146884) (lf 14161240211)) (node (lf 131404458762415) (lf 8412724189696705167388) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 98417028759584) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 122055320911886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 981886983818403986) (lf 878297595049787416) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 319511) (lf 9298194933431208296488) (lf 319511) (lf 319511)) (node (lf 9003002017000365523092) (lf 1112516666074136668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 8560280123490093989908) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218076311) (lf 878307492130979886) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977629) (lf 7822257255745224917044) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 8707601870102859120652) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180221) (lf 107762877497376) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355901063) (lf 3293453) (lf 1062946276331094064) (lf 13355901063)) (node (lf 10920940892388331929636) (lf 7822176177757792567324) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 581699) (lf 12013633548) (lf 581699) (lf 581699)) (node (lf 7047274569) (lf 8560009904213916385294) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516339658901) (lf 3244381) (lf 140750776959046) (lf 99516339658901)) (node (lf 4362477615) (lf 900806791724892190) (lf 4362477615) (lf 4362477615)) (node (lf 15906480269) (lf 1112519960850972708) (lf 15906480269) (lf 15906480269)) (node (lf 1076488969238724782) (lf 9445804900524521013262) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 33537319477261) (lf 878307490923020316) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 954865381221548076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 7231763265011608305676) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 7305703371390492999706) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342732825) (lf 1144021519816441908) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021021) (lf 9150539925943575281722) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 882782498147827724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9335178535360133824700) (lf 1153009474127659040) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 81000834017453136196747268) (lf 3227941) (lf 8707746011679214305340) (lf 81000834017453136196747268)) (node (lf 12416589993) (lf 1134992876326191132) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 806241099852414990) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 792711605111881742) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546515) (lf 3309933) (lf 1071978764487606352) (lf 10671546515)) (node (lf 12886352046) (lf 954855485616783400) (lf 12886352046) (lf 12886352046)) (node (lf 16040845519) (lf 107764152664132) (lf 16040845519) (lf 16040845519)) (node (lf 7315726385) (lf 8707583860102396117012) (lf 7315726385) (lf 7315726385))) (node (node (lf 121508719730843) (lf 963877533244899358) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526425) (lf 1144024264971190316) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726983244) (lf 666609716033650700) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13872528070710259417144) (lf 1153006175592775706) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 123708011454617) (lf 1135014321366990912) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 8412670170690432434248) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 1071933684510752780) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099733975230) (lf 8781695102167609573408) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 3288457229) (lf 3359031) (lf 8560181070686570725444) (lf 3288457229)) (node (lf 59926672416781) (lf 9297996768450533867548) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 1153057303823384590) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 8191237152325639897102) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715631349909) (lf 3391869) (lf 9445732885811436437596) (lf 101715631349909)) (node (lf 103916265447573) (lf 9150422822457658785832) (lf 103916265447573) (lf 103916265447573)) (node (lf 8043744303020015894674) (lf 120958292295760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 107762072190996) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615890572) (lf 1116999921246863400) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001394393243) (lf 1135032458745249836) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976408625308) (lf 7231844329804901122060) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 8560027928508030550048) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 1026938375871692886) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862567473) (lf 9372081013107238862932) (lf 70922862567473) (lf 70922862567473)) (node (lf 134705812644037) (lf 9445804899425009385484) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590849) (lf 891802891542118436) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 155655) (lf 8658034753) (lf 1062939679261327396) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1035951072684589152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288176160) (lf 9371981940512506298464) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 130307497435301) (lf 6936642382528994508814) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288604685) (lf 3522875) (lf 1044942872669454404) (lf 3288604685)) (node (lf 1433647) (lf 8412616103305648078876) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 12013699092) (lf 1695949) (lf 1695949)) (node (lf 1925347) (lf 108861181181966) (lf 1925347) (lf 1925347))) (node (node (lf 32437673631771) (lf 3539325) (lf 8781713156148537688168) (lf 32437673631771)) (node (lf 134702322458773) (lf 9150485872852442087464) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785989) (lf 130853897093200) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 990873288056635412) (lf 2023635) (lf 2023635))) (node (node (lf 52228882915343) (lf 107215269134380) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026805) (lf 1144052852273938476) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 8560009903114404757516) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 96767761055776) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 1157563659344150720) (lf 8560172052492199690288) (lf 4630683653)) (node (lf 11745435815) (lf 711654505984540700) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 1112473779751305228) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 8559982882616152113166) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801155093) (lf 3211591) (lf 8781713136357328388164) (lf 46732801155093)) (node (lf 16040583343) (lf 8486529180390187106332) (lf 16040583343) (lf 16040583343)) (node (lf 6241755205) (lf 1112516662047604768) (lf 6241755205) (lf 6241755205)) (node (lf 1135037413930598604) (lf 8560280120191559106574) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 33537319477275) (lf 1008913529116033048) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515671) (lf 1008901980485435436) (lf 1515671) (lf 1515671)) (node (lf 122609976631495) (lf 1112516666208354398) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 6051252716781923729434) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191075032088930599054) (lf 1144021519413788718) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33538661785629) (lf 9298023803242437673012) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051153) (lf 7305703363693911605260) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653533) (lf 891800692518862880) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13490266265) (lf 3293461) (lf 129754184122416) (lf 13490266265)) (node (lf 11342766245) (lf 9297915703657241051164) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 1062947927746248716) (lf 1613893) (lf 1613893)) (node (lf 7047258185) (lf 6936714440123032567822) (lf 7047258185) (lf 7047258185))) (node (node (lf 954848893111279762) (lf 3318163) (lf 14764703824) (lf 954848893111279762)) (node (lf 3288703017) (lf 9297942726354516951070) (lf 3288703017) (lf 3288703017)) (node (lf 7449747535) (lf 1112510066051481648) (lf 7449747535) (lf 7449747535)) (node (lf 8657952877) (lf 693635711844433940) (lf 8657952877) (lf 8657952877))) (node (node (lf 51131384569877) (lf 1026927927893983260) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639541) (lf 1008911876090232876) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 8190993956846249820172) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 7231970438291049119770) (lf 974951) (lf 974951))) (node (node (lf 53330676293657) (lf 1035935129162006586) (lf 53330676293657) (lf 53330676293657)) (node (lf 864795044787683484) (lf 9150611983537613340730) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345474209) (lf 9445615748240659480588) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 130852622024736) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13691486349) (lf 3457321) (lf 122058407919676) (lf 13691486349)) (node (lf 15772115119) (lf 8412499009715336232988) (lf 15772115119) (lf 15772115119)) (node (lf 127007083520135) (lf 1112497969141694478) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474212521) (lf 8781442890692871716878) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 1071986461069115472) (lf 7895918115861830975622)) (node (lf 1482931) (lf 1134999473395957800) (lf 1482931) (lf 1482931)) (node (lf 663629) (lf 1112511166905303108) (lf 663629) (lf 663629)) (node (lf 8657903665) (lf 8707601874500905631764) (lf 8657903665) (lf 8657903665))) (node (node (lf 121506840682637) (lf 1135014319085289502) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 1135023662652096556) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218715) (lf 5903651734897633214476) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 8560280126788628873242) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1008911880453062808) (lf 1117002671837872200) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575599) (lf 9298185943824139583560) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 129751768203276) (lf 57731139018789) (lf 57731139018789)) (node (lf 8658083965) (lf 96768029491236) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002337) (lf 129753378816036) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1035953271707844708) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421857) (lf 9150621013826612281444) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003056068993060733092) (lf 8117234003248553295886) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3375425) (lf 120959433146436) (lf 1204243)) (node (lf 11879702695) (lf 8265096193911231774748) (lf 11879702695) (lf 11879702695)) (node (lf 1695939) (lf 98416626106394) (lf 1695939) (lf 1695939)) (node (lf 8389501035) (lf 990869989521752078) (lf 8389501035) (lf 8389501035))) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 9371900844932887904296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 14765416540) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 1071938082557263892) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326811) (lf 123158389325868) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504365) (lf 9150539919346505515054) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025097375) (lf 6493992581253686394892) (lf 123710025097375) (lf 123710025097375)) (node (lf 68726792364093) (lf 7305757417884556427296) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1171591) (lf 3326211) (lf 108863462883376) (lf 1171591)) (node (lf 15503515811) (lf 9150296715071022415900) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 806241099718197260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 6493974567954688507918) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840614172431630340) (lf 3342667) (lf 1062958370958999622) (lf 83418980840614172431630340)) (node (lf 8781505959783715618958) (lf 9298194926834138529820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241755149) (lf 882803944261713956) (lf 6241755149) (lf 6241755149)) (node (lf 7449927727) (lf 8560289127390813863950) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129237069845) (lf 1144021517937393688) (lf 51129237069845) (lf 51129237069845)) (node (lf 1466519) (lf 864790088797028396) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951382) (lf 1153051258992459884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 8117288053041151606810) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919622172) (lf 9298167918430513791028) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332689952801) (lf 8560081960708442816524) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527037) (lf 8781541979780278698016) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 109962438312070) (lf 3490073) (lf 8707854091473201627184) (lf 109962438312070)) (node (lf 15637749927) (lf 837755296490553372) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943859833552900) (lf 1153057303689166860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139051561) (lf 90169483231246) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2080579607) (lf 3391845) (lf 15972810832) (lf 2080579607)) (node (lf 4362477609) (lf 9298167906335885885470) (lf 4362477609) (lf 4362477609)) (node (lf 5302181903) (lf 1112519961656279088) (lf 5302181903) (lf 5302181903)) (node (lf 7449944145) (lf 6936696429023057936404) (lf 7449944145) (lf 7449944145))) (node (node (lf 103914654638235) (lf 1144021518205829148) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639529) (lf 1144019866924613676) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 9445372553860781031436) (lf 16846119067) (lf 16846119067)) (node (lf 2023655) (lf 882790194729222170) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954589) (lf 900827140743299136) (lf 123705863954589) (lf 123705863954589)) (node (lf 1135011022429913244) (lf 9150593972437638709312) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140752589668512) (lf 8781541968785162420236) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358887615) (lf 8707854082677108604960) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 81605370723245044522893318) (lf 3440943) (lf 140750105870396) (lf 81605370723245044522893318)) (node (lf 15704998050) (lf 9371756723147742019612) (lf 15704998050) (lf 15704998050)) (node (lf 8486466157489704943750) (lf 1112510063769780238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 8117414147233648443406) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1261038683667218452) (lf 3449251) (lf 130856648556636) (lf 1261038683667218452)) (node (lf 1482805) (lf 8412499016312405999656) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1071964475467087940) (lf 5839167571) (lf 5839167571)) (node (lf 13577380159482652917808) (lf 96766955749396) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 121508719730837) (lf 878300894658461736) (lf 121508719730837) (lf 121508719730837)) (node (lf 94905178124558541550665754) (lf 1026943867054456876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 693631313797922828) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 6493992592248802672672) (lf 8389615675) (lf 8389615675))) (node (node (lf 15235063971) (lf 1008922877850550356) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 8412724220483030745172) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 8707854071681992327180) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808609) (lf 7231970443788607258660) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335443) (lf 141304224751841) (lf 8781650068370359042084) (lf 1335443)) (node (lf 1026919682362613922) (lf 1117019164512288870) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197744801) (lf 9372063007504822370404) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616135) (lf 9445399576558056931342) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 3547567) (lf 140750642741316) (lf 14161191059)) (node (lf 97318524477583) (lf 9371900838335818137628) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 806241101060374560) (lf 1925315) (lf 1925315)) (node (lf 8389500973) (lf 1071934784022380558) (lf 8389500973) (lf 8389500973))) (node (node (lf 837756402579759250) (lf 878287699444989976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466967) (lf 9298185926231953539112) (lf 466967) (lf 466967)) (node (lf 990909030104334484) (lf 15973376110) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 129752305074196) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326799) (lf 138551552344108) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860077) (lf 9298194936729743179822) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 90169349013516) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 8781496943784004911136) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 10134610055) (lf 3178765) (lf 990888681219424304) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 6420223628153316507676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602263833815416992) (lf 1112497969007476748) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498697) (lf 87970459942926) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516071190675) (lf 3490135) (lf 122059079008326) (lf 99516071190675)) (node (lf 3288719405) (lf 6420223629252828135454) (lf 3288719405) (lf 3288719405)) (node (lf 13758931085) (lf 16577232932) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 9445777878926756741134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 878297595318222876) (lf 18143888187405) (lf 18143888187405)) (node (lf 1368215) (lf 1135006070465789996) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 6051171644292049518604) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 6936714446720102334490) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362346527) (lf 1035935128759353396) (lf 4362346527) (lf 4362346527)) (node (lf 139101174472891) (lf 9298059835337991585850) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313249) (lf 103363488743436) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131196) (lf 1044923081460154400) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 221195) (lf 3244315) (lf 8781713125362212110384) (lf 221195)) (node (lf 12416524453) (lf 1026906483658686492) (lf 12416524453) (lf 12416524453)) (node (lf 1026937276696404162) (lf 1112477078420455438) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835916005) (lf 8781388847497343172622) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10671562903) (lf 3424615) (lf 1071977664975962192) (lf 10671562903)) (node (lf 106114751783081) (lf 837761893560320040) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 1062952878165819452) (lf 14966972615) (lf 14966972615)) (node (lf 7449747505) (lf 87970862596116) (lf 7449747505) (lf 7449747505))) (node (node (lf 121506572230805) (lf 878304192522305566) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622745) (lf 1035937872303685676) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 6493920523659648335884) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950943288) (lf 1044919782925271066) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 106113677893785) (lf 1026927930309902400) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 9298276011418640646208) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 999876089399083020) (lf 15772459235) (lf 15772459235)) (node (lf 140203773386943) (lf 8707863089876363362336) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 113261375897743) (lf 3424565) (lf 891820483728162884) (lf 113261375897743)) (node (lf 59926672416805) (lf 8412553052910864777244) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 1062947927880466446) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 882783597659455502) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893333) (lf 3187075) (lf 129757942218856) (lf 10268893333)) (node (lf 93091568025198314593337364) (lf 7822257249148155150376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 16577511494) (lf 14698602707) (lf 14698602707)) (node (lf 1007715) (lf 8117414150532183326740) (lf 1007715) (lf 1007715))) (node (node (lf 8117414157133615939732) (lf 1008913530189774888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001528627387) (lf 1144037459110920236) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811344028) (lf 6051252709085342334988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599019) (lf 738678305187987488) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 9298194957620464107604) (lf 17114325151) (lf 17114325151)) (node (lf 134706081112293) (lf 9445777877827245113356) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 107763145932836) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1409392645) (lf 1157564759124410592) (lf 7305793455477668479024) (lf 1409392645)) (node (lf 3154452519) (lf 1144050657881211000) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 806222408020246540) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 6936669404126758780942) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 9445732872617296904260) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 8486511165991677591580) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448837) (lf 135800424103968) (lf 5436448837) (lf 5436448837)) (node (lf 1135037413930598604) (lf 127552879132686) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 981886983952621714) (lf 878300893584719896) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123072213014) (lf 9371981909726180720680) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653250196) (lf 1062970470351863900) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131061) (lf 8707854076080038838292) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014032031887) (lf 963877534318641198) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 9297996781644673400884) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 8781388846397831544844) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067049149) (lf 8117450185926272122912) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 1071953475720052784) (lf 13356032135)) (node (lf 10920940896786378440740) (lf 8264898035527627112476) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1614019) (lf 16577036300) (lf 1614019) (lf 1614019)) (node (lf 7047274537) (lf 8707583856803861233678) (lf 7047274537) (lf 7047274537))) (node (node (lf 117108525703317) (lf 3277149) (lf 8781641079862801956934) (lf 117108525703317)) (node (lf 4362477615) (lf 963857187447603230) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472097415308) (lf 98418102501424) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144045712696787118) (lf 5903651739295679725588) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51129505521677) (lf 900827138327379996) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 1008908577555300396) (lf 1515577) (lf 1515577)) (node (lf 14967087323) (lf 7305550241306580729868) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 96767358402586) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362346525) (lf 878307492936286266) (lf 4362346525) (lf 4362346525)) (node (lf 106115557138589) (lf 9298113878533520130106) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976316379168) (lf 107761535320076) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445872510601273245884) (lf 120957017227296) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1278093) (lf 3309861) (lf 9445615774628938547260) (lf 1278093)) (node (lf 128105521225897) (lf 1144000075715149852) (lf 128105521225897) (lf 128105521225897)) (node (lf 98530627489893313900199942) (lf 1112485874513608718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 96766553096206) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429642899) (lf 3285391) (lf 1153043558988234832) (lf 14429642899)) (node (lf 105564995961000) (lf 1008898681950535720) (lf 105564995961000) (lf 105564995961000)) (node (lf 14966972559) (lf 135802840023108) (lf 14966972559) (lf 14966972559)) (node (lf 8657936465) (lf 8781370836397368541204) (lf 8657936465) (lf 8657936465))) (node (node (lf 88521223348365) (lf 1008913529518686238) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 1008922871206674476) (lf 16711688377) (lf 16711688377)) (node (lf 105180088500219139439820828) (lf 81373255860236) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141303956185273) (lf 120956614574106) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 864779649745649816) (lf 1144021520621748288) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341883) (lf 9371900862525073948744) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 1152998479011381260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881518900173848766) (lf 9445804910420125663264) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 5435940877) (lf 3424567) (lf 8707755023276515573828) (lf 5435940877)) (node (lf 33538124849165) (lf 9371783744745506291740) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 1112477078823108628) (lf 15638012101) (lf 15638012101)) (node (lf 1941739) (lf 8560172033800502018062) (lf 1941739) (lf 1941739))) (node (node (lf 12416393365) (lf 3416479) (lf 8707908158857985982556) (lf 12416393365)) (node (lf 101716973625493) (lf 9297996775047603634216) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 127555362160720) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 8117450179329202356244) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 1135014319756378152) (lf 1302559) (lf 1302559)) (node (lf 12819325083) (lf 1117019159478976556) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 720652911562194956) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 8707601881097975398432) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567457) (lf 9298167937122211463254) (lf 70922862567457) (lf 70922862567457)) (node (lf 134705812644005) (lf 5682263785514463297550) (lf 134705812644005) (lf 134705812644005)) (node (lf 8658067553) (lf 108862657576996) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 286727) (lf 70926620958785) (lf 1071946878650286116) (lf 286727)) (node (lf 88255274414894044227608580) (lf 1117015865977405536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268019740704) (lf 9298276029010826690656) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9003074085041039229124) (lf 7305577264003856629774) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436088333) (lf 3309885) (lf 1062957271447371844) (lf 5436088333)) (node (lf 11142328850567662002214) (lf 8486403079600620503068) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1679555) (lf 1062947928283119636) (lf 1679555) (lf 1679555)) (node (lf 2056427) (lf 8117459183229922230286) (lf 2056427) (lf 2056427))) (node (node (lf 85232590831888008332066826) (lf 3359103) (lf 9445804950002544263272) (lf 85232590831888008332066826)) (node (lf 6936804533563976614036) (lf 8265096200508301541416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 135805658841168) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 999880487445594132) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615255) (lf 109964249595948) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026797) (lf 9297996778346138517550) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 8707583855704349605900) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 8560081971703559094304) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 8707746005082144538672) (lf 4630814725)) (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 806232303625043980) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 8781343811501069385742) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801187861) (lf 3162443) (lf 9445795923012080205892) (lf 46732801187861)) (node (lf 16040452239) (lf 9150611967044938924060) (lf 16040452239) (lf 16040452239)) (node (lf 7315497029) (lf 1062947929088426016) (lf 7315497029) (lf 7315497029)) (node (lf 138554371768524) (lf 8707854072781503954958) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 51129505521691) (lf 1035935126880305176) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023609) (lf 1026916379263352876) (lf 2023609) (lf 2023609)) (node (lf 118211661586583) (lf 1112518865902731368) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 6936696432321592819738) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843104918) (lf 878304193998700596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 8265042163909842763828) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329693) (lf 792710505600253964) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653501) (lf 108862389141536) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11275534470) (lf 3375385) (lf 130853695766576) (lf 11275534470)) (node (lf 128104447402149) (lf 9371702679952213475356) (lf 128104447402149) (lf 128104447402149)) (node (lf 55531042054213) (lf 1112518859728715788) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258153) (lf 7231862345302922264590) (lf 7047258153) (lf 7047258153))) (node (node (lf 954862087250813074) (lf 3490145) (lf 14898937936) (lf 954862087250813074)) (node (lf 4362477613) (lf 8486403080700132130846) (lf 4362477613) (lf 4362477613)) (node (lf 5436465167) (lf 1112516663121346608) (lf 5436465167) (lf 5436465167)) (node (lf 7449976913) (lf 84672327663636) (lf 7449976913) (lf 7449976913))) (node (node (lf 51131384569869) (lf 1035935127148740636) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 1026926274868150316) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 8559928838321111941132) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 8117414153830718210074) (lf 974935) (lf 974935))) (node (node (lf 6510092321) (lf 1116999922454822970) (lf 6510092321) (lf 6510092321)) (node (lf 1135012671898730676) (lf 9298194943326812946490) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140752589668572) (lf 891789697402585100) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711701987074490430) (lf 140748226822176) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1171471) (lf 3522857) (lf 127555966140476) (lf 1171471)) (node (lf 12483674274) (lf 9150368772665060474908) (lf 12483674274) (lf 12483674274)) (node (lf 7896134315035445444742) (lf 98415820800014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 7231970431693979353102) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1253401) (lf 3375481) (lf 1153052355081388112) (lf 1253401)) (node (lf 1532083) (lf 6862972514117985091624) (lf 1532083) (lf 1532083)) (node (lf 6510223433) (lf 1112516664463523908) (lf 6510223433) (lf 6510223433)) (node (lf 7047094321) (lf 7231916391796985692180) (lf 7047094321) (lf 7047094321))) (node (node (lf 121508719763613) (lf 1144021518340046878) (lf 121508719763613) (lf 121508719763613)) (node (lf 1531963) (lf 1144030862041055276) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 6493947545257412608012) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315186360) (lf 8707854079378573721626) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1335331) (lf 1135017070347386952) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 130851279847436) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841377) (lf 8117360116132747804708) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 130852890460196) (lf 1204359)) (node (lf 125906229469349) (lf 1117018065000661092) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 9298194966416557129828) (lf 141300197744829) (lf 141300197744829)) (node (lf 9003074083391570215076) (lf 8559955861018387841038) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3408193) (lf 127556503011396) (lf 1812111379)) (node (lf 12819243183) (lf 8412670146501176623132) (lf 12819243183) (lf 12819243183)) (node (lf 1794255) (lf 1112516661644951578) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 999877188910710798) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857884217955877012) (lf 9298167911833444024360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 15570722920) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859763) (lf 1153002877057892372) (lf 1859763) (lf 1859763))) (node (node (lf 88521357582479) (lf 125357412614188) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504349) (lf 9298113871936450363438) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 6936714439023520940044) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 103364830920736) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1237127) (lf 3514795) (lf 8117459201921619902512) (lf 1237127)) (node (lf 11745419399) (lf 9297870667660967264284) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545760) (lf 1112485874379390988) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 6936696425724523053070) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371454885892) (lf 3391829) (lf 1071965570347958342) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 9298275991627431346204) (lf 1450033) (lf 1450033)) (node (lf 7315496973) (lf 98417297195044) (lf 7315496973) (lf 7315496973)) (node (lf 8523735087) (lf 8781650056275731136526) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537051025421) (lf 878288799225069596) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564839) (lf 1008905279020367916) (lf 1564839) (lf 1564839)) (node (lf 1108003719927611542) (lf 1153057310265835630) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 8560009910810986151962) (lf 16712114389) (lf 16712114389))) (node (node (lf 1318945) (lf 963877534721294388) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 9298185932829023305780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329633) (lf 8707655913298387664908) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664395965) (lf 10738073632) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13423149208) (lf 3522841) (lf 8781641067768174051376) (lf 13423149208)) (node (lf 101716705222821) (lf 900805692213264412) (lf 101716705222821) (lf 101716705222821)) (node (lf 125908377215173) (lf 806225706689396750) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032777) (lf 8117306060842591354894) (lf 8121032777) (lf 8121032777))) (node (node (lf 5838675991) (lf 3457381) (lf 17180917840) (lf 5838675991)) (node (lf 4362477609) (lf 9371954882630858309662) (lf 4362477609) (lf 4362477609)) (node (lf 7449862223) (lf 1112496872717058108) (lf 7449862223) (lf 7449862223)) (node (lf 7449944113) (lf 7231844334202947633172) (lf 7449944113) (lf 7449944113))) (node (node (lf 121506840682651) (lf 107212987269150) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 954873077803057196) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 5682263784414951669772) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 891797393983979546) (lf 2023639) (lf 2023639))) (node (node (lf 106113677910169) (lf 954870336271843392) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671898681500) (lf 9298167925027583557696) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140752589652128) (lf 9445624755439914237964) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358756543) (lf 8781641058972081029152) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 95668115988614) (lf 3522863) (lf 8560280145480326545468) (lf 95668115988614)) (node (lf 128655344124066) (lf 7379535384781250838556) (lf 128655344124066) (lf 128655344124066)) (node (lf 1646665) (lf 1112511163281424398) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 8560136005003482988558) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1261038684137005078) (lf 3473785) (lf 140752253354076) (lf 1261038684137005078)) (node (lf 33538930286613) (lf 9150368779262130241576) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430150867) (lf 1112519962998456388) (lf 14430150867) (lf 14430150867)) (node (lf 13577380158383141290032) (lf 8117360107336654782484) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 121508719730829) (lf 878304193193394216) (lf 121508719730829) (lf 121508719730829)) (node (lf 11585104751532957909018) (lf 1035951066443415596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053717661) (lf 84671790792716) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833451) (lf 6936714450018637217824) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368227) (lf 1026937276360065108) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 9298167936022699835476) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 9445732841830971326476) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808577) (lf 103365099356196) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597587) (lf 141304224751809) (lf 8707908128071660404772) (lf 1597587)) (node (lf 125356406513826) (lf 1135033563021803622) (lf 125356406513826) (lf 125356406513826)) (node (lf 106115557171377) (lf 9298276032309361573990) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 5903651735997144842254) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3178821) (lf 8560280149878373056580) (lf 10403111059)) (node (lf 131403519221927) (lf 8265105201110486532124) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 1112485875721568288) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 1152999578523009038) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 981871590655615122) (lf 878294296514854936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516135) (lf 9371972902526925963304) (lf 516135) (lf 516135)) (node (lf 1098999269653364884) (lf 16577839214) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 130851816718356) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365609119) (lf 139651063988268) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 8117306059743079727116) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768189) (lf 7305793446681575456800) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 999895880608383024) (lf 11208351879)) (node (lf 1384489) (lf 6862945485923151052828) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 98415686582284) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 8117288046444081840142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108257235091) (lf 3178845) (lf 127556637229126) (lf 117108257235091)) (node (lf 3288719405) (lf 7822176178857304195102) (lf 3288719405) (lf 3288719405)) (node (lf 15906611405) (lf 1112516662316040228) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696983758) (lf 8781713106670514438158) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537319477269) (lf 878300893853155356) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023591) (lf 864793387331960876) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 6493893502061884063756) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 738675006653104154) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830175) (lf 1116999922052169780) (lf 6509830175) (lf 6509830175)) (node (lf 103916399665309) (lf 7896161328929044070458) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010214945) (lf 8117414146134136815628) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345000124) (lf 1062937480238071840) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1155085) (lf 3277083) (lf 107764756545596) (lf 1155085)) (node (lf 128105521160357) (lf 1035913683047645212) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276964839618) (lf 806234502782550030) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608659657) (lf 7231916388498450808846) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893319) (lf 3178861) (lf 1153042459476590672) (lf 10268893319)) (node (lf 105564995961000) (lf 864783491727196200) (lf 105564995961000) (lf 105564995961000)) (node (lf 16040714439) (lf 1112519962461585468) (lf 16040714439) (lf 16040714439)) (node (lf 8657936489) (lf 8117288049742616723476) (lf 8657936489) (lf 8657936489))) (node (node (lf 103914386186381) (lf 878307491057238046) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 1117002666804314156) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 6936642381429482881036) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259515448) (lf 1062934181703188506) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123705863938201) (lf 1035935129564659776) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 9372062987713613070400) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 1044912086343876620) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106334) (lf 8781650066171335786528) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 927837191354310790) (lf 3473717) (lf 108864805060676) (lf 927837191354310790)) (node (lf 33538393350157) (lf 8486340029205837201436) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874309) (lf 1112518859862933518) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 107761669537806) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805780631) (lf 3219847) (lf 130857722298476) (lf 10805780631)) (node (lf 93091568007182266614972436) (lf 8412553059507934543912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 1466448) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8560136008302017871892) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615939724) (lf 1026927928699289640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107355) (lf 1035953265466703916) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811278492) (lf 6493974566855176880140) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599003) (lf 90170691190816) (lf 16980599003) (lf 16980599003))) (node (node (lf 29140078338083) (lf 1144030866671910996) (lf 29140078338083) (lf 29140078338083)) (node (lf 1581121) (lf 9298276022413756923988) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 8781713105571002810380) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658067577) (lf 8117450188125295378468) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 2483134469) (lf 1157564759124410560) (lf 882802289357127728) (lf 2483134469)) (node (lf 6912548903) (lf 1144052856904466556) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 1112467182681440268) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608413863) (lf 693632413309550606) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1220629) (lf 3293509) (lf 8707908145663846449220) (lf 1220629)) (node (lf 11745419407) (lf 9150593952646429409308) (lf 11745419407) (lf 11745419407)) (node (lf 6241787981) (lf 16577200160) (lf 6241787981) (lf 6241787981)) (node (lf 138554371817700) (lf 129751902421006) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1286173) (lf 878304192119652376) (lf 1286173) (lf 1286173)) (node (lf 1515699) (lf 9372080988917983051816) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 1112518865097424988) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 9445732846229017837588) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 1008913530592428078) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221912093) (lf 7822284277342989189172) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918370892693662) (lf 9445471633052583362572) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719085) (lf 8191237162221244547104) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11342651527) (lf 3162383) (lf 120958090969136) (lf 11342651527)) (node (lf 10920940896786848227366) (lf 8412471988117571960860) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1630403) (lf 1112510063635562508) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 8781370833098833657870) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136316053) (lf 3342685) (lf 8781650087062056714310) (lf 117110136316053)) (node (lf 401455) (lf 1008893184392396830) (lf 401455) (lf 401455)) (node (lf 1695823) (lf 135801497845808) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 6493947549655459119124) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51131384602653) (lf 954870333855924252) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 1026922976333217836) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 639588118269378572) (lf 14832853203) (lf 14832853203)) (node (lf 9298276040562678857908) (lf 8117360110635189665818) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6509830173) (lf 954870335869190202) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472885) (lf 9298122885732774887482) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 8117450174931155845132) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 122056528871456) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13691486349) (lf 3375401) (lf 108864268189756) (lf 13691486349)) (node (lf 15637815465) (lf 6862972507520915324956) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 846775145766289422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608430249) (lf 8117360104038119899150) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546503) (lf 3441009) (lf 1062977062656868432) (lf 10671546503)) (node (lf 12886352040) (lf 1026913080728453160) (lf 12886352040) (lf 12886352040)) (node (lf 16040714383) (lf 13154803780) (lf 16040714383) (lf 16040714383)) (node (lf 8657936433) (lf 6493992585651732906004) (lf 8657936433) (lf 8657936433))) (node (node (lf 103914654638229) (lf 1026927928028200990) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416524441) (lf 1026937269984591916) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715726917660) (lf 8117234002149041668108) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153058410315284712) (lf 127553684439066) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1008894837821505688) (lf 1008916280780783688) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341871) (lf 8412724213885960978504) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 120955675049996) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 6936768495413189017636) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 3288604687) (lf 3473719) (lf 8781541999571487998020) (lf 3288604687)) (node (lf 59927477723173) (lf 9371810766343270563868) (lf 59927477723173) (lf 59927477723173)) (node (lf 127556839325892) (lf 1112485874916261908) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943843) (lf 8707745986390446866446) (lf 16040943843) (lf 16040943843))) (node (node (lf 12416458905) (lf 3441021) (lf 8781695135152958406748) (lf 12416458905)) (node (lf 103915996881045) (lf 8265006128515753967656) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 135805256138832) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 891794095449096212) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454287) (lf 1144021519011135528) (lf 18144022454287) (lf 18144022454287)) (node (lf 16845856923) (lf 1135033558256893996) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701911) (lf 87970325725196) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 8781388857392947822624) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894341157) (lf 1135024766928781398) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862469153) (lf 9372081014206750490710) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108474179749) (lf 5903624714399380570126) (lf 128108474179749) (lf 128108474179749)) (node (lf 8658067521) (lf 11006509092) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 286739) (lf 8657838145) (lf 1153011673150914596) (lf 286739)) (node (lf 99517145063587) (lf 1135030264486920288) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228420168508112928) (lf 9372063005305799114848) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9003074085041039229092) (lf 666610815545278478) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5436219405) (lf 3326269) (lf 1071964470836330564) (lf 5436219405)) (node (lf 11142328850567662002190) (lf 9150485866255372320796) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1794253) (lf 1112518860265586708) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 8560181040999756775438) (lf 1941613) (lf 1941613))) (node (node (lf 85232590957989897477251082) (lf 3383707) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 8486457129393218813992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 140749501890640) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 1044916484390387732) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615247) (lf 116561319460908) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026781) (lf 8265006131814288850990) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 8781370831999322030092) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 8707655924293503942688) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1105927) (lf 3195139) (lf 8781532981377116962864) (lf 1105927)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 1112477078286237708) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 9445426598155821203470) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83417800140907063963435012) (lf 3260747) (lf 13288210502) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 9298185919634883772444) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167947789) (lf 1112518861070893088) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 8781641049076476379150) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 1116999920173121560) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564851) (lf 1035923578652311596) (lf 1564851) (lf 1564851)) (node (lf 122609976533143) (lf 1112519965414375528) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 720660608143589402) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104910) (lf 878307492533633076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810909) (lf 8412616116499787612212) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051105) (lf 96766418878476) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224522429) (lf 8117459193125526880288) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13423018118) (lf 3408153) (lf 140749300564016) (lf 13423018118)) (node (lf 11879653543) (lf 783712100156801052) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 1112519959240359948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 7305649321597894688782) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954862087519248530) (lf 3514795) (lf 15570108496) (lf 954862087519248530)) (node (lf 4362477613) (lf 9150539910550412492830) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 1062947930162167856) (lf 6375989319) (lf 6375989319)) (node (lf 7449976881) (lf 8117261028144852451348) (lf 7449976881) (lf 7449976881))) (node (node (lf 88521223397525) (lf 1116999920441557020) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543129) (lf 1116998268757737516) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 8707502790911056789516) (lf 14967070875) (lf 14967070875)) (node (lf 2040055) (lf 8560136011600552755226) (lf 2040055) (lf 2040055))) (node (node (lf 88521357631641) (lf 1135014320964337722) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697948) (lf 9298276008120105762874) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709958095008) (lf 108861046964236) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985967) (lf 8191345248612301635616) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2080497671) (lf 3359023) (lf 129754989428796) (lf 2080497671)) (node (lf 15704899746) (lf 9297942725255005323292) (lf 15704899746) (lf 15704899746)) (node (lf 8486430125394151096454) (lf 135799216144398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 7305757407988951777294) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1261025489527685140) (lf 3408249) (lf 122060555403356) (lf 1261025489527685140)) (node (lf 1466531) (lf 7822203205952626606120) (lf 1466531) (lf 1466531)) (node (lf 663625) (lf 1062957276212330564) (lf 663625) (lf 663625)) (node (lf 8657707057) (lf 7305703368091958116372) (lf 8657707057) (lf 8657707057))) (node (node (lf 103914386137229) (lf 107213658357800) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638710399003) (lf 1008923970718318636) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890928797) (lf 6936669403027247153164) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 9445777885523826507802) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 1144024269602144328) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 9372081006510169096264) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 140746884644876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841345) (lf 8707655926492527198244) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 140748495257636) (lf 1335431)) (node (lf 98967322140834) (lf 1135032463510175844) (lf 98967322140834) (lf 98967322140834)) (node (lf 106115691323553) (lf 9371981942711529554020) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041038983332) (lf 8707529813608332689422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 3440961) (lf 129755526299716) (lf 10134659219)) (node (lf 11879702671) (lf 9150539909450900865052) (lf 11879702671) (lf 11879702671)) (node (lf 1925327) (lf 1112519960179884058) (lf 1925327) (lf 1925327)) (node (lf 8389501029) (lf 1044913185855504398) (lf 8389501029) (lf 8389501029))) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 8486529186987256873000) (lf 516153) (lf 516153)) (node (lf 134704470204565) (lf 16577790056) (lf 134704470204565) (lf 134704470204565)) (node (lf 1728691) (lf 120956211920916) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326807) (lf 126456924258348) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860085) (lf 9298167915131978907694) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 7231862344203410636812) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658288700) (lf 8117414157129253093408) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1368199) (lf 3547567) (lf 8560181059691454447664) (lf 1368199)) (node (lf 15503581351) (lf 9371657643955939688476) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 1112492471449255948) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274597) (lf 7231844330904412749838) (lf 7047274597) (lf 7047274597))) (node (node (lf 83418980840616371656237060) (lf 3539285) (lf 1153030364848586822) (lf 83418980840616371656237060)) (node (lf 26941189365801) (lf 9372062967922403770396) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738501) (lf 135800692539428) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 8707908115977032499214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129237069837) (lf 878294296783290396) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564823) (lf 1026919677798285356) (lf 1564823) (lf 1564823)) (node (lf 1108007568553853078) (lf 5460875833932270125068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 8781370839695903424538) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214846493) (lf 1008913530995081268) (lf 2214846493) (lf 2214846493)) (node (lf 106115557187765) (lf 9298023806540972556346) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 8781442889593360089100) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104127525053) (lf 990879885126402080) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 106507) (lf 3162395) (lf 8707908134668730171440) (lf 106507)) (node (lf 11879653541) (lf 954848888547016732) (lf 11879653541) (lf 11879653541)) (node (lf 954875284611965122) (lf 1112470481350590478) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8121032745) (lf 8560027918612425900046) (lf 8121032745) (lf 8121032745))) (node (node (lf 5838725143) (lf 3359079) (lf 999920069864292432) (lf 5838725143)) (node (lf 401449) (lf 9298194927933650157598) (lf 401449) (lf 401449)) (node (lf 6375989263) (lf 1112510066856788028) (lf 6375989263) (lf 6375989263)) (node (lf 8657952849) (lf 7305631310497920057364) (lf 8657952849) (lf 8657952849))) (node (node (lf 86322065875085) (lf 878297595452440606) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 1008916274136809516) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605853) (lf 5903624713299868942348) (lf 68725718605853) (lf 68725718605853)) (node (lf 2039929) (lf 10335420442) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954585) (lf 963877535526600768) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 9395896332) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 9445723845626832846880) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 113260302033030) (lf 3375413) (lf 8707854098070271393852) (lf 113260302033030)) (node (lf 33538393350181) (lf 7822257242551085383708) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 1044933529370951694) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020815994978472) (lf 8781496933888400261134) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1261038684137005076) (lf 3506553) (lf 127558247841886) (lf 1261038684137005076)) (node (lf 33538661720085) (lf 9297942731852075089960) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 108863664291910) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 8781442893991406600212) (lf 1007733) (lf 1007733))) (node (node (lf 6936696433977169445004) (lf 878307491728326696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819341499) (lf 1117015860944044076) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344076) (lf 8117261023746805940236) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 7231862355198526914592) (lf 8523833403) (lf 8523833403))) (node (node (lf 15235080355) (lf 1035944475614822484) (lf 15235080355) (lf 15235080355)) (node (lf 12819226783) (lf 9298185950421209350228) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 8707908114877520871436) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658083937) (lf 8707709969688055742500) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1597603) (lf 141304224555201) (lf 103365904662576) (lf 1597603)) (node (lf 125356406538405) (lf 1144040762276560998) (lf 125356406538405) (lf 125356406538405)) (node (lf 106115557171361) (lf 9372081023002843512934) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214755541699262988326) (lf 6051225688587089690638) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161207443) (lf 3195205) (lf 8707854102468317904964) (lf 14161207443)) (node (lf 105015240155279) (lf 9371909845535072895004) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053962173398220994) (lf 1112492472791433248) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110016824868412175078228012) (lf 120955809267726) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 981886983952629915) (lf 107212584615960) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516119) (lf 9150620980841263448104) (lf 516119) (lf 516119)) (node (lf 1098995421161226388) (lf 17181892736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131109) (lf 140747421515796) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421577519247) (lf 878300895061114926) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 7084387492795500675124) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 8560027917512914272268) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180253) (lf 882793493264105504) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355835527) (lf 3260685) (lf 1044931877553176624) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 7084306414808068325404) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 565315) (lf 135799081926668) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 8191075022739054264334) (lf 8121032807) (lf 8121032807))) (node (node (lf 99516339626131) (lf 3195229) (lf 130855172161606) (lf 99516339626131)) (node (lf 3288719401) (lf 9150341752166807830558) (lf 3288719401) (lf 3288719401)) (node (lf 14832738445) (lf 1062947929356861476) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983726) (lf 9445795893325266255886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521685) (lf 878304192388087836) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023575) (lf 900822184887795756) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 6936615359831718608908) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 6936768489915630878746) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830105) (lf 1135014320561684532) (lf 2214830105) (lf 2214830105)) (node (lf 139100906021045) (lf 8265096210403906191418) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450695200) (lf 8560136003903971360780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513899808129212) (lf 1071944679627030560) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 3020136461) (lf 3326235) (lf 8117450201319434911804) (lf 3020136461)) (node (lf 15637749925) (lf 1116978477548273692) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 1112479277443743758) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 7305703364793423233038) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429659287) (lf 3244397) (lf 1044957166320730192) (lf 14429659287)) (node (lf 11879694504) (lf 900812289283031080) (lf 11879694504) (lf 11879694504)) (node (lf 13893165199) (lf 1112497972765573188) (lf 13893165199) (lf 13893165199)) (node (lf 7315726417) (lf 8560009907512451268628) (lf 7315726417) (lf 7315726417))) (node (node (lf 121506572230797) (lf 954870333990141982) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526441) (lf 1135017065582231596) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 7231790286609372577804) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872496543863466164280) (lf 1071941381092147226) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123708011454621) (lf 1116999922857476160) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 9372081002112122585152) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 1062926485121794060) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106302) (lf 9445732852826087604256) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2214715405) (lf 3522869) (lf 8117459212916736180292) (lf 2214715405)) (node (lf 59927477755949) (lf 9150422815860589019164) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512069) (lf 1153019920428040206) (lf 13490512069) (lf 13490512069)) (node (lf 15906726115) (lf 8117450176030667472910) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805780629) (lf 3375485) (lf 8781650099156684619868) (lf 10805780629)) (node (lf 103916265447589) (lf 8486340035802906968104) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 2023504) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 882786896194338836) (lf 2056437) (lf 2056437))) (node (node (lf 8117414155484147122316) (lf 1035935127954047016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16845873339) (lf 1117018059967332396) (lf 16845873339) (lf 16845873339)) (node (lf 9298154428528259072156) (lf 6936696424625011425292) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 8117306070738196004896) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221944865) (lf 9372062998708729348180) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307766132901) (lf 9445795892225754628108) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590881) (lf 8707745998485074772004) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 4630618117) (lf 1157564759124213952) (lf 107763951239216) (lf 4630618117)) (node (lf 6912598055) (lf 1026904284635430936) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 1112470481216372748) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143526599) (lf 84671925010446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004497941) (lf 3342661) (lf 8781695121958818873412) (lf 29139004497941)) (node (lf 16040452263) (lf 9298167905236374257692) (lf 16040452263) (lf 16040452263)) (node (lf 7315529805) (lf 1112510064977739808) (lf 7315529805) (lf 7315529805)) (node (lf 130307833233612) (lf 130851414065166) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 18143888236565) (lf 878307490654584856) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564857) (lf 864786790262095916) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 1153042462899437660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 8781695095570539806740) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 1116999921649516590) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 8265006135112823734324) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 6936768482219049484300) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 8707745996286051516448) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13490135175) (lf 3227925) (lf 122057602613296) (lf 13490135175)) (node (lf 10920940896786848227364) (lf 8486258964412544385052) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1728707) (lf 1112511163147206668) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 9445453619753585475598) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136348821) (lf 3162463) (lf 8707908146763358076998) (lf 117110136348821)) (node (lf 35737416605737) (lf 1026907583170314270) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465223) (lf 12013928496) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 6936669407425293664276) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537050976269) (lf 963877533110681628) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825639465) (lf 1116994970222805036) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 78074720927756) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 8560081968405024210970) (lf 991351) (lf 991351))) (node (node (lf 4362346521) (lf 963877535123947578) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472861) (lf 9298167921729048674362) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212065) (lf 8707745985290935238668) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023726687) (lf 127554087092256) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1671309) (lf 3408169) (lf 12617121852) (lf 1671309)) (node (lf 15637881001) (lf 7822203199355556839452) (lf 15637881001) (lf 15637881001)) (node (lf 127007486189767) (lf 1112492471583473678) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 8560081961807954444302) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429708439) (lf 3457393) (lf 1071984262045827152) (lf 14429708439)) (node (lf 434227) (lf 1035920280117411880) (lf 434227) (lf 434227)) (node (lf 1071978770998018190) (lf 16577495108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315529777) (lf 738671708118220820) (lf 7315529777) (lf 7315529777))) (node (node (lf 121506840682645) (lf 1035935127282958366) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622825) (lf 1035944469373550636) (lf 16711622825) (lf 16711622825)) (node (lf 105181121517887267174711324) (lf 8559955859918876213260) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445854497302812360888) (lf 129752707727386) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1008911880453079196) (lf 1026930679290298440) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341855) (lf 8486529204579442917448) (lf 8523341855) (lf 8523341855)) (node (lf 59930430971973) (lf 122055186694156) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 7231916400593078714404) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5436088335) (lf 3359035) (lf 13153992772) (lf 5436088335)) (node (lf 59926403915789) (lf 7822320292945868685340) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 98416223453204) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 9445615749340171108366) (lf 16846282987) (lf 16846282987))) (node (node (lf 828750302635278484) (lf 3473789) (lf 9445777921807710224476) (lf 828750302635278484)) (node (lf 134702859460773) (lf 8412616109902717845544) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879364) (lf 129754385449040) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056439) (lf 108861583835156) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 107214463729708) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 1135043453861691436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 8117288045344570212364) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 7231916398394055458848) (lf 16846119099) (lf 16846119099))) (node (node (lf 88255274414894044227608610) (lf 1144031966183538774) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241712) (lf 9298185957018279116896) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134706081079493) (lf 6051198666989325418510) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889394241) (lf 999889283538616356) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p32737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35fc0968f2aa2db1d1c8b6527d85ca0dfa475c1e904d514b63a6852c91a723ac469527b83be07741ac842aa4f30d64022527784a603ec02252758d021aea939c00f042149c60918d6aa4df10ec23d9216a3df14148f78710a4db020c6ec526b9a7a020c718520381a6485241fc8e3107d213e42788f3112947be2208683092d46d625b805ea17b14ec90150a98056012233fc74d23dd19f633f867d0e213a0626090ad099a42a2260c4c3098242f2456d1b5115937166e280791d0149a62a38116a4cf07c413652658fa6166a931c7c90d75498639487b8a31712bc8c5525f88821c4292ec681092d496e0158070a4b30d6421452578b4a157292ac0fb0671494e07b8046a4a307a4107483b911220ea927c02b249b0a9403848b791ea22da925d15d0ab9492629d859aa48f14ec3e485bd0b3549163409194a48702443dd52418d0209b291fc02b00dd48f62a38114a47712dc0b152398e9a1d242cf5237890e120c91ac74d0e921652919c1ed04cd48c60b281e2a45f0a6c038485591b62152916c1e904d91e563ca87a10e2148ae018847708cd48a62f08ff2a44f07a410844258826109419c5225890a488e17482e70031488687385b11f79487e3e4881aa43b12e4031521b887a44a419c846708d20884269801909ea14aa90cc25f01f6012a90bc4af0a16113a8abc4b522ad4856024804706ba03fa909c18d03220ce2908c21d220d236646188d88b3b12cc03145998b3a12342cc520f891e12542cb520da18a3a6403d8ddea417036c29548798e920fb443c47d98e921f62904c7690e821f8c35687c0a40f0b8c05c835306114816191831f0355480e2df8574915722ac240520187ce10aa3b0c7470ec145d63a39174a3ab0d5c0224905a3aa24128a2c747228947fe1b0914486d70b84081836aa3fb0b841b551fb920e24128fccd35010a39628fbc74706be1d7a8fac5390306041244bc8f5112d47ce08291f1a25e20ca8bac66522e947be276852ca3db20ec444889e90e723ac4394ee981460bca43fc90710fd38067008ee900f6354a8f5c07b1f2d47a60978ec0a05f40dc817846f2045479e1138626a3cb3b346ab81211d81478e2f48710a3c3069c17951ad8e8e0d7c8d651b1a3620bca8efc7470cc21d7a8e2c73f068647128eec3f10d7122c639f87190a3e1d5c8ea88b090ef050c6b7482f905e21da179c2df05e5476e3a487710fa9476641680eaa3af0b8c1de834f0e6a0c228eac90711c9472e1a5873f2395474e8e4823c90c7238443151d1911e23a647588e8a39f1cc43da487b80d221ea416c82d11dd0c36171830ca39b1dc43d951cb847a1d5c8e4c86311c223b28e3c2e3069e0c228e2c75705e2069e43888e68347068c19781a6a38704ac6b14ebf9d7e04bc77951c18e6a1ed28dfc7350ee21ed2448c82f11213d8e7b18de902423f228dec5d10c0946ee04e80e8a3731d1c39591af06421d7a8dbc7470e5e0d543af51b1a36203a28dac8fb108d46ce8ce8844a36321c442351af8ba2189a438c8fb10e121e63be87d8906320c443c831a90c323ac43048cf920e233a424c84911d6223a8d6c7290ebd237e47088de9d7704ec75d51ab8e120ce28d4c7710e21469e39c830aa34b1d241f887d90fb61c248d1c295067146860718338909704bc0908ed4905b20b4425519f85ca1d243be8710860f0b8c183430b85c60c2a1b4c2e106d1467648388b0a3371dc43eb51998cf646528cbc15f03c546560f48266a32702a444d884191b621023ddc54102290c1617183048f6f1eec37b87b6a3231d3406b84ed0a55463e3a3872b22e146363a3918ca2d71ccc3dc460f8e8e45aa304c74b0456176431244338c121be4307442f88660c7c217518d86be1cb43b1518b82be142c2b85189812204520b1c16300b9461e40883e70fb146160ad805ca307108c2088338a30312e402f48d791ae22664718898a2ff0cb42154169896e05a402e476586b61d9243dc289063621ac475887a88cf10f4233517d8e8e45d28bdc4b300bd45d61af87648a3745d419787da8a27144c37d851aa2f31bdc3838510a2ef0ba406c9128a2eb1d2429587070fa945ce1138628a2e30d7c3b1516f817a145a8b6c3610ec945ae1b08762a2d308bc2e88624a2cf1cac3ae516580de01c4024804701be0fbc1ae9128a2c70a4435c5161869e10b28afc83722bb236c45d515b886e12942f28025089145663988710a2af19ec24b51558cea125a8a9c0f70181454601284370892080c8a7c89d10b7230c42d514d8a861c428a5c3710312044a8a4c3ef0671451e2a38496a28b1ca43b05143851e01c28a0c00f227f0974024513d86ba098289dc3590861228647988a0a273003c0245137863621bc4838878a26b093c024513384ae0122896c3f30ee244b241ec8f3107944c607a8338a25f23cc4274859906a238c42c48c5918e231228fc4eb0a3d16de2a981bd0b6d44b63a4858d10161f62058c0b1003144ae26c86bca2531d2c1138338a24f0fb43be837ea24b1c8c3489110a247137403a51218412006288fc4b308a1447606b852d221a134c018804308cd446e1ac81d301fd44663a486b3222f08bc31551158c5e191458b5113844e1892888c62f0b9e179a887c33d05be07f41cb82f0a21b035c295510b84b6092419c5109867a0e0c1ff51078b9e18523a8c73f0ea1) (ReplayFast.packedGroup 6 0x1ea43cb928d20b61c4298dc67b26354d162519344a6a3135c038534f84ba0b5a926c4dd24994d3601581c7032206349a5d10900894d2625a93478f461a6a90dc5e3089123ce26a8675006212c423b9317089e012423280fd01ea464490d87d305321aea2fac031087a12c423b931708a2113c02485ef0bea091c31288f2a68b13f4223534386a20c2299bd3370d354d063018454a67f0fb43be87dca3c717cc8f1533d8ba2189299dc483091e1a7a99cc06f00660ce299bc7830abd215642a8480a66b19d434f5333851e4662084c5370211484612782d7254e0b7414a913124214cc629a855aa26303f4898532f8a4e038a996c5e308e24cb2995d32b08914cb6224861326572254450845ca65317dc34f48f391e611a2993c4b10c064c9623b8450a6470fa493e5321896217fc351873308a94c7e21385c105b20b74146910901ea063c978531d8a76134c8ab531b896217d434f5309a6124c4a98cc25700894c5e23b8031008d4c563e48594a49f13749275313811a04ac08253118efe0dfa987c339261b036406e8018a61712dc030468d8d1a157a984c84f25b54c1e0068046a60b225429b8826a28f13648a353038e6e181a980c03100314bfe8c88464a5fb07941b2826a9053099c13481e506ca20a44298108a5f7039405452f9a54a01120fac0ad03ea20aa97bc4950d694bd614882daa5e7109c0ed52f1884e0782977c14723114bb61468338a5d711b402452e984ba0b6a973c1e700314b9614892e28a0f141c38852e3884e0b6a970c88312214b7e0a0801b00b14b760a3916ea5b713f422552d98f92207a96bc0f522114b56018847700910026897853700120412969c24f060d00260048826a5a314dc0468108a59f184c22e52cd80624b22965c24f05b94b261278044a553103c95452c781ee011295dc4af0a161152905d1092415499629c88e2a48f0a2c19c5211a552011207cc0f101f20ce2905c339052a0b6a8fac4d508c947ce14d84dd00e547be2478266a38b135c01b8074a2df024406151658c3608ca88ec68104d1186630c8466a213091c12c8338a20f135c01b806e9d03094416e4907895e114247dc031087a4aea47cc2e523dd23d6015916491e713b488e48e3803647ca470c71b2389233626c92649197014c8fa48c78e864842425c1271095230e39d916e8a371d2428d47c38e86441a30bc7430c2d18563a18614888f10dc223444b886e112a224c43708910db6170836c8a3f1d1428f47558e7e1d523acc73f0eb11d4e39f87528eaf1cfc3ab45218e8a14823a0c7410f851f163a087c48f831d043e0410980a60422083c053020d117621c845c820b014c08242f185be0bc217ac2df05e901ae028806a88b710e422d489387a2442202cc04f00b1130674084bf0981222626c92469107224c441486d912621b2432c89310c92136449884c9057222441548879112221a42bc88910ad002e47a800a9167231c45948bf91c22332454c8fb11f1229e47d88ca910323ec4404867920e219a442c8c3110920a64718828904f23cc413482591e62092452c8f3117d1206453848090fb22a42404827914a120218dc87d0635002e413800a905720ac00548299052002a412c825001547fe3a391fea4130f7490451e78e96479a8efc4f52415466e3a4919aa3730d7c8ef46538ca646e28d7c74b235d461e3a49186a2cf1d1c8b347658e8e1d928b8c74722e145a63a59168a2e71d2c8b9446b887a11aa3eac7490fa91f763a487dc8faf1d243eb44f9887e13e23b1c7470ec51d7e3a3875e8ebb1d1c3ae444f8876113a3edc7490fb5026e174809a86130b8c18446278e96189a88bc74b222d18ae3a5862a8c471d2c311510f8e4a443a889c74b222518963a586248c531d2c3144469887a11a2232c43d08c9176e22085da88ab10ec22a44538876114a228c43b08a144363a6910c8a531d3429445318e9a14c2295c74d0a5514be3a6852ea52b137494a52178876485a8c7c661231d447e21d911ea58b00dc26b9142a3e7013c093808d23e60162961c62104654b0617d80c0a57f083c39c91c6a57b135424b528d8a7e4a3295dc1e900314ae612c82470312061419c52b786fa1c4295ac0fd04b20112956c0f724fe09641239213255a076a959c483091a15c2958c29306714abe2f585f90e2148be26e922ea55b484c20782d3067200cc03652ab884e097423d82db009a012407e828d25494a8e07b92a2a5531084952c02d25494a9e207829905b54a960178338a547030c006804482c712bc0b152a180f6417a94fc25d00994a7639887b2a5371a0494cc29104cd4a5e3c5855c84ab095419c5295806a0a9c03852938caa1ad2948c34f06b20302947c19706714a3629e87109d033a0426384c921b14a2e12f8338a4e34a2c09c9270a51735ec0968f26a4c3207c930882090a323d44285289a51204c409e8f26a5133ebc0918f50a4cf1a0c93352878cde19b42e8862a9e4b3c946bb8d67024a36d2792cf25024204ec7a24f259f1e04bc792505b887e125a82bd0570f0a416a942d2850262050c6fd52859c1604a4710512785ca449a46dc9d113b61fac4eb48bb9176236c44d52838ef61f62150c2a106714a060628176a4ff00ac02251ef8aea15c43bb873323dd0dfe17283eb06fd358e6b18139024604f46b74d63a4fe05140988d62a4ff)) (q (ReplayFast.packedGroup 6 0x525e0f482148a0313ac280549587ce5242a49c85f05e94af621e92bca9230d64216548f81ae14b2a46c1a705e94f2e9e58044a91712bc22a445b8996116a068c0d1013552260b580c8a90f1c643aa54858aca1ccc3d854838b1a516e1f987da9cfb39f47228e4f0bbe394273ece7d0bc617947574e7d9cfa178473d416d896e05b29eec52d27ba14aa05ac0b500312c0e0f38491005e0062580d45b160618dc5804b3596a219045aa4b339fce36b2595c16507912ca65948b4916660e0c5a04b2996522cd41c78b2a96530e241cd8b28a903033c4584fef817a3fbaa3fc41f1045035606a80d1003151f69528018a8f751ec60e8081186d51ee03c808718cd51e60af850b018d51de14f82a3067151d60b287a70ae532eea3a8cbb18b201ec6155475a8ea01e40438c64a8eb30d40408c1aa8e736e40408d38a8e317a4946546f81b6006280cc74b0e921afa7f7c73b061539867308dad1a8e02046eb4e619fde40e403d8e609fdf021c03c8e909fbb0a0413f8fdc9fcf3fbc80c827b1fcd3fbe13a82711fdd09be1378d98a8db036400c4d979b2e17946f7546b810e397aa34c3ef07d64902a33c029099601aaa2ac0791ce550be011942e95ff515457f54658d1e2962a31c27904e609dc6c65461892a121c34d53b98e364ee2a2fc8e911b9517643f88f6a8b7193c31d8be48ca318e43268651162d51663a587490d69515e2438062a7ab032406182e327a941d623a847320e9515632686510c862c4257fcaff0c8a193c5f04aff9606190457f44c38ce6130c41354538bba114aa28c17b0b2d513e135826707d20a7c19c4579805211722b9c573090e15e206ec0dd01a6011aa26c0470092088c89e544ba2ba15820b6c16d00c1512620d82d8a88f06540c79108a88b05343dd445b8052116a47ac47711e9510e96880ad071e157aa20c78b0abd4c4e29b9312a87f19ec135543d9176157a45ec857117950ee4198058a873111c45d855aa86f06149a55435830a50b4952934aa86703dc207841b08424db4952808f269550c60c3923ea85f126c223542d81f60be4060542b8912121ca14c37502321a36009826a88971a342255427808e01240699108a84b0244a11c37502315086015922ea83f1bdc3b046a58e2e1d4234ec69d09121a92464c22f0c4921363b88587230d03b607685b9109a2322a0ec019244608a419c51498e121bfc11791488eeb1dcc3ba8496a8370f743e054198c621f0a30cc479006218628b8c43b095e125a40fc821103e1ca48b854178ee2202c3d854158e361d5aa09c76f23f949f61f0927ca823075c1dd842ca6a300dc9a8540f8ed21f02a06c71901d220b43aa540b8e6a1ddc93e831f07d2466418354098dea1c0c28b54078782481aa02c0a301d1500e33a86a0a8031dc43ec52578a6a495a9ffc53b09b2125a895c7c922554ff63bb826aa7f70fcc3ee53f989f219e2907c48f241e16541f987d690bf218c43a45e7846e217c2f353f7892a1a7a453c14d0a8215c242fc8a710bd4fd624a8570a7e716f498a45078a1e141a9f8c51d262b136498a53ef828e062c8c453ed8e8e19a29b8c6a50d3e1dcc9b853eb89b6064c03753e98f46170c2ba93e7892a1a6a9f2c42705b94f8e042905ea7c310f42ea85d1003211a423384d323bd4f7e30e8338a7bb134c23353db8a8e06a28a3c681228d4f6633a86baa7af13ec22353d5811e0ce29e9c77724f9453e8a78200a7a3006405b8214a79f4ac49e6c19f00dd4f2e00680c4a7930a3c02f80710912003c13353c78a8a1a1424b487d91b221f29e2c0250bca112a9e1c14f00b94f0691f83ef24b54eee25193bb088d23d626b803111e94efe25b815782ae01729dec4a309fa4d149ddc8bb26614ee61a18752a76f02349c953b58efa0fb43eb534580464d129d9c54b0a924ec62f785ff0e2112068ae8480a407480c02353af8bfa084a9d6c0fb01854e9601592b122124e929d5c50b2576030c063873901f60c1a9d4c83b00b14e9e03681970336442419c93a581f649fa9d1c0df0a5d4e860159142a517092c945539f851e4d3a47ac46511ea119a958c06f256201c29b9c35306110a9e9b9805885430a9c1548338853b0a7415052b187de4ac29cec02b22694e6e27a852ca663169c998539982a6024408c53978a4613e29cac20b00314e4e0bf853902094e062589380a59f1324967528f83364a3a9c8c0fb25494e3e0f68338a71b003c109538b9062217411e53898a4a13e29bec43d26f945be0a9916ea70f03cc19c538580760ce29c1c08d0151143625a87a90a1a15da9add35b0e214e063019334a6ff0fa4155461989aa18629bec6752579214e41f8852a6bb1cbc9ae48e38306238a9bdc28b04cd4de6060873b018523ce3bb837e8beb23cc2fa53778326136c91f529589ba4a54909923ea6eb170c2ba5373a3da112233cc67926e319dc388536f896a1a7a9b6c0c101861cec183536b8e720c32465c08d024e232a9b4c1f10c154d9e10782110c020c229b2c7a30d4102ae009808b041e0bac05553638962180c1278455042e084439d800f008a03dc07e8308a6c34a343888679092d4cb6264932ca6bf152c1be8118a6bb0d543b0535b812613e29acc01304214d5e33d8266a6ab152438851f3a3e60a6c94a8191031a484c885842105b54d4e152919891a3234445385e6a0b7) (ReplayFast.packedGroup 6 0x10f4015959524fe488c07d93a52b4a57463a5846aa8db096412e9351052e0a4c88384d7087a508401592232b4a11ac3a5860928d9573e01595cd88fa01229b0c4b526c1562e241958aab9714e441353cf89b600ac9e755c98a7205fc08355c78cf60a3c134513f805644faae2c67b051e52e2ae1c2e305ca0f2aae0c2e905ca0462adfc0d901a60302791cf77025e3c8a87cc5ab0b6a43e2adec85d10ce0a22addc25300894d562a59354ab7300ac929532384d64c8c13355b7842a502c351557b8cf655eaadac2fd292d064e26d819300e556ce00b820eab6317140ef407589b601d2ad7c2f7042d56b6048811aab57120c24786a2ab531ce418355a78dee1c143055339a4264ce2ad2c74d01be0ce2ad1c3c502160f32ad0c7a528014fb63a593eca6d319ec135959326d1567e1d9826aab3b12d43d781652179566e8988044ab33524416e546d805651b488455978e62182aacac0f324fd553606992b0aa8b034c07f553585fa085aa6dc0db29b5453e012914e8f77051c3dd53e18e024f82984c023261100260298008a9e7476caa248e38a72238a261c49f09854fa625a93e8a81b0d34a06532d804a4cb20d3c343034d50462e094f29fbb1fd4a9a4b0184f23f72328c65116014cbe1a79410807300e499752db80464b6a470c2df11c154be1f2954c8f8718bc3e14579868654ba265c4cb0af1543e1ed950ea9771c6ca5d54758b8651d29e2c4a52789502e1db940aa82b0d0ca0a541387b6504a96fc4ab25bd4b4609592d0918f18d446355038776540aa96c3bd2a59564e33d88eaab23204c8ff558f896611527f7c3531fdd501e39a9406ab1b035c33f51df8e9a477a8dcc72b2371562e24786a0a9ff12d4a7f558988360b72ac1c4b504ba17dc10b93350422079c0f5869d0f46561c0079582ab0f11e4315935d0cd1560eac1804aa63b10f498e55858a8205342ba5583a3fe19baac0c3e305554ef63d793bcaaff19ec350557d84ae0132abdc3750d1a044aabcc0912296106c0a3942506ea1254aa5826b078609a40c2800f05f25072a6dc0d70a4a536aabbc7390c0955d614882d8a99f494c07b81471a0e4aa4a675573852252e2ab8c0f725b947768ee86b4aadf174432b9112aadb16fc2b8556b812204648c483eb01ee53349a5524382a6490aab3c53f27614ef62a081590aed4b5e09b93bca297052c8a54d079a0e011c96b80489a0f00bc01691312212013263cc18b2acd31de6848c4b989601ec63c4c499a0e31dc03d8c48aad30dbc1468264aacf151c0a58114aacb19ec1b78268aac705ec141806aaac303dc964555f84ae07a42fb8210aabb0d843b0555b83224a2aaacc47b227d555e11a820081bb037491f555588de456aaa9c0b30031158e2b18496aaa3036c235536f8cf64dba92fc43f24bd4ede08f93b6a707047c9c1554f8e5a1d728b1c68122c5131e21c8535098e209a9f7c54727dd4d062589340a62311dc227411182224c428a7d14f089155360e694908d7b0f6c3b7836925c21f0235bc6bd091e1ada0d3d52f034e4ee2aa5c09102254b9e21e803b25cd552630584b10c0d551e06b80feaa8b1f6c43c83e7079149161489244aa871dac3c755398e3a1dac347878c9e4b1c74a9c4d639ac63c92aa0c57f01dd54fe39d80bd26e51f0e10f86ab0f8554f638b86492a770d2c3a955398d2a1dac1c9878caa6f1a9c3e055358e2a193c3a95533843608daa98c72105e554be38d82f0aa5b0d3ca95c735060d54a640a835b2289549e05c80feaa4b02e40b754a38e36528aa91c24f042154868fd940eaa3f1ab43f8876f283554761f887daaa371da43a0551987d21aeaa8bd35d22fa084aa8ac88b109347ec3e040e79092039aa89c8a911cd511ea2380448407216410155118f4e15d2a87c76f0e8154361a88739041a0c2aa83c72f2a0d542e1f2842caa130d54184550786aa1d8aa82c3550e5e0c1aa81c73b017e471a7adcf5b1e5204bc7dd4f5b824204ec7ad55018f4a1a82a7fc7af0d4153f62568058a9f73a2403c9030a9f304ac6b65203887a10fca47520186b6203c90040dd87de011c02480dd240603ec1118338a9ef012406e928aa9eb1cb430754f38f9a06542cd54f1a2ea45b402254ef88fa011aa76c2f704a6083a82cd05904ea36faa75c7ad0e2153a62a18594a84b0544a12542b8c1e078a030c1552856018247cc8f90231539e1a98304a9cb00c402454e386f60992a70c029259d537e244826aa9bb124c00c52ef84f601623ddc09125de15243dd94dba6f2144406154d9801e182423354d78062119aa6ac5d10c45534e07285a103c153460158259048e484c0365231883648c2a67c18903b5533604a81850229532e1a88304a993058402d54c785fa083aa62c15d083e0f32a61c24303ce083aa60c08f01e60312a5fc67b295d52f630085f10e214fde24393f6a9770d0c17a46178b9e185aa5cc37504d152de2fb84b926694f2602f8483279152d6108821703d60bfc38854b3827a169c29a84a9252d52c623d8450a8a31474a2854af83d20dd413554ad83d20992a55c44711761562a54c5f70d39529e2a38523013213e2a52c7330a2950163d2869c9db7021476d431386825012077c0cf0a3d039e077831301cd528e1a18754a70b00e49c254a18966113aa4fc0d30b2d527600980c4a93708dca4cd1c90ead))) (q (q (ReplayFast.packedGroup 6 0x562485a844b248a59ac03d81e9041e548c12d92cb05c61ce4184840f01ee1b0c68292f8acdf057c951566b80f64332b1cc41b2ae91ac607b929e8b1703dc12e8045001a56240af825b26d913be12e80f7008a00bc008800d253e030c06093790a220b8c9ae87030e1613bca19860d05b6078c0ed86692b0e17142c586b1092d42d62258ea10db63a22727ce4f1c0657647354e4f827e051470544cfac723ffa225d66d1c9e112c13f84cf08ea11b4b3a8ffd0a5700c489a44cf88da153c01891352011112e727966d2cde452c23a85df084e11b4b3b96751ffa33d467b803124a6112c29580f527ca207c88487cb2169112e780801f094e10dc2e085c3218a430cb3584cf25be050427e844a8a57013412c82470062109c978881f0a5642d636090ca8a9f59d423790b48897112c2a7452b87e613543e4846501be14ac38795a4acef11b41278049006201ecb3ad0c708e2429ab37d66d1c9e3a6c23a8e88aaf311b412780490062598aa7ac7470e922082a1ad2232261452e03d90c6a0034a94a0e4e4facda109cb3a8e4f229609fc16c807b20020a443609004a2971a1c2218433003e129c03d963d0892227c41d8059218e452c2e190c32bb20514097905f1e02109c4c682d90d820a4468295791ead452e00f84a72c7a112444f883b00b20474213966f03c6077c07b914b21865764780514b803e129cb1e8449113e20ec02c811d29ea1e0c3d3879f110e417c3078673027e208463f8c811e160fcc73ed10925e9393eb3a966d084e39f413f82d91c92393c14886cb1ca539f600f84a70d0e59d4221966d1cfa112444f883b084e016408e967718ca319cb3c85c31d1657640a2812f1c0e417c70e80f70122452ca1a92f2acf304740f180f71c0e576409f8e8b20be1e9ca7a5677acda1b1436b84272aea3ac2b3ac427259559ce018847cace3062c0a5837524d159beb3781e2a9eb53d42b951a3a54e468ab37c0d303bd53d6a7a8822acdb109c12e82dcacd74f14b34d0c309fa3c02413c42704ba4bd22a7c04f113a225444f88d9104e20ec34b854f00b1599e1729240accb4d5408d56639d1259862378e82acbf120c2cb54e588f253928cbc0f7232d597689892f8acb70a643e586b6a7ab19bc33685d10c1903e607c93d4acb3179434b5657884e3a02b2ac61122c5594e116941c889711fc41b915d106a2264252844aaca315040ac8574ab970bf4ae5564f810a3e0ab26c4792427097c125921300da0a74b25c10f0a521bec276928f298205741835399824e4e64a1d564983ce0842b23cf071ea6499486b52958906123426d92b32c8e15da33ec49509f219f2879c02b2c3a4a52805d0f30bc6402ab23c7a70b95510627e8535288159160af8572ac734014b1c8f34ac871b1c36c90deac8311040f58018ac7f0b8c062563d8bca177c800563b8e621832456c68504cd140607488ad0a01583e1a78338a29f178c8a750f5a1ea40c487a960f21914c2629b930890a7214c05642f985f20322b1cc673273313349cc563781261442b1ac5bf0a762332b19c02b00d958c6a5783750296125408b46b38d6619a245ed62b117a4c4ab17c15b00b558b69a288bb2c5714dc27e812b0ab543d692790f50dbe1b1482250f5a49e410c36990f4a1d348ec8745629a26241369458044a093412481686132099589e3a687490b31064626b8467220e18740c8818d2c4b4a2c898804ca33720348cd56238aca0f32b10d53f06121cd42b9561fa3be11aab0ec0fd2b75235e1f1842a910f129422488d70d2d0eb61d68887113d586e00980c0899319cc2648826ac330f9c3ed53f1829e016a299c53327e1512e9a284fd026e512c44d56178c4211aab0ac4fd1f75130e02984c287570d941d556138f9e1e02468c5cf11a21852b08c4dd0e921d2c15286810d7d583e927960d8d8e432ab05c43d08f94b0607d92c0898714dc26156098bca453a7bcc5e50bbe3de2b03c7c90b7a208204ac095003147268e48752ac0b0b8c1738212a437009490d560382ce016a947c0f3011e030a93bc25304860ce215fc1510231067e0cf9277251d0ac615f82b115d158060698338abff07a4a63410f81e6023c07140d980e2122c24784db003209b403680d9021d57ee36b9040ab2b1b5c3629050a7bf1b4c3729102a51f56540d252218b56488290cc47924324f7c233419f8056067cafd5277805649dc94755f584a657d2afec013041d57ee93b8338a38b0aa48e24f8f89ae3e3aafcc02b087a488a12ac007015909161228254abef025408d55f585f6083aaf9c8d90d2d4cc609b9330ab9702440a880c0a66313f4998539980a6572a087c3eb021e0692795c54127313aee09c813f1da1212e4258ebb026605047954ebb90963aec76355f1842e475c16e55ef85c60b9c10a55ed849a0bec10b55eb827205147d755ad82f256b40ba55e9894e007c09795e9279b457c02c403380664f32af4c537025e1572af3c41b0799579624384950d41578e01a92b0806f00dc883818d25613e3e3a5874d006e11aa765cf8f028a05047654f8f9f1e04fc76a55e189da144214bc297032201b2aefd46d0099342e9a2884f2625096e210825b05b9320e68584fd1905577607b927eabb71ebc34e55d9a68a47b496f55d78cf61a7a7ebc5a30b5e3f5aaeacfc902823b5aae9d46d26a20a5c149910709ae) (ReplayFast.packedGroup 6 0x1bf43b04abf8e961d1c33643ad899e129c00f9667075a2afcb3e8077164b02149d48448957f0eb4b3384cf006e129c00f8f790892227c41d8059157e3ecc76886c1024e3edcb3c8f26957f00dc03d96111bfa1a0409395731c290eb6b3384cf094e007c1d6967d00ee02142248e8f113e1b0441d8e9300b21a0409095731c390eb634384432cce10cc2678037094e007c7bc8449113e20ec02c811d2cd638c47b98fb30d823edc1d68291196a2c940348abeacd7133c01b84a700f658447148c5318a20eb4340929b0522102420a801303da09a419c83af01e603029d4ce07113e04cc9d4566784ba599c03b808526e63a4c36196291d29599e12e803726e658447db86c31f7258a620e82dcac2301ecb07c6c51c79133ea349579099d573eae995ceac130b8c173820eabbf10747405579849e42ca267d4690056508413f8037094e007c21b93a1051e123c26d806d297209a41b781a501a6011412e90090bbe112444a9579010a133aabcc6c11ef9034612795ff01a15536146840905a903461278e7d03d255a4a76820f05c60bfc30287010e1611042e992f9254a0064a5780d0a8d35534a34556b810a3a3aaa6c077293702147445469806e38cc03d8faca84b0a6419c537385220b5a982c077010a392297ad54d00dd49d6544868f1505496e8a287610e5a15da919c2e32c1d47ce14892409a1b0a4493a4cb5881232d4340929b034209a400980d3075e0ec40604cb5a84a1254a5c43ab90264d7214dc41d05b100de1d58cb51a1a4d4414d80372ce932d61d5844300560a6c6869351196a32e612795cc996b32e41d5802b1a1a01b40c6925b091e0a6c14b9421094e110c8d191ed046a32d413381e52c1147b601593512b9932e61d5802b1a1a01b40c6925b091e0a6c14b942104fe468c8598cb5a21232e43608cb48537343414d8d2d884e4ba214dc29b075650846868d2d005601b40c6925b091e0a5c91991ec9a5b34243628d2ca3db58a48d1c2e505ce09b2686c28f07550a6e36d829b07565084b40403788da11d42a78d0f1a1a135caef80fd006d44161a5949aa1670a3c16b48878bca221a658c46f216d2926862846f216514ae20d82d485370eac295922f001e0a6cb08966723e514ae36186db2195112e25392df23da4b6a1d5ccb108960eac86686d5218d0eae658852b075611b494f914101ea03f412e92a719ee33d419c92a523464592295d10514920eac97a846d0a5659d297ac3ab1492441497a85fb04a211b40f4929f0d62083c17193732ad255aa97ace7d149144169828a489fdb226c42080ae99630eac97a8cb094930eac2258a492d0a11d436d86c5220932c623a807b1d3529267f692f5219632c41d5846d08962922335c60d0cd52926361825b04ba4a7c358958905ba03d4786905f060a446c09f82ef14914bd61d5807b2cc641c612e94e49fdb4bd47254cb185020eac658847520be106c13f92cb1ff932c61408cb11fda417a82ec73926e53fb61408cb1075611bc832828104fe3fb4838905c9963106c13f8cb125964022658ccb103d255a412883ab08da51a410782e32ad733dc683546999624c161d5807b2af141c612894e4a00f00c42344cb1875609fc236841b196232cc12e804d22820b5407a80fd2ad2491a79ad30526893c7e20d92ca8d2f0a2c16a43ab8d2e0eac225966b00f63c7c92296829e3f1b54922807b2d02438273ec1e92a45312695492c891b3093c0f495f5051a4be234bc3ab0896007c253966b00f63124b3d967d0892227c41d80590d2e236420d8e7c91b31a5c00f84a72cf601ecb3e8449113e20ec02c88d91cfb417c09f86d51e19236603d967b2cfa1a5c46c801f094e112444f883b00b20eb473e48d98d821b548724697803e129cb3d807b2cfa112444f883b00b21a5c20d88d88d2f59ec03d967d2012129c1d6869691b3417c09f8f068d2f007c2538449113e20ec02c869711b21b0c835813f1e41236678f813f20e11a5e00f84a70892227c41d8059023a227446c90df0ce61b0c34b8f210f06049c1e483751ecd39f676f8681024e55cc79a4c4988960eacb35807b003e129c02a84432cf6401cb3e8449113e20ec02c811d1cfa41ac0968145189231dc7ac90d50a82533cb39956a9cfb112c1d5966b003e129cb3d807b2cfa112444f883b00b239f436a811d19fa33eca194e7d8daa112c1d5966b2d0e007c253967b00f6401cb3e8449113e20ec02c811d20be33f467d812d01ee59dc7a981db28d2061473e5007acf601ec20d96872d12129c1d69006ad135a1cb3d86d5094e106c80483ad85224a6c16a81e507595a1e03d9685ad025a0e87086c121c95a0636186d521bd59fe29a8558acfb17942ef9008acf709fc03d90090daa401ab35d66b0756112c74a86d51d1d59e63409572acd7112c1d5966aacef003c00980f7008a09649b6566b8dae42d636d8eb289df0bf4b3c43ab875642d4277827f25eb01ec7fe44ef87560a0485a82512b124a821d5c3ab216a112cb3543ab875642d403d84ee910b0974ac444ef8d86432a1d6c2352c110eae253801f216a01ecb3b844b0d0e0154221825d075a03dc2c584bb008a13bc007811d02ba016497a905f10720fd43c38291110a0eac92043ad84ba01ec1d6963920bd0eb603d878725ea0fd47fe8f0122b604fc17783acacf3586ca63567784a2)) (q (ReplayFast.packedGroup 6 0x3b7a626cc55020a31346278f791c2a313c6fd8e8118b93856b1e95d9010a38d26fdcc4f04ba0b7420e9373293638c471f86cf1c79313e253801f110a38246fd889f1076393c7408c4e9bf74d1474b4c4d98aa0414253801f2b064dbc2ee8449113e20ec9c78c4d1ef238b402c8c5d9cd209ec7144c4d820a31549c7801f094e4dbc2ee8449113e20ec2f985e92b0631346278059023a04fc0938c5d18be386c9468fa2989f39a413d8e4a989b17cc2f484a7003e31346278e151c064a3402c811d025a37ec7d1d4cd269e0a2c146825b06713de670380851bf93a0612885f72be252a2716c133027e38b270ac4b5271e380c13d8dff0bee575a637c07b00ee3ed225ec3750235041608284bd229512fe03d84be91b34ff499144bf80ee3eca25ecc55020a2364253801f097a12fc2ee85f30892227c41d805900f601dc7d6825d023a110c95185110e061c3cb4144bf897e314e03d80771f5912fe12e93ed2bae097424480f7008a003c13582e52d0512f612e810518aa2364253801f00aa12fc2ee85e90be6112444a889f107a228441d805900f601dc08e94e5271e417c25e8c9b1f463264938845b251a3cac28e9015088d12f6ac1825d01ee59bc0228505001a004401380c126da0b8c192842126c24ba40ed84bd2ac5143639487b4897f4dbc62a4447896a14342bb879726b5041646c8c55097e041475184a7003e3a3c0428e3918a639b40a28059106a226422484470bba13ec07b95711c46385412c824f18e231bc9fb869d26761e0ca9595e9298216bc2d191091d6650447554e1598e231bcb3d4c5398aa041446c84bf18e231bc22180f702ba106cb39929503b6093c16c83ef2212023c947818f26f214442e2870b0c165012082cc5511b212fc7478e1518a639b46388c6f094e007c22180f702be31240ed9673232e05ec12782590b7e4db4755808b0122388c096853900b247c40824e15a71e3152629c0851c7112fe25f8e89010a38ca2c5d28f018e0ba419c44bf8b16129c00f8885097e1774224889f10763a5c734814500b112fe442858b094e007c74b8e69028a01644198835114222649eb84be8b1709749c784a7003e162c9b785dd0bd217cc224889f1076016408e8f79010a55a47408c5318a204b42828e150e2202449af4f79a75238c2740c11d096a0214ab48c5318a204b49468e150aee3cac921916f0f460facacc458bab06162a25fc25d27da03dca7292a3279601142678e891d06057401392a9097e117474086111ef14f8e29d815f2ad94f3602c883511324f8c2245305894e007c95bc145279a495a94ac15d0836078a92bc78924ad46360bf8e1ca02b141495b4d01892a15da62acd0118a9312607b8c4928653406068807b219131560688e9c91b3463480a824f2c123154680807b00ee33f47d9919901ee23628c6d015049e582462a8d0118e246640f4828b051a57d419c80f311b1405662a918d04f6402262acd01231a557c12e827b18aa01dc13d901500f63dca80ac25d01ee096c16e804500f6103c6568caf2549315662a8c572d0638a69828e289a03463413d838101a2110c680929520293a463c485609a03340403b80d1010a3a42680c25d01a25a1c03d8fb519fe3404b41568784ba38ec6398c752d055a16a2c95deacef051c06053e38bba575a950c5430b3d46369f1807727c659dc95080d1088601ec86e8cfb19fa3ecc0ae80f70836076c0f19673271e0b64146829122124a3c0c7918d22f217143ee87a5103959ce07b804d2ce60112b3cc28d2ac959de950825d00f6562464c8c9b269e59dc16e556b81e64be29f1d6792ad64f8c12e808518ce319416e967705ad59e674d825d2cf238b462f8c5d2d0703dcb3dc04525520b72b3cc25d2b120b7416b8c5318a259de2048415248f4be40799246acd74fdc2a491e2accf103c16e563f8f5e12d435154698e0614429c7c67b29fd4a5612796091cfa07a410795f50e72181438084410e0a174c991826701220a34a3e40d1a8d2034401b84a7003e58fc9c794212cce417c94a813900b220d444c84490bbe431ab33c0850dae51a401b8fbea71f58fca3480d1094e007c9c7966720be04e402c8835113211242ef80771d1d599e042938fac7e51a40688037094e007c22180552cce417c7d98c991936177c224889f1076016408e8ebb24e257ac04892431e560fac9c78259221203cc127936ca71f326c64c9391271e11f29c8c049272201329c7c43d0062011400c80f301f64e3ab33d469006e01ec36b8e38ac7f034413f828120be021406880371eda07a4ab4802b051e0362727ce4f00b151a69cf9468ac7b381caec8e8aaad30214ab45611a6ba1d843958212ac1f0a3416b55df8672287c16d957387ce1aeaab4c07b1c59509601b8faca75304e482f4ebb9d76417a7bcd5050cd1287e14a9424899f0ba4b1f43ad80f638ca068c3ad2af203421d6c01f094e00dc26780d1075a3de49d4963d0892227c41d8059036e58f4343844308662d4450f804321654ea6a1092959f661b047db4f79810a0eb40689421006e1b1436b8fd8964b05ac94a43ad84ba42cc068cb25075a1a1c22180d0964b3de403b8f79075a093c26784a7003e39f4aff85dd16493de61d68037248a577c7bc807b1f6e1b0c7dc4f79ac1e38c2793c02f04ba2afc94d956905ba4a1c952841d196b) (q (ReplayFast.packedGroup 6 0x508476d90a91fa93b6e0429421215243620cbc0032842065c76d8f0a832f00ac5929559000650847ad8fb71fb2065c13d828f1f260a6c3708fda832f50840018f5b1f6e1284001942100560a3c036817b24ca065c7974f5b810a2db6a1090ca964b50840028003164a4f246e04b25a84200140018457210e02147d0939f1ef1000e001802b24462a6e24593a0852f10ec9114003a792000a0cdc49f093a425a001c19b0066000cae98dc7033600cc00195d31f4a0a5a26dc12d22dd0a5e0cd80330006574c85340338066574c01582972bba4ab48848259269a592a001c19b0066000c6ef819b0066000c7de8085033600cc8628003a29e000c26d86cb1b9d136e01595591bc100ce26d8033279e0c7c9d240039f1a453c01595590336000c7df86cb1f59000e2bd802b051e01b4aac942101b2182400993a11f8a184c00185c7010a430c7ad935b0b4e2a6c14d8174800700acaac94210a9a485c592846d27560474042905f000620cc7fe827b22de12b45b6516f803a4bba001c0031e9d3f1604290c6964b142c5924f8da29e00ac21d819b01220064015828f03da4e9a001d12f1142000c9c94f7980560a3ca6895cc8337066c9cf828f180653448f64c0391ea10ec015829728420a3c03694d1031a061c022913103da0064119809b0e16188a0cdd3c918064e7c0cd8dce9807300c9028ffd1807300c7bc828f26a23e927bcd2c5214d300e8b78f79273e46ac147802b00e2136c247806d0c26115c13d9421010a45cc7de8f8d04d20a6c99f8fc50b9616a43df8c02a35745bc7bc827b20be0a3c015807109b601b422b939f284245cc7d690c50c260a6c9ad516fa73e46ac8634f79a3de4e7c8b7819b8d9637820cbc19b032e44247bc4fa5810a3e928b7d1ef051e0214015807109b63ef42508085005601b40bd8ed324ca45bc79451ef9b9e453c8f788f5214d47be7d691ef257e4e7c1479361095648fa001c003259d4d6e2e590cd0b5a1efca2d8c02a2e745cc31480450642551291fc02b00e250849ad8b6d8c26136c86490c3200648fc30485cb219a16b45b653619e0200ac036817b26b649948b78f4ea6b700ac03884db21894afe9cf90c6a29f00148a78dbaa2df066c0cb910905ad453e8a7916ea47f123c24193649ef33de40225205810a3dd28f7d39f0d82431c6f091ab810a3efa8d1c97f03f62632297c0d70a5d45be002907ea29f00140428f98840704fc177820300b1321e0e3923e800b4f240024c85990e321419c513fa27e437423890aaa27f11bc23a90be89af136c019400589ae50840028de4a153136c9d044d7800a373c26b80050d8a378a26bc4d704ba51b4221847d000a4604147867b234630ec8b744d789ae4e82610cc2318420ce226bc44309ae00ac9cf95cca0070a3c9ab4fa38882121424986a12b2e1a7a784c851118216122a7d67508ea153a75fc49b094637426dbc0ff0089048e6db81231b052b765ba8add0c7e2dda659c6a10d3a19dc3054c5d824e3d125eec3cd2b4605c25d3cebf025a05147634b59ab5254ac34e4b21ac2a3b4a541c60b0e721cdca4e4005a58a110c002939f08f90016147802b000a110c7d1913f215209640368071091e494c9ce8b59234607c4a6880470dea50240e781c70616182c9598ba71966178c5908a82974f0014015913f215201c424791a31a1e53425acd3a1051e47ba541cbdd15062f642a98f0e96432e9c54180a517b10016147913f273a3e8c068802b284201c40028b2118ba00ac03884db091e01b49ce95c7234645bc1f58337034a57140428b5898bb50847d180d1273a44fc0158071000a2c84015807109b6123c036939d2b8e468c8b783eb066e3174a5c81a49643123c9a88fc1010a110c21990e3200642ac86e82670bc6184c3048bde800b00149a8913f1f46110ca1090a922e62c82002d351227e4e747d180d1094e110ca108fc123563c24ae78235010a438c80190ab21ba0014801914f21b9317662e8cae96b3324413d8c96964300ac03884db091e4e74a1095c7234645bc5908b53267e1bd4380874716b2182c5aa86af16a218c469351f18f5e5942002c005265946ae253801f0266016441a8899010a400c90d90dc9e133c240428ed89f470a3c7d184750c5a4d44b3a516f805601b4ae383eb284d3e8e7d192c50a9d1e6e3cd94eaa297046c08a90f987620b72335c7470e961bd4380866aa19f16c487c506f8b66433a80ac6ff23553e8e236913e9ef30b6c069835901fd3d9608d81769e93057417e83c2950f48140ed4a85950a18dc54345058a0a024c0614e4f9c9e04b40a28f649c9f3d24097906e9c5b4f6c08c4e29a596385612781e9257e39f2120c24d04820ce26fdc28d29c5313e9a2889b22ba210427e8d0b011a58ac0bd94d3015104166278105229532061f48b2a98bb09ec82f4c4f820a3a6a626c16508361ebc1e695db2a1a5622082c10518a631322f4c07b00ee3b42082cc4d18aa041444285e91d02313c62e95d900f6430a62ec07b20be09ec7fe4c4f80f63c022f4cc55110a3134253801f096a17a4627807b20be04fc9e64c4fab06221412e82d705ba103c03d905f04f60a2c6568caf226259ea2f4cc55189a041403d8c7f1902221482f8c4f094e007c9b785dd0bd217cc224928d113e20ec02c811d025a3e8c7614c4fab06221403d905f04f6) (ReplayFast.packedGroup 6 0x1eda0ffc67b04d10006102800103fd42562f285e12129492e7c885e11ed948a6914908c95a316249d144a5894a456c443889b08fe492a443c025110d2b0e56186ad15a1526e40f82daa8e318ec58854698c824f8e9f18752961f193c31b8641161d3deea348f7b0bc63e7aa36c62f28b951a62ef85e11edd517e32d91e6a8bb1aa4486545b921a51463539116a87f1dbca10c6ad121b1f0437588dd91be2432378c6ab0dd6237446988e90c2a1bc43a9541182ce48729ffc4b12621484e1f2842aa2474c6490942a98552448a9f1d45f0dd547863b5878d172f51748fe4b6984360adc11e440787ca07440d44403880e0c3c2014b67874a0e4c5cb4ac18e3647849dc4abd87fe47449dc4abb95762d9c55e858316e52aee5b48abb0afa2b025b4c57f0b022da25cdc385073e0e5c5cd4d9fa0ce518c5808d9ea32300c423b931700924644ab79006a7c3405c0018e68a60712bc9814ef3827604cc77948bd894622f29c9c7ed27254d9625a93649f4710ec7d153df8db65a029edc4a32c554f5e36f9642a79f128cb1653cd8dbe4f7a984c6df2b2948860d692209faf16c47eb4cb789464c220f5c5f103d50bd639382f498b30f6c65b419b8936066a47acc5911e93cbe2508f2ea7370654b1a410f805a043a7eec34b1fb94b6e25192da81b7036c9cd4c99984a326267fc32b19fd20a60298828a5bb5814a5a518b8a82142c921918b039e4b729e5c14900b54c5608e805aa5ef15fc831451d8c2214743e4931509b24bda90cc0312431132621c84c89e6f3cdc0018e1aa5ff4c94229848325fd187e12b94e48bb705f451341eb83d6187c2ed53af87fa41aa385c70b0df214529d5c1e911b14ea63c2878b20d5313e0118c4ea74f2d9402b8a92a74b03dc0ae81daa74305148b7539f890e120ca33945108b53f9e006804896032c047f3539d80f23bb2808c27104f24042873d17321ce49da805d67d201530664018c1897a71fa43f887e317a530663fe8c18a7271f843f58bcc97a3407c81e84fd1dd52eb6169835711ad2e865d08bd1072e2eb25d0c39f074a2e826cbcd970bbe178c6cc4b7596ea2d4431e8b76a663128c998537583aa011a962d32508ee00c49f092c4a6df4a3422353658f464dd29b0d5a70d354d6e269934d8062119cab78048a607142c9f146838cf61a0c30353018316511296cc5c125b14bbe3d29402a58b4c94981931080eb00ac03a52bf8456176431352ad8a1659ba931c003020948fe06b84612736189c01f9205845600628f9c35b0e5620643b051f183b2524421783e305ad47be0ec83592a8d47b6178885f04750bd61a080a305e946aeac586baa2e71bd4a3450e78e1e1bf428850dba1b6439c5e587f1180d439e3f7880717a9436e40188010fd22f3a7c6c2fd042934ae6da8d550256359a669ccd321da168c8664d1ba062369c03d8e5a95d3346c56d82b315d1346e15b82c11645334e2d285a9218519de87890c50b5e439a2edc6770bb5331e03883ef00dd32fe65f95d51b0532fe65f8de902663c6265fc1370276357a65bc76f06d13216108835124ee4a9404a4c73896a1e8ca014c6989ea036c04d4c438e5a1d825cec3e707c21e025ccc2511f191c2603d8c6886570cac03d87091f2631ca384c0030656021c65f438985ca564a195cc391886339c6129173010248ec86d87090dfa0ca4193831d0e1e0cac17282e30a323e4c6428cc71a363df427e8cb72992334c3dc82ef17522e643c483891a56109c5ce51739f2631cc9e490f4a1b705a40ad90da988731647c98c7300f645ec621514f85c60ba407b967699cf3e4c67350db8dfa1c3c17182e90a22031a856c4d924c542a612885f7042d41f60b0921c9fb719d425a93fe9fb3000c87a4fc582920172654c5152b1d329601e801898a314ec2bb4c25984a0ab4044808118a23e4c87a4c2b86520c9c17382e504ca09ac34082aa984b3f647e2807f185601ec6129181194a0b9c362929b19513f660018c2a9f8b0b9c1728c51010a306c7e1d4df00bd3ef62378c549f4b0b9c17291f29f270b9c172943e9f1b0b9c17193ae9efb093cb044f5b896a4df2649c2e705d210f49804c5980560a5a615cc9318b202147ad8c2a9ef300c414b4f5ba30243d262ccc5900fe324a797c4ab094e4202784c7af29513b6e12885f72952085c33787a92a113afe86a85a721b5345e2fe89069a2304dc6de4ceb8be651c266fc48d0aed21562538ebe8a7314e442a95c898070d4cb104b6d896a47c2592c53d2acd0dfe0bf93b70a723c2215fc2d90766562a14dc091057d065e42a931280670d2c11b4003aaf2000a002c6792c7d000ea1080031a2a000c015803319ee1bfc002828f00da061c3628d112b8e0dfc14d86e11a2d0016001802b000a55646874033a792000c61d80330006021464e403399ee000a002c003000a337a001c005005650840018033052e33aa019c0032842065c0198b2511ea4f246e54b258006065c5b64033832e000c0158b250066300c5b6c00528422db2592cb25032e000ca108edb11ea02147d54edb800a50840428fa0964b065c001800528422c945b6d2c520f92c9647a90ac832f000c5928b6d032e50840198003010a3f0a5b6c00316d9300eaac8c02832f065c0018b25a8424f246f24197964a00acaac8c03000650840cb9005010a3df20cbc003032e))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c9694c13888a2a3c52f8a9314de139c3f4943e98230d4c183824f240e098c6088abf1946000c02d8c7100ee3102608c35305c610449c88308981f016c60742638c5a541c1314c0f9ac604646688c0d891a578a605c43b0c0929b65448a6d072629325f2c6210cea135459f86ba97232e443278637147d2e46520863b15512b7e35095e527f129d61f28b9084c7098c0888adf295918f6536863d14e92f7e2bb85cc978713e43c08710967f1d241f3923296370d4c18486f505c654bc8c181e72ad92bde05996412aa610f43134adf97862c6c088835307c62f8458787390612481c059805b17be08b4919864f0c6e28fc56f8b3f15ed2f7e327863712ee559a5e1cb1b17862f845ef8b0e97c30f8c3a5822f24652f7e1318bc3163618b41a982e30e720c240598bdf0ca200fc5f0863b12f24e525f0ca1327292f7e3a58a1f22d12f0e1318bc1822252b25c8ccd103412dd61f2840f2a96358a231c5d101b2118c3134b5983a6549a58dc26302222c6a59fc057072230ba58dc2d3040e099258bc62f0c8619045f24b158bba19046354b1386a603fa588caf51c5e02147394af580ee47aa562cd791b7201fc69c4ab79b0a21de6eb807f1a8d1eee05c911a8d5f1abc3dd8d4d026235723ddc12910ed1abe09f8ba68c6b0d4c17183090dea44c40f3952287530c2437d809a84c70d4c18386f90dea539c05c80b32a5a5414ad4862d02220b8c59f923323060f941f383e3081e044c1318ac5199e016c1d4863517822a8c6058c0d181e0e443f0906a8c6b18d431f8af5147a2bac5898b150ed60e4410f86af0f7518d65e18c1316222a945c88c110ed60e44357821d0f750ea61d4906b162e18d43188a4115f22adc02b81031acd2c5e58b864916321f8458d4b1795522c5c02b81f91b192b161a983070df2539c05c95052b5218b4a9f8d2516b2010c2298ac5166b2cd431c864d18152cd65f0863717bd2b167bd862f0c862a140d78ac484c70f9c1a983070df25414ad4862d04c6010c59a8d2516ea18bc3238b7a9a4b444c31384d51a19098ea7380b901660f940898353060e1be4a9695052b5218b41318ccfa9c61892131c40f0c5a016c56e8263199e1a7483385e1249636340908f32999f295c3188a54967f0d4ca7380b32a0a56a40888ccf044203645874263967e18c43248262967f2dfc52b8395167d2b6e56d864916dd343e554863514810ea66878393075228d43248a769a1f343c1c88a430c922ab2687cbc50c6a2bea668ce2d022529ce5538a730726294a06cc22b01b1333e00b8493199e0b4c1364ccf961e08bc249801704d931ae4bc864514192c3e587911528e2302a088c3e10222539c1a98c6b01ee10a2653c35305c610f49c2955298d70f841a98111060e1bd491981ed0516539c17192a52aa6124c1334c5f8aae15544f540d98462554a01ac1ed006a036261fc13d04fa1e2c2524b0380fe375254bc6c521f9098e51f8adf07522c62088c35307c22c0c21481e90222405414588ac82230d4c1f08b03085230fc54b8c5f041a044485981a882230f84581949118d6044440b87490e960d4c0f48429187e2a5cab68c5f041a49f4922819d0b7a016c6368263194e00fcaa984851262252c4a289490d421a4c3548d28994f1d1c3a5866d0ca2310425f8c7098eb34646208d252b323342131c26305ad31ae1a983e1160610a40f4956d06060b8c92f92a52aa504461f08b0306a610a461f8a9702221d1c3a581e92ada317c1068c6b200617dc0d492350916554c01f86511a1d31aea9f83e116060d4c2148c3f152e044463587490e8e07a4ab6830329221ee440d4c6ba5664e8c91a9195051e06a262fce7d085130fe90387391cf92a5e61f835307c22c0c21481e9051655b44568a9724f930fe1a983e1160610a4a489233202a1bd493e8309240e490c8c48487092a151c8ca8063051e31b466788172bca30fc62f8c27187a30bc60e8c4503021e2c5164c5f98be327c03b8c6a98bf317c03b8ca72b32325a62fcc7518be5666140878b14b1333e0318c6d0e921d345128c3e98db31b46138c3d027a30ba636cc6d199e04e464f4c6d8276051464b4c3f994230fc03b8c6c952f2a5c8c44b0381ee2c0a54bc491092a554c1169194944b289454b8a950b062a8254bc5810afe2a5a512ca27144a15f45174293806a0a4c03655958eee49f2a39c08720bd51566d480811a814e769ce8e0a9cab3954a39808728a939566d0901d00f63952ac7c03500d92c0e1f0835306121bdc37a927d0e7207a41718b03002a321282cd05904ee09e46d84b03839a074c1a9830907c21bd491986f724fa2c0c08a55838f16050c27e8a90aaf3294452c8551149d55b61a983090e72548aab3d3952b514d6e2728fac844b0b8c8844221844a0882434c87f18b11eee1eb82b3050a0da444088688d1714d42d195668ab303dc3dd44c78a6a168c25184fd268a225444d84c722ba1a2c2ac5191a6b64642ab3c1410942006c23784fd2871558e33d959303d21a7c35086010be223643bb925f0e22152424b554790f21adaa75c24f2ce534de6bb807f1a6d538e148911ca9bf1ddca0587b28443088400c54d38e2e19043a954d191d6122402f47798ef21f52a5cc01f028a0a9aa5ac2230555455626e9154989f04ac62753f58f9a0fbc2cd53a389124fd2102c56b077e) (ReplayFast.packedGroup 6 0x44409188d300e607642178817262a04746b18bc104d12fbe2418cde80e7047443583e511a60444a9f835300e6300caa593151ac615cc9d1922d2a552fae5f585530aaa2fba5f5cbeb0aae2ffa669c30301660b8caa996410922124c9018bc2980701cc5894b1b96362fb6a2a8dd080e721ac1f288d30246044407b811d18062fb402e8483090e01cc08b81318262333c670928519a602047814ce19cd6020482f4cd3a50a04a40408f50999f405c77681291e7904c66288ccf0102405c0a181311d79333e9428e030256386a628d05f028604c47614bed823a33340898117002612541364b1b963601e480b813f1dd92c6e705813f1cd52a0680b8eed027e36a253acbff159630245f68c0517f619246944a6d960a155c5864a518906121c2cd486b82460d4c43548d382460d4c1f1886b885248cc37a87c381ee0c220d2c1cd07ca069233bc3e3045a48ca091ca6d007e048c244811106a619dc0888b1b0752048c37a8489044a0a1c91943a986a602cc1d4467791d60c1a31ac22524650a4e66986768513073453a428787c609a2131c39314a1048e1a98ce1060e1bd431a80b314da04441718123230600fc112c28b03da5374136416f80761354b0b4123aa5e0d4c67083070df654fcad484552a5a54140b7805d024629b42368263044a0a1c03287c305120a4c207804310da5394a47886b0b9631442e6486da142498c6f94293852618d2435ca250b3237b4082909a8f8718d41f3829381ee5242144c7f5199d0a1e1128a6d2a5e0d4c67083070df21bec37a953f2b521154a96950502de0174091846d04c60b8c1448b3f2466103c0018043174e0a1ca7295871512172ca4784d92bbe12542cf4289aa5e0cb4149949103b20a1c3fa8a80850f39fc0828d4a844b54bc1a98ce1060e1bd4a9695052b5218d40b78123055a04444a38a7714562a94556822507b2299403487c3050e086406c82890d562aa2143c12302de18d4670950506a656a4552952d155a1f0ca978a2b00d2044453b83d9055a2cfc55786ad050d1f0e4a3886b10da234c48887c324122aa455780d9167d089605983e30449338667081f30c6a02cc0b7812314da098c156953f1b1a082c1068d37125e24f4695871917c2441410e89449b1b29b402192269a6f00fc00c4d2b926624bc646893c99c318d41818a6d06a60b8c67087472a0e197c33287612c92460a670ca6d024605bc31a89470166010c01f9395244d18d61a983090e72539c07f840f0c6905be58d81d3017205cc8da816e9637044458d80b30172552c0e68cbf800629d258dc353163603fa581cb75097e2c0a5d3c0031a8a498c73d4b759c7212fc6c14b1b86a60c2439c86f529ce0444171840f039a074c5d345ed9bda3c74aec909a8247098c088835305c604742f68123262a2dd4a7383091636302c65f86f50e72103c5d3c241174d2dd6091811d022202ccaa58f2b023207342438b748247047402d85ed04c6048c0ec80f7199908961a99233044a594c16b4ccd823a300c3574c0f9a9201fc6c34c0b86a6302a5d3d54b02264d64a7345ed84ba0474536811106a62e9c39c95a90416197c2fb83090bfa17b419886ff0e92303c69587b9103654bca48954b00b634dc66680371c9d3336666814519c134de19a8331187a30840988c2e9a570d4c12e8ba72b52082c39c83090bda303c059811d14da54fc62e8d19807e4e5262ec485092215c2607c331023a29b4a9f81d9007e524402d9553102e31b424284910aed17b61a9825d174e1ce418495a90bda082c08e953f05c6303c94682d707c648cc1169553090a497c2b885770f2647c2607c35304ba2e9c39c830901660474088835305c60b5c1f1923301ee303a5d3c2e327da3634334950504224d740f391828d5f1abc68c8ba70282317268cc6af1a55303605980fe96eb0d4c07f811d02220d4c17180b300ba2dd46368c0d2465340610d9104991b086c019834b0e325262609c0310a9d3046ab48d36981b552c08c81cd181a29d25e0c4891a0129b613181112a7e2f0439a872f0e723044a7380b908a6304c7958169191a05a468c869d14da29cc6eb844509ce3fc46dc908504f651926ebca4f14de0e4c5484d198d3a419c93a84e720bd32362b981d9024609743374c71a4e2417a077c58301dd304e5e08c1129ce02e437a82e32866323460894e701722f0439c872f0e6a1bd413181112a7e0b8c609841118e9304ea4883e307ce0f3c22982ad0d3a016c5ba8c71151241ac5368c1314e5323660894e717821bd417181d918ea10442e64c75a2124e42608d13506a604445e086f5060603fc2079233045a52b2605cc0303b203fa5e0c353060e0444ac98353060e3044184842726ba375c0889207039a552c02d840f0166098c71687b717820b4c60592331a323234620812f18e9302e0f3822d04225904605939497830d4c5e083069c5b0d4c1838c110222481c0ec953f274623aa6ebc2510cda36365f082d69a731d84a9488190ae5048e69c81231ae134e669c8f4702723cb269cc12d02423e42635c7470e92206a608cc11292231acb074d298696033c2c188b098e31edc6388ccf1a4b349482b90669a4b1e243c39096999f2ab43f48ab098e31edc8359099214a56646e14a8995021fec3f18aa095032ab44008a9e8cfb19f435d4a7f94fe2a242a88a8098d7)) (q (ReplayFast.packedGroup 6 0x74c0e681110aae185c57c82cf056d185e0c9855706a6048c039832d0852074c0e681110c2e0adc1648ad28c2f155c1a9812300e60cb421481d3039a07640888617056e0b0459d42b7856e040407b8cce8c2f048c1a98073065a10ac21481ad0aae1f7c22fc67d145d0c1e1148353024601cc196842903a60764a9f857303260c1c2ab839520c10dae1ec836a860f0b841148353024601cc196842b0fbe10a40e681d90432117c6028b0d140e2b2c39f871906960f6431280d9180218fca9d88e511da233c4188863019e2fec30b830703e608ea30bc6fb0e7214b45ff84570c2d18961a5835329ce0c240f9873917fe1924a9e88ed10c608ea22fc1930452048c1a98073065a10a407b811102460d4c039832d085207340e981d92a7e15cc22f8ccd230243d4098445f8aa6044c08b800d091a121c037805d16350ade79e954b022e515c54042298326048c088953f04522eec58482b707222d8a15bc2cf202d08a61a9812300e60cb421481d303b254fc2b98193022208a45828bb7072a405c1608b5a8453064c1a9812300e60cb421587df0852074c0e681112a7e15541148ac717720f6408183950ed647f47a288832a96240c1848713072508a60c9855506a6048c039832d08561f7c21481cd022254fc38a82290aaa0ada1c9c3952a8508a655a8af307b2040c1ca876b172e550a0c9c353024601cc196842903a60444a9f82290f06064c51c82cf1bae405a0c9c353024601cc196842903a60764a9f82290f0615cc22f819308561f7c0d68a930c4a15441c985510ea219f647788c509d216ea312c219153a28ec3b982cf0696474a1c9ca41056f13a416790328453117c0c98353024601cc196842903a607340ec842b066a0444a9f82b7045254ac8eb880d03ce02cc97383930cfa554c33b8a5f14ba2984532862514d119f649b893d12962504312894684530864a9f894914ce2a445568a43045a08a45499553059e539c0f99104856f0d4c196842903a60734215953f0506563c15b867d145a34a4521467d8456074c0e681d9065a0cd48eb880d01b2329c49b893d129625044a383930c4b1c643f542b786a60cb4214842b0fbe074c0ec821907522ab45218a9f15560d2c15b84e90de1117e1a9812300e60cb421482638e5e1f0a0c9c62d2a0e064c1a9812300e60cb421481d3039a0764a9f846317c2563c13183a981ee475a131cc030ae619f43128a331486288451c855100d23a5a0c9c353024601cc19684290e721f0a039c2630c5a541c0398b350752064c3dd82630246117c316835304c200f4021820d040e1be44358647128e0062435c94300311be649d80188c4b19245538a6314522a342a880690c4919f65478aad14ca28ac52085510c4b0adc72e446388c6343c552446388c628f43188a3e88c718fc3248aa288bf098c59a81930f7601cc469953f06a6117c39c95a908c60c2222fc073166a064c3dd8263172218b4469811106a6117c18386f9223a189222fc073166a064c3dd826315fe2e44316886b07ca234c59f835308be0c2460586f90c4a189c26a84610d7612542cf80ff03b2104c1498c0288bf29cc131862d166a0ea4435833111a62cfc088953f007e0c0c1718cd32c82005c95f8609247e117c33e4a73aa7e01cc59a81930f76098c1a9952b23ae234c39a846314e618b4103803d00862bdc58b4a73aa7e234c0398b3503261eec131873506a654ac8eb846315fe2e44316803f03d22bda231c62d167e082c1068b91235e17443128be5237a10f426a86bb15ee1224231844e94e32a2c38c8a9c94471ab4a0d42638222234c1318353295a54aa482ca8b0fee2a3a46ec4b108a90e4e2bd852f1449098e59a81930f7601cc43583e511a62cfc091811114e6177469b83931bda098c0ec842f0d3a1f7c46e8a590d22241246ec8dd0d2a2416a568b3291bb296c35692090d1e23743744263aa7e375c391857304c624142a88a711446296c52585810fd6363452b4a718d2a07fc825490594f22ac453887eb1b1a2ab23f5c7eb120937b6539811100e62cd40c987bb02462cfc4698d37057a0e4a69bcd8d1a6e296452d8a4b14ae1f8443488f72a7134de0ff94ad1b3d29ce59a81930f7601cc4698123022229cc69b4d8da95a541269bd01706a634dc53182b314a529ce59a81930f7601cc469811106a629cc69bd4ad2b51338632f9506872729745338393148d2a4e38c871f15591eee0e9952483271eec9858192945f0d2ca4347738c9e54ea0c9c19311a60d4ca958735280e48743dc87732329064e039886b07ca234c59f81230222338421781d303b254fc0c98a8b15222a4c3f28dd720d5064e21781d303b228bc9ae8d37155a2ac45338a9f14e21fac03490f103263a8269bd35d1a6e2a845308a9d0fc20af48234d378aa243b43fb87e5155d28be5178a2d144e1f942a890ec9a5738cc72d80891d1129c654f8a2d0b022ac2131ca7104c62a7a694c2b700d2396a515ca2b00d22992670c2e310d60cc42128b3500b62d6605c8172966b21ac1f2811106a62cd424a8b59022d337e66f8ce100fa02047d94ce19d1e022471c4b3586a62d6459a4cdf9f0a397c03f9036920b1d44482950e98072a7454c864914752cd6469811110d60f94aa5922d29cd01ce43583e502220d4c08e807303b2300caa580fe962f2c5c59a4c03aa7e) (ReplayFast.packedGroup 6 0x93c3f54635822617b6397874700e60d4c17195070ec2107c20680ff2466092c9c8411380e60ebc1a981130e8e1cbc3b0841f081a03fc91985558166099225fc1f92011118e68e8279187909a61348b8f0aa62e32134c5570aaa2e22091cf85206e02146d54113822629a403a807307760ef40918269045108966c58e4100ee3daa091c12300ea40f42368a690246044c01f8225008601d4312807307760ebc1a9841b0812000c62a80ff01660bf466885cd0bda10ecaac84772aa64afc25f8add08c62b6c31a85e1037a3c8a31acc6f1d4912fe25f8ea28bdb2bd473b422580e60eec02d8075075e0d4c61e8da90836102407f9233016608922ecc6352095044e53481230bb2044c03a862500e60eec021805b0bda412c6d4863584fe489c7f245ed80e60eec02d803f14d2048c2ec811308da01d431283530836000c07f82fd0cfa17b4aac86350f7519f603983bb00ea29a409185d90226106c001805b0f7618b41a980730776189403a8a69024617640898043007e106c07f800308da18d421d84772aa64afc02b84628c6b315484545eda01243ec13f8de88bb301d4134c1d90b99044e312807307760ebc1de835305c6044c07f80b305fa0c04021803f00b615441348409000604440fc86350a5f3244614807718ad04465f5811084d300fc823843106620f941f383e300da09a488e9267091e1254342859b0e2213e4297847927be3982089c1cd00e60eec1d78043244e176408b8113092a1a322ecc0f700e6102c1d7835305c60c2c37a86fb2262026c132ca6303da08b41324229aaf208a43e18b708453155c2aa8b5a8247010c91380730246532407b8043081607340ec8a6900ea18941dd83af077a0d4c18586f50df608a449d82c10aa3176451585550aa228e22eccb09161a154c521422981ee00fc02182ad08da1f942ec95790136045c9348487221a4a0c22a8abb0bda08a433e87c28fcb0ab43f290f517d91f961568079010e43d4745467d8fee1f945c04123855a29a403a807307760ebc1de838106a610c4021803f079e0f941f383e300b601b433e812292774044536467d85660b045788ae7156628cc5778aeb15ca2bb439187e10d2a19f2091c1230b9a55e449d8ae88247048c6bf80791c6929a60398353083e03fc059803f14d129b66f582731b2929a61dd805b081a107420f83af08a248cc531c1ed147f53741354a2b94da28ea2ecd5790bb224ee2aa87c38aa62d8a2eccae9131650722c4cc9f1986020c61e44518f863274041808519790366039830101660ebc1de82e30e9648cc115845129ba1e0492f80d888a3124400c407580e60eec1d783bd06a60b8c22881d911a62f0403a8589092214f429f853b221a461c51580b3060234e451f840d0cce010c01f866927da00642ec893a8ccf19bc8948666947f11440ec85890a76172a515c45103b22c4a2c4c45103b201cc1d783530b120a6c07f458980e60ef41dd845103b2234c5f78a2b06a616f42c4923901fe02cc2bb848517820ebc1718a3f08124a94a0e826894c304145884a5d810a38ba51fc3bd07762f040ec83af06a60a1c218458987ca16240d04a2d9b2201fc6994a2b80e60ef422881d911a60eec03a8bef17820d4c07f85cb1022103440c8a210e964fb40218666944301cc18080b3075e0ef41a982e303de48642978bc280eb11440ec8353181a01d22c4c003086101d61a9807308a207644698a2b0e9a480c8f782fd1442541ca458a3f00ea14bc2e58031081a507400c923326a208ac5878cde80eb07642de858908620f8c03a8cdf145a2c3c230847c947f0d4c0398a2b0e9a0ebc171840924664a941124a2b80e60ef41dd845103b2234c5f783af14561d24530848714ba000c51f82890b3d29761a9807308a207640b68747066a1d2c52e4a6186a601cc1de845103b2234c1dd816d14561d1c19a874b0aee14ec51f8a5d81fe0bf41308b0f198a328c0418c40947f076420e85ca945701cc22881d914560f9c1dd8353102210c41719109167e0ef4469948b17de0d4c17192a501fe4e4423e843d01b211aa515c07308a207641a98a2b060203fa516c431065a098457f4a2b80e60ef41dd845103b2234c5e083af06a60b8c49d828703df11041719233254a07bc00c4a21844248cc204826092774a345e1445180e60eec1de85731fde1144481c2432c91114603983bb077a15cc0b680bd05c6240c20d81cd081644c43a58747281212bc22885752962010c01f848d00de2c3ca3d8cc4920701cc1dd83bd11a615ca378cf630de235c409d8f2c91a70d4c05e80fe917b0bf407f417f82fe22f2441c183117921ae4358079010638e2378c6f11ec521ae7c280771cbd1fae93980488f87309c6168089186d1eee6bf8dd100fe3502378c125025e360a33ec10323c1189603983bd0d39185e68d8f01010e356a22fc0871a350ea66ae8f03010e3bb2183cd5b29f2377215bc48509261a8a131c085010e01ec715422994da29d42ab8b5b0582015c6d34193ab5629449f3859a8247020c03e8d4082232a9c5468551153101ce1a9812300e60cb4214811101ee090ca73411186a6048c039832d08520ea41a9812300e60cb4214826306a6048c039832d0852074c0ec953f0ae6064c21587df035a04441148307056e2efc5e38afb0aa6117a15bc19306a6048c039832d0852))) (q (q (ReplayFast.packedGroup 6 0x3645c181a524661d343a58bfd182e07bc0218be7200e0da622c8cf283df2c741618cc0834b0d4c07f8073075e155206cc30f0b122044039840d083a1f7c0ec803507760e041ed876f034a23941b487c112122204a098125025e04ac06c862503de48ca312c7390e0231ec61382fd0b3907be0ec8353066a03fc03982fd0166204420681d911a600d439c83bb077a0d4c17181ef08c616742ec86b71b0d03664088073081a07641a9874b01b10da62ef8073077a1ab43548369145e2e545f08c1486d301cc1dd83bd06a60da45c98b19044648cc5be82c900ae016c616436985c62f848948aee834b21fc8fd81a4861f0b8c1a9807307020ef41d783bb0bbe076446987df081a204431a830f14ae296452d87150ed60f6c1b488e523f61f0490486a9148e2f8452a436994ae1dcc3198a30861f0c3c171835300e60e041de83af0776177c0ec88d30fbe1034408863506d22ab45488ab1152618944728647148618ce89480430c7a1d42312c76f07b621fc8fd86250f82299c3548be115550da63b586930f1a2a4c38a8a8e861f0b8c1a9807307020ef41d783bb0bbe076446987df081a204431a88fd11ee23fc474887f11be0c3c11a83690c8e1dac7ee862514ca2f845c886328c8f01cc3ef81d911a6177c1dd83bd155a28bc548463385863f743498aa9155e1aa4374436994ae3f7452c430f91ee47ec171835300e60e041de83af0776177c0ec88d30fbe10344088635061e290c558912907b61dbc3e086a915550c3e47b887f05c60d4c0398381077a0ebc1dd85df03b2234c3ef840d102218d431988f723f60b8c1a9807307020ef41d783bb0bbe076446987df081a204431a912900860c3c5548aaf07b61aa4a07430f8ed623dc43f88fd11d21c5431e8753061e0da231ec64d150918d65258a7914f629bc53b86930ed22a4c3c688fd11d23f7451a9129008618f43a8463398b22912312c3d706d10366919823101b203fa142c2c30c9e0d2c51788e511da219c4318285170a2f845e2821d04790a1616186ad04360f7414241a580e60ef41c083db0ede0daca09950f0f8204042bd81a515862f843548ace8bdb1dbc43f91fb06d6504ca878ac9020215ec0d2458983b20d4c07f80730776016c2f680b300e6103420e81d9075e09942c492328bdb01cc17e8811081a076446980350e720eec1de8bc10b7a53fc2f687010c0e49bc30645ed80e60ef41dd8bef17820bf405980350e720d4c17181ef251a28843034463a406118a2efc03519c217b22ced4110b3a18322edc3e70fb117661f186772839118e21d8441090a2b7c306439387ce203c21842b380464b6c27e8fec84e719d48d54133826635e46888d5684d3212c1348d6f1aba047c6bf42458ef6453205ecd691b7a04ac6ab4075881609148984035806a3fbc48180bd0e7601d41398245246509ce0398035017a0d4c20580fe848b1c0c28a4113824a176a088c7850b662dc201ac113048a114c03982fd006a18941dd82e300b60acc088827307263f6443b85e514590e4e6dc80891b42102463a42b38726091403983bb00b6044c22982fd006a18941598110872703dc12242b39b0a35e42f28d7284e7311461485e51861044603983bd077609cc08881d9048a016c08982fd016600d403a83af06a60b8c2f683930512552c6be8d6d024a28a40be8d3e84e70914039803500ea18941dd805b01ee3f643dd424586a6091407f426984d2470c6a74269826e04946a6424584d200d403983bb075e0ef41a981d90836073420584630452044434a805b0c66176413982c1056615441228c311b1e48cc11194ac848b102c17185df0c6a307c6af82451aa118d620583bb077a13f45488b8d0256088c9198c212c6230a22eccda11aa6179427e8d8b152258c40958d6488c701cc01a807529923772134c03500ea189403983bb077a2c4c0ec863304d208a4a648dea84d3102c20d83bb077a016c6228deb1b7e35846d6923309fa0b041598551044609a452f413388c63bec0998f9a88c704ec0a08ecc806b00d40ec835308c603fa2ddc3e507c658ca231c03503b218d4089807500e60d4c17180b305fa0e4c2e6841d081a199c4358aff22522c5a1c9c003005601242e6840d0cce513413080710916088201ac07307760ef401a82290c6a044c1d7846316a22de45ae8b3d16ee2dac52987f70e3e06f427283930b762314480446380e60eec1de8035045218d408983af07020d4c1718463169e293459b8b4d16ae2d543b587230fee1e3c47e88f711d221fc3a88a2f06d618c456b8ab916a60f94894446380e60eec1de8035045218d40898075075e0d4c17184630c8e11142ec841b08a63e6c04290808bb301d431985d88c8f08a45ad8b6316722d843fb871d0d4a23a452788fd072518ce08984528bb34084043908088c718cc323864b14ae2d845b78b7b15c211140de91290816114c7cd40358c6a044c312807307760ebc1de80350222015c53f845308c611140888691211d118e5488a6f151e24143238f252a261a9201ac11300ea1894039846304e209fc68e904b083610247e5923300ee0a2c01a8ea488c7015403a862500e60ebc1a982e30d1a1bec2ec808308c609e47e587eb081649da2ecccc30bb223aca56868107c6088c14e82aa8df724ec7f2468d80ea01cc20d80030cfa3ddc03b8e4c8cfb) (ReplayFast.packedGroup 6 0x21d2075c0cd09d6028c29091b301d5058e39281fb292608ea057c4ed27b9029e1dc93d280eb1de48ed86a080e701cc017802d2c4901ce0238049049644c2027c5650a21010633984d1115500f617382e51f8600f47c9804f000601cc02082651869010667f8037008101ce63287091835013e039804f19b21b1419540739a263e9401e404f807a001e00180730e120ad40398007000631940538cf90956013c00e80af191604bc29b8f931f4a324c67f8d0319de09fc03a40af98ca453c02040a785c60ba4a3c8040800f001c7c98cfe808301dc64c400782c6001c67d86fd063a1d8c38683290d0e3de431380a700822c3c7be86068083010414b40a78e1a1bf43288b17049e181a003c07302c631fc00d8b9908f64c6c12e8cad19fe09fc256804d066a039482f82ef027e016441a883f014e02bc00384fb28a6080a19ac47b063a0b9caac8f791e4d058e03980030e1101d6264943a80e701cc8bd8c3480e73df41958687184a1c3437e8c390966058c8c280730c0e11ec03a430f97a630645eb403d9f2600f2161c1d100dd0b061958cee856b3df465642658656309401b8c3884532194478953a80eb01d4a5040d985c60ba48a940758dfa1c3c91d851480e71bf43878ca8807b3f64615403581b2177c01a807307760ef41a982e3007a106c20580f72992469ca8680750ae608a401f802b254a1d2ca0485fd28f6194466242298ae6543439c8049089a145c21f84f1272901d601a803d01ee543439c807305c608a403a8265005e0122114c073007a03dc01a841b083e532415a8229208e0d4c8d385dd01ca0bac81e8eeb1b4e0504159901f2682410c36d9030856b01cc1dd803d01ee00d406c841b299254341de8551051240f2114c03d00e6532406c83bb077a0b0411482899bba021c8614265889a144a01ec07306a622f401a8353234e02cc06c8073007a177c1d783bd1036099459f428780fe34d201ec35300e622f401e4285887e10ec24285750a3109ce00185bb086108861108d4f0bd237f2110c2211a5e01fc6ac42218bd2021470341138f02497a01ec353006a469c0598fef007a177c39c8073075e0ef41718221081209cc089866d157e48cc23192a52409044e139862d00e60ebc1718353077a0eec01a87390bbe036401e91a71fde02cc110840900063344144846d007e11ec02d82d7147e15cc00b85d92c4e0a4c5308c3d1846309c0898c1c84e701cc1d783bb06a600d48d380b305c60ef439c85df01b200f47f7822100060a24139803f050a1754aa486070d061a82142c3af147d09ce20491a705c609cc19a8c7484e71ce41dd83af077a2cfc919874d0e96589c1428a250ca2348a110c43106620f9c1f1846304421a0c1434221865a0cc4110803f08f600642ea82c2844319b42e882730c1a113c24184890d760882139c27304435394943403d806a1ce403983af077a0d4c106950d00863fbc059803d089e088412e843107c60ad4161d5650c190ad60398035075e174c1434221996610ca01ec03d090a122400c82870baa10c412e954881b300d439c807307760ebc1de835303b2234c06c82b5041a543402180b304420b0c01e8bdf09120a1c2428019086217548a086068587088401a82b52a1a02cc021820d03b2234c39c8491090e113c30685d51949088603983bd0776076446980d90442173215ac35303b203fc06c81d911a600d439c807307760ef417e82b5007e0b0c2e685cb17822fbc29d91710c1a11042ea9552858757945ef84b50b990ad603982fd01b2076446985df006a1ce41dd83bd056a1732142c74b0e022afc328859d050a181a15acbc1242e53fc9ea8432853710ec24286a10c190a16af2829b0de208865e094fe83df3a546a580851c7d03660ec88d30bbe01cc1d787df083a20442c4830f01b2155c11081ef0e960a1456c8b6516c22ce45af8fdd07b61aa4a9088e4850b155c1d783bd07021a4c15a8c9519920b0c09b95e519120a6c63e41ef8442162418780d90aae2044039840d083a1f7c0ec88d30bbe0ebc1c0923304320a1434982b5058607bc5798bb91fba0d2c32791d283df0da438a8bf703de504c5f8888117c224249048b8a86d31dac3c691e111fa0f6c4748bf71fba2c2a161c125025e04ac6ba8f8728223b2215ac2c3056a2c2c5798ae717c21af43548b06850b2b645b28b6116723f741a5864f0ed21c541ed88e511da239c8fd886311521f0411e86c70f19088601a950d01660d4c039840d05c644a42c4830f01b2155c20e81d911a60eec02d828513de2d7c11082c900ae30b4919428580e60eec01a950d01660d4c021820d081a0b8c8948589061e036440887df03b2234c39c83af077a0e04142923308c60882142c05b0aae1d3480381a5050a07bc5da836917610a165f493a717b611646e341ef87b61aa4a0992e1281d0696092812f184d03664088073081a1f7c0ec88d3075e0ef41c0835305c603645dd8bf9034a2c248948bf30d521af20d2c07307020ef40ec88d30fbe0c3c06c83af177620445fc85ed10ba177c5fa8b63081a0b0c1a5864f047a086410e92330e962fca06cc81100e61f7c2ef83af077a03645a08bc7179206941428afa834b01cc1de83af01b2271c206803506a60b8c894950d00862f140598bb3044248cc3a6900706d22ef206cc81100e6103420e81d9077a)) (q (ReplayFast.packedGroup 6 0x1a940b08ddb1f72020c03b9047000607ba54dc3652b912a4e2b380bb0a2521b64ba864f14191d561c2838312fd06360c68981074a271a0c6c38b071e264a0b0c18d087605843528dc282c30584823818d0876000c73f807b21110636242805f087a1d546e6818d1be6433424d8161208e10ec00b80112b9a000c1278d4b1b3a00a4996929b1bf11d560c690cd15260584823843b0eaa000c436807b0d963ae23aac18d219a2a4c0b0803d208e00449178c550916124ca2c92111f451bc624984850de10636866818d0c5a05848238a93020a1d548c08de68eab1a943aa4a8d869628fa3aac18d02c2411c8668a9308761d520c6c1611536411a0b0d0cd0876424c2428161031a461478b418d9546379a0b0caa31bce2a342428011091648ec02e81611a3e34840408ea9278201bc0c681c720990586242805d02922a4c0b0906b15221b7c8c08f689547021c8664a93887610f4849846f21712a36551843b151a422437290a0951b10f42428a8d0dca2a4a546c485087a43846f990c1093648ec7e2805d230a11bc87f8f67023a05845468f209527376c857923b1f8a01748c2847121aa3d6408e816115263c32546ca8d20d52a8e5518011010e01e49268e949547021c87086cd21c92a669ae80c48ea31c643a84a9182522a42549d06b1523128c546c0230c952a1600894f095031cc43024755a12631546f3434d819a0d348ec87548b4f488486185a721891eee6e88d7f0f7602240018da894ff04fc8b74a7b8a823d6a53cc5bf232d29de1be959294eb16bc7484a73819258dc06042e98bee378204cc2e9013252f2537c1852bed29b637090468f871f0c8f48efa9497128ca5548d38946512a09aca4b11a604e409e81351ab929a611791af0d69299e251943d25b5299640a840c94c71514a5e4a5f865633ea52dc32d0c4e47722ebc6270c52175c3e984d90d75039e1a380e70809296601882310c4d295e33d869a91570d744554a558ee21ca440487b287bb0f7415e942094a70d0ca694a4f814623fa526c1e929d9292e76588d31a9e050c6bf4a478eee1ee2522c4af0a0615c427c931115a1290e129804d22720d4c10748d394863bcc4698db494873b2c6bb4a3fa39208fa04ac02d012928de82080031d3528d682180031d3928ce32a94d494630d641f182e70672035c2cf490187c60b4c218485f8e4207dc178885f120128be3489066874f0d0404f8721074e46c2516c3bb238d28ae0da80691c6108ee178823b2221058e19f8162862703341894a298376100a085c10b07d6029a510ce03127701e46aa490f869210148e894d2920b474c7ee4901855e54ca3b5d38508d50c1e18381270ed523fe1a0953091fb155c76348f7814a028448d482dacc639d208fd1e5024e35e408f8d6881d3505441680e881e303c401a44f1889a3fbc46184f11a3108be35a822f0d75234e09b813d1aa918266868608917b4afc313844100311c3e84b90951fe91c36387870c91671e9417e94c49157088c17348a9821252f2435c5c32a212116422936490971cb4a1541279096049c7a7486786e60f1a425c127109601ec0018e1e90a7459caa7948a909f107c96c45f9895e11eca58844f0bd617e4281928d0f3615d2425c127010e3cea422cceb27d11f960c6955a8f8705040938f51010e3cf4001807b1c411e5e59294608f1f3d0c01b90668f1b301c60487f9179d1dae787812f1d891c76191831f03511c5606983f322511c3e3878b490fc22d1a387c7ed0fce2dfa386cb8316961fe45c045df83d2177c91347098b5e4f3a381c42924b24752380c493002e1bee1f083e304d91bc633e86a08d7b004402446a5890a017a346c34315811a1639985108d071e443ce925e8cfb1e643d5925e8ccf1cd4184464b811a14dc27e9345112a226c897884122ba510a2cec67b295e1672323c3e5035118960a5957a8bfb17f4834905f0c4a36cc8c086c520cd18f6127867d227201341078739240d17f682f86251b6618d42fe90648c6b09749b9463384ba4a9c0394625a0be01ec04393e08bfb1b5c8c090668bdb236435045e9901e1f5a2ecd1f91c550ade15682b721ea38ea15bc0811f690a76968884f25b509e6070810e811709e404580871f690426342837711d5022e13a8271011604247c9867b00aa0ab48ca81e92b261804228808700f2417c71894ed06ee00ac14e94bd24be025c00c408b811609c4084c0871ee5022e0f4821504e209d42ec94732b6a52fc2ce8f292b2619ec8ca83e910963e4c17582f728160adcac9836503d2021c7d78ed11f2e022c00d808d09fa214a045d2d1021231ec045947c8bbf4d0c10a45d9896a19ec7c986a32c7e1e5c3d48f6d192e497c0f4959311b20dec64282148b3b19ec258959303d2180cadb403b8076188423340d581aa03fa2c4c47b1a2d15ce939821716b24b22159c5dd041e039417582b28ad319d4a7f4563894e4cb22aad0f504c5154600f812f0a6e50e2290c7990e21145633a85c7215a1732280c2cf05a228da276c0cd0b9617140d6854d0a01132641694a288c715a42b1440d86b61d7a1b4c35b1032310a19acc1120bd0ca61f7930e85cf0fbcb0042b58e5a5572076c1c109ca03b20e1c1c307aa1fcc074874123f62112077c58307be03bca8d88b3121d0a5e397950884cb1cbc1aa830a81c30384a37423b917e) (q (ReplayFast.packedGroup 6 0x1ddc4a587271dd224dc434886e95b30bac1ba8947023e03a449c85f302c2110421d843f0f061f9c692894b078e423c8cf87850e5a3bec051893c90db0dd44a380e912720584ac887fd12910dd607489391006058208fc0e91272058408f8803128d047e074893902c2047c4038940823f03a449c811f2b22244c2b2893d002a030c21d935d126a09260518ef8823f05842488485087610fc00a89490aee1fe44a382b526ba1cb4078c0c10a2d03a608f80e903ae005424881d1022a0dd40789127159103c608f80e90be605840eb848500ba0b0c249843b09162cfc35d82911ca903a607482490be6058421d8ad9167d03a608f80f103a607241ba81ad10da18b42f9816115a61edc0af856d23ae2c2450289af1246256c07489ea961310ec40089b5124e2c244f840e981960d0c05180e88493047c1ba85f314aa0d6c24280f103a60584248843b002a0924a828c430ade031469289b7140e24a44f98b0989d2028c77b424986ea4804436825116a503c608f85f302c2124c21d848b002a092459f945916ae0b8c1a780f101864de492f8b090ee2310c5694b0982c217cc21d8b3f16ae0d3c5844b5782c217cc21d8b3f0492047c1ba80150182031c5aa83590e661ecc3b88b0986ea2d1c584842a8493124412483750be612143db8571164b1ccc21d843f0a2d2c262458d0c95b30dd42458b4706b63434215424986ea047c43685f302c21244242843b002e0044569874706b6017456c8b3f2b8253345a383390856092414a9164850b1244396828495b31244242843b0aea02f44a483778ff625021bac11f083610ec008848b0d4a2c2456c811f002a454c24980172b3e2b6408f86a5083621b42f9816108760dd44c987fb164a262a1bad5c3079610ec1bb8b570dba1a4c6d08ee512920dd40934b578876005c67490251b7e497c1388ff70bf60852584c1c916112d560b080150182031c0ec82b515a52d4e00b835b2c212aa600b87311551047e0b085f308762cfc249811f002e4a625a8c3bd22c12d3e00880449693005c94d4b478926122c5a0c3e32ae52cfe59f86db0d86421a59fd0850d9e428a59ec68f13192cee242805c823f124c00b811f0df610c208fc42f02c20d6c1ac834f15ba1a94249843b002e005413583b106ea047a59cc993166f1fd44c84ac588760044024846d14c22b1259ac58d10f12c961618e54962b0b4c133486d82c217cc21d886d0daa1b6c841486da13a1b8484247c3962a21b205ec7c301792c7621d8011087a5732161c01109160b0a56cc493002e1c061d7826a874f032c1d3411f8182047c56c45f38be60b3c3804b118fd22832585c9b50fd226e2188c9f10fd227d211fd55d0cbe012a11cc23f062208e2577d1a303ee07e44d847e193b2058421f843d1576194c3fd87e313aa27444ed845915e6273a380c7e10e0125c64e5865f157524565858a19100a281a380c43b203d19f640389728be72b842f987290e8e2c442498485088210ec21f848b002a45149ae91ff063a0d7c48a867d20b625ac286851112da25c4062838301463bc22f9c5f30926121434f45f38e0205845608aef0be6124c2208017087e2c6e8cf826a96232b843808aef02c2124c242843f12de2c4456087490ee21a7c7c991e2809f1ccc027450d8e8e124c242844109161ddc82d850c961b0d7c8a243f987f20fec7bf470195c22c341ab87e10926005c3808b19ab3e10aa588c493090a198434f4b0d962225f45868161162f1fa4589d52912f12c465888b0d0fc21d241f3842b1f2619f2588c01124f12c360b0897b0926121434d87f50ff625e48f98972960b2c144bd47f78fee2742585c7f90ffe2812577caef08764232584c06f1ca92c1e249801704cd2c163fa897895f70c848bf4af9888210f44ea91e712dd2bde220843d1416479c4ba4af38b0e14a2578ca130c82282a52dc4930882122c21e8a5a95df05843168aef08762b8466e8af095df124c245945915dd2bc67d18485091619f4ab14adf8e921dc492f4ac78e56182a3f0c03d090a05845638adf1f462bbc3f0848b2ac52bbe21d8ce50d9233b2576c017236e2bae8dc820e95d3284c3f48a1695cf267c3fa89a095cb1214220843b087e56cc305937095bf10f456387e1007a122c249945915c22b9456f8a6895cb121499a4ae1892612143504adf89261214220848b20b61dc48e747e1958e0584249843b09162b7c67287e128b233b23f0c43b087a335c3a48747066e1d2c248848b002a184c5098a170fc21fb43df8a1513aa338c20d83b3077e32fc91c4adf807a1bc256ec3b315912b1e0b084930876122c5638cdb28b21b3c6764adb892612441ad8b9d08592b4e5698a050fea281a563c493090a2b1c3504ad992921fd44a34ad7892200540e38f6495a71fec4008a1895a327743fd89e4958f00f45634acf935e1fcc4dc4acb932a1fa44c84ac7958e2b26249801704d52b0656087f11006286a4d1c7e913452b1e242843f0eee478caeb4ac38fe21ff450e4ac193b61fa44eb4abb957627643fa89d69577200c3fe8a189573200c5024ab5a90601ba559d45d131d24061ab890095634f6c9c181b126252abe0088046955b124424592030b3d2aae31b863b12f12a8e113862a82c31a940b08aa715452aa639a8212954f2a9c0f78003208e02240438d88954f01ec03f8d889547) (ReplayFast.packedGroup 6 0x1cec28c40e9935e02944f5409f91ee26ac04f892080c705840b581291586047c08e8063025206e428b84ff01d217cc0b0843b13b2269c84787851df6027c052891f056a2732163c23f118d04a616380630e5206e43a3811f023a12442428441087610fc00a925b00ba0c7492f879b0eee04641d081271b6204a46b443a19de23b040968d56858f1ffc03141b989fe018c08f811d002a06e20b5c4ff00c6047c08e801502d606e606382b5018105ae07482c70372269c4ec8063023e04742f98161088210ec21f85171a4a0f1c8cf872d139a155c0b542c780c6047c08e85f309221214394877115be1ec418e925a8373018c08f811d0be61244242843b03720ad42bb83a1023e047427f801500c606e415a80c7090a12442bb843b136e27cc0528efb0aa6281c41782c6837306e408f811d00c613fc00a80c10a2e17cc21d83a18742423a28bc491090a10ec21f85770e5a145a1d0c11f074213fc08e80e908760f3482b41b9823e047427f8015018203a4242843b125226dc0dc809f07323bc476683c710f231e485e82c68ae31ff458d44ffa6ba018a099d22f0345018e56480e902c2018c56040bd89fe236a031c0e902c2110421f919f10f21c3c031891513ae1fdc4ec4063823e04742f98491090a10ec00a87250e66031c2b887b700c602f463c81328e1f10fc220919f0efa047c08e85f3090a10ec00a882f224e2b641db94850f5a1c3a436cabb02c120be248801502322cd408a47f98e6610ec21f85108f67124400a9422858f10ec08e8485058d1c9639a8777076e1eca387c0c7058f017405e416b814a3bea08fc0e902c2047c163870f02d62aec2b587250fdb201c502472582c2200c3874695802e08520b5c6950e1e0b1c08f85f302c205ac2b58a55047f201c3f88a0882d705ac387811f047e058234ac70f02c2047c392816b047f1ff411f44eb802e2bac10a416b858e047c27586952a0a05ac132469589d61c3c163811f0be6058434a8ad90ad61cd48e684fe8d2b124c00b886c89d717cc21d88eb09d620bc84787ed14321a544c847ed89d623ac2ee882f023e0b1c0b0870f122a159c39e80e9088210fc3fc87ed136e28748cf89c707060f1421d8feb03fa264a417c4eb0e1e0b1c08f81610ad620164038ab88fe707f44c8467d91ce21c4887898a89ff13fc50487ed140913fe40287f3143513ae27584ff023e0b1c2b5870f02c22c3433e47258e8e0b1c220843f0f360c748a244ff89d6047c163856b11d6177438785f302c210ec27f8aef195513fe3948747088210ec21f879b24be29543bb8acf03f63fac1c189c10fe62722275c8eb12e226dc392870f058e153408f8161167e159c4f98ac315e627f427584ff115e20bc8878992967f058458dc807140d2bb611a86bc92e32d4c38748eb8e1e0b1c08f80e90be605844b88abb049223aa4b8c441087615ac4b8963b1402201450649718492201c50048eb8ffa283a3c3c01125d51c3e07485f302c2110421d870f0f0e1834124873115751e1e07489d30e1e0b1c08f80e90be6058421d843d0f0e276455d868f20f63fdc5af80e902c22d748be47878926110400b843f0ad627443f7880113b6275c3948b1a8e1f047c00b870f0f0e23ac1e082148f0f03a438789d30be610ec3c389d916b6423a475c0e90e1e274c4ec85f302c210ec21e8abb0ff61f8c34789d113b641ec57989cf11d64d744b848eb802e545a3c3c2c7023e03a42f981610ad627443f7880113b629544eb470f858e047c07485f302c21c3c3c3856b0e621ecc4e88771118f1fbc4ed478781d217cc0b089d90876423c3c390548e1f047c07484930e1e231c1da88ea918f058400b820f23722aea387c493077223aa163c11f058e124c074870f167e2762387c0e90be6058421d8aed118e10cc4e9870f0f0a423a463c43b02c217cc5768b5916ae03a4463824913a62d745afc96f03f2260a5aec65b0cca27544e587fb0fc611644e889db15e6273a5adc69513052bb60b0878301d22aec0b085f316ae1e0c07487fb0fc627444ed8af3139e4d74074801712e22bb410a497182c2005c5ad8971139619941094b5b802e1f8422c82130cb62752163cb53058d2d667fb87851fe92d5e21d843d20f61e1483b4af3887e10f45794b538ffa0582463c1610f06231a163c493058e047c59fc5f30f6e2c2600b83b904d50b1e1638ad982c2231e0748aba90df110421d81f703f226dc50787390c190fe646786c3118d0d7e39685108493110421d8ad8847f17cc220843b002209248dc872b047e1812124c43b002e0054507935d136e084c1af8869140e310c4f983f91252031412443f9a2ea2794392833d03e6058421d843f087a07548b682510cb6523c1fc8a1513fa08ec22c86dd203521a64038160858f1ffc2f9843b002e264c434886f141e085410891b704a20b1c348902490df005c8dc935d041d21a608f85f3088210ec437886915b31cac306486f8926005ca82886d876a09aa434c7ff141e264c2f9843b136e07f43488ff68fff17cc24980170e524ff43d84375888210ec302860d0cc256ca08fc0e90be6058449c811f06ea251c43487ff0fe625244a587290ee21ec2434c375128e21a49ae893490d325041ba8947023e03a449c85f3087610fc00a82eb067a21b448980c115b225243db8729070214643d89417127a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5102142cabf250d09962ea8a828477453ca6741299efa484208fc441087a517a075c161023e03ac569410383f62842075c1610fea03ac0b082cd023e04a41f38103050a2b9c11d843106420d5c1328441087a18b45558627142508ee24984850d42121402f823b08da018c0088285091601c462a811f02c22b9c166812901d6124c220843d06b618b436a86c91a8e37d403486b912c2189c2c68333080d0d6e11d846d00c60044142848b00e2047c0b08103063a1a4c59c4285823e05841668129047611b4075810300c612142208011091610f488c8a13050a0b4c5708aab166e017c349831d245e2ad219dc01109160d6497a431d820a2ada142c11f01d60584166812907ce040c218834f136a1c8421e84412232284c1ab8b05043a2aac19d842f070247b40fb8b388477047c0758103059a0584008812907ce08ec218835706b2012a132c11f01d60584166812907ce040c218834f136a0d5c582833b085e0e0442f8b388477047c1ca89e300c605842498485087a2bb44bc8b370d421a4c12e913e82531fd450d411f823e03c4075835b0e8e040c1668063088210f40948adb085a0c9c19683e707c22d1c92f935d1372272431587130e560e3c0dc9175047504a6075835b02060b342498017070204a454291750cb2197c9ae87610e261bdc11d83e707264a642f4424995de25d44b581fd12cd08ee4be8a17142226e4347833f03f608ea094c11f01e203ac1668063025247cc0dc4129820603ac1ad83930d7a0044023825d22d9047e0b082cd07f2047c21f84410e5a467c564411f82c2047c568810301d60d6c16683f90e8e0f9c216803d0de2124424280170ade04a412491b9298e13ac3958491088210fc00a919f145a046459d826906ed04a603181610ff604a44f5411f820603ac1ad8161059a0fe41c9803d07ce1d1c2498491087e122c21e811f0eca523c3b086590dee176c3eb85970d72034c50f411f81d60d6c621810302c20b341fc83e7085a005c00a811f050a46dc1dd86650cbe030c1088264850b1fec4d7411f85d6040c075835b02c20b341fc874707ce10b401e86f10922121400a856f018a1fec4f589230146047c3c2851709d6092477181fd1401047e78d868f0daa280432f8f1881d705ac0b0828510da05ac08f89a70e42058407589cb150a45d432f862d0cb225bc4e989d5067e07ec10e868f0b9e179c36888d081d705ac16689db15e6273c07889cd00c611144e991b90e561f844b7955d067e03ac48f431383063ca208fd35d10d9044e21d843f017e159c08f410382d605840818113050b1fec4e84113859a05ac08189db063a03c457989cd139e1c7c08981d5123e0a142df935d134e0d0405184ec850b07540788015153203c44e681d5123e1c7c0d6816126ba269c1a083130146211c78788710f123ba2089c10302d60c7407889cd00c6124424280110916005449c85770aae044c9ae955d22da073c4d380c70e5618b4037805d014a274c7058d5d088a01e40828eec822724e44e68015123e030c0508f0e82070c741668491090a00541ad811301e2075c0ec82c30aee030c142841b074e32d408143a7890a017407884910aee0b349ae89f5129626e42ab80a50ae9040e20d840b0702075c00a80f103b20744161835b0e8e004457980e3067208641ec83a726ba040a1d3c1ad26ba0e9a1ecc493002e513c9da43a792a624744d283a7126d040e00a80c3092204541ec8951123624d44d58103014223f21ecc2e1002a030c242805d0ae2027c2ba85571242255c4f48341019623fc1ec84fe8aeb4e746ae457185c224f44968913127e0f641a080cb149e13fe3a29136850b075c00a81d90186121402e849103a204543a380110d5e252c1f3920115e6038c01e934a82270c741668491087e122c21e8285065e0c9c1f383e507c2044c2058a09139225942cd872f0a6226e44ff838f25ed0a1627f831d06b610ac2498491090a005c13583b10aea0a1228bc7fb13150a1618e935d092612143508161063a13ac5aa8249050a1fec4a080e91402317c3478f1a89ff058416683f9081e0c741ad8b49283e17a21fcc7fb14110f1e3578930863b0c741cac7f502c10c76166816b0926005c4eb8a1b07ce0c741a783950e0210aa1cac16b13ae05841e3816b13ae106c1668a1b02c210ec4a38b3b15a607444178961224e271408183951ace2b843c743c783ae2b4a18ec9b502d6275c0b083c715a50b360b082cd06390f1e0d681d103b2075c4b08927074e251a089c49309220cc41f08112874310ec21f88c286bf10ecb05435590c62da218ec7e90fc62862166c06302c2005c166831d01e20d7c9ae83a10eca47cc507844506aa27921d0c7e302c10d568ba865904260d521afc7e313e50d563de848b09261ad40b087e3141e26dc4bd8a1503f61aa4806431d8fc61fbc50342cd82d605843f189d882d705840b587bd158505ae1fa816115762d4c50e8161088210fc21e816b23721cac329897b233e28542b88345059a08744e387430c762bccaae82e107a227f449480cd271505ae5a9806302c2283c2b880f113e61c8c22289e5150a45d4316865912f64d7450a8345059a08744db85cf03f608dc2f383f910b903c621d843f002a0ad43968c4302d60d5407841b993ce284422289f482d710ec21f856706bd04a62228a00823f) (ReplayFast.packedGroup 6 0xcc87a8e60862b1d1c3a4881c82d72bc431786371419058e32c8653160e088c0198493090a110421d8011091610f40b186b50c4e18e432b89e50d36283c273816b22663f820b1c03302c62794273903082c710f42208b0722322854019803d0916124c32994590d4e12141af86630cca1a6c5078a1902c61f7c18a89d91022281c274831d20710c561a494d311ca233ca0c8315121e06fc0d989291156258a0b1c3f102c22b4c57981628c73110421e863882c7088c008801502c624041ab81d903a24682329cb070066124c2428441087a445c50a86530d5228741f894b50cbe1a6c87a465f8cb2122c0088033160e110421e9117142a194c3548a1d07e252d40378749087604cc50c86370cbe2794331847c8cbf10ec01e8011087a11b4a7b902e8ca72c1c220843d222e285401986530266286431b865920a2198c4f284e72075194e32986598592264a329cb07088210f488b8a15141e18bc24984850d3600cc21d902720a641442f282571fd119360348e6282671984099464989ce13a44ee464780fa01e46bd46439b4a01dc7c045e9888210f4551458d8e9210ec0088015087a11f42f4928b008616342c380e28c77089c31cc65d0c4d17ce03f8e5a8bd310ec21e88230cca11f22eac6a51a3514b6248843f091610f4294852d01be166a1a6c0a3069916f61a1948d294506360c6897e8b0710fc21e80df0a6115fe15583df87d2564a19dc33b037e07044e8433b923e071449142cd940a26bc4a0868d013a09a20b5d01d0bca40e20b1c16b01d62762099c493090a110421d872b059900ce0198163087a110431691e7049e08d4099835f067504ce31686390c9a190c509813315ed0cee31689e10c6e18bc4f1813313bd058e019825d02c50c6e27393e282c7058c24984850d36017c18d831d863a2cf44c9431d8d261a44507431b9bde000c21e90bf087642747de90dc85c32c0c5ba8e8f010a35120b1c03305c2124c242843b0d42058a170c25d0065058e127843280672d3c01980eb05ba109c20e831b163a18b43ef84910916480c0b187471032203c2ca803d0676101c1708a0913ee256c1ef85832a36418c485886101d6206420e82ad047207cca8289af074a262a170c2e10639101e0698646863b25644b284e90afa4312170c1b509d23ec42c0857f13fd058e16e803301d62c74170881b0e9200f419d842708460c6c31680110b7a28142748407063a267c2ea8a2b12c255140698049013a00d432a89b502c628322eac99f09d200f42138493002e004424586b9142608cc35591831f6e034c0da8960863b00cc07582dd084e2c743168493090a110421e911900be1a8418e8990880f0c6c10d821d080e267a2dec2ad00662c7431680eb06360b8440d82dd0e9200f419d84270bd2086410d821d2306034c203894f133a06d42748fac880f00cc07582dd084e2c743168493090a110421e911900be1a844c7831d8cda2b14349846d06390b860198b1d05ba000c21d80eb084e18b4008804908da29842088423083a124c24282e12a8a034c0d08407278616f456283350f761e2c350831c85c300cc58e82dd000610ec07584270c5a0044024846d14c220441568493090a122c3528ac50d420c742ea86930d1e1b14170898c8bd30d2c48245e78d56285a2eac62d01d61f7c349868f129a26544c683df0ed2195455944bf83e61a1c30643d78e8e27c218dc31b05b90dae6be835580fe34fa18dc011009211b458e8003006603ac316842715c21a94562831d0d26259a170d293181d06a6a6081a883f3420403d8e768267110421d8ac6806704cc0198a0f12f6124c242843b0022122c4c9805f0d4607e435e846d0d223fdc6cc914318a904ce9138033806628642498485088210ec3958133059b1a843024133826600cc50c80110cbe44ca099c03314321cac220843b0022182c32f8048806725ec32780330fbe12fc1a582ad0926121422089930d420c6c099829b0e2628fa099c03312f6121424986a113260c6c32787df06960ab4ad9813313e61c6451f413380220e849644033897e25ec1a5874f055a110421f8011087a05840b582cd007a276450e874907ce0b8488c8ad315c2264c50a864f043a0c6c019885d10ca21fc47883552b661ce49978711233e25244178767138e0e441b5896303a21634099948286ab124c220829b0e261d5a18dc1f310dd0b864d082cd143a4dcc9da89c707ae0b840b589d907ce1f6c4bd821b02c20d2c39f874f15a6520c2c3864f12c627f40678355063512fe2498017097e17549b982cd143a4ed413645d592f612fc4d0821b141e19242ea44bf92f6283c324874f055a110421e84bf0fbe54f447688df0bce086410e8a150c561a9c37486911325179e507897b0e9e192425f85d58fbe54f4476886306960ab411e44bf941e25ec2208017087a0b3450e91190cd2264c10884be8b9f3c2476d42038042080a24ac495241d036606c8c4886b7050c1ad42c78b420b1a1bac72b06e915d633d94288ae30d7438a455782ca21aa122c749048914e625c86a28a2f0edca6f44ff873e2d9a276c7f11831081640b820489d717f480b43f98e52299201dc4d500750f661f3919a81d71e0c07543a785c632120cfd5dd033d0e5602985388727128c79a403f807e50d21c7c01b2731080e13d820286ef128ca1c435b8952)) (q (ReplayFast.packedGroup 6 0x27044ce83db2a6e445a2f3c16304461c6401982cf007a0e2418a84cf0696193c3988735140226bc2eac1fb147d133e3f4880114110c5638c864f046a20341ec8adf02c21cc439a8aa9100228044d781fb20121acc18a42238712058c167803d046a00cc50284e904460f6456f87310e6a2aa43e18a0d136a07ec8048fe10d660b5a111c389140a13a40b182cf007a08d40198441087e286c3f7816104461d2c2c6862d099e0c748ac866e8b1b110421e81330c45133e0b182cf007a0e245028a1b0fde0584019823509d2088c3a58441087e18b432a8a0d063a1c4439a8aa9136a07ec7fe431d888210f43b3877707ba27144cf83db28b5088e50d843b007a00cc249848509161ad40c68a130d5240ec68290df210e1a0c33690e308da034402f8dd882c7124c220848b087a058c3ef8223063a133c16986b904ba479a267cb4706ae00cc249801716310c763ef803307b20c742c684cf1345163624980172b3e2eb2267c283160d0c762498017162a0c7222cc6ad0bcd0c760198493002e567c18e4389aa5200ca18ec5e900660f641ab80110916235c215807107ca54a45098a1b133e258435482bd0c990c1e008925284972b74019422382c6088c4b9803310022c4a111c033044625f41f381630fbe1d24220843f002201140ec94910b9a00f43cd422382c62c5c01941638066058440b8163049625cc31684e9101a25f4249848b04461ad44bb86a92195088e0b0881712e620544bc875111da237c274880d12fa110421e8223055a1bac35386ad222e25a2111c161102e25cc274880d12fa110421e8307222e25a411186ad20750c1e0b0881712e620544bc875111da237c27486a7063a1baa125c03302c2205c220843f06ae0974125874b044e17a432e8b470c920c1c214834d807a1e52183c35709f610ec008848b060e01bc99c81cd0392133c66c8c5d19050c1e03986a51975092e125803302c2205440b84fb090a0044245801504ae54b41c4806f27d6061c0e681c90b06031402e8c5d060e24d44a38913127e1c6c1a6438982c2092c2098033101a122c24986b504ba005ca5a8266849700cc0b0880d0916124c35a825d0712092cac08b0687130d5c0198493002e00442458cc72b3e10a2193ca01140a26bc38b85bc82c700cc0b08817102a2034242844108760044245843d0266188c0b18427064e0b4c02f807105c2093c0b58fa315010c9e21e84410266188c4be8973031a25dc35484e921bd058e0198161102a2034193841f087a1104099862302c2058c0b5838908b240dc9eb90dc88b34f34984904e871300cc343838914be1a0a1c4ccc519fa021c8c08c4082c700cc220843b0e6218140b1860b0f220e243418459097b51ec62d8c2d00f632f222cc493002e122ca189322864f10f42208033101a04cc3118815087610fc22c818d02d60d5c398860502c6182c3c887a508a252f4193842888b300cc008848b19be331c87a87a5085249641e3c357169d08f680f90430bca3f8a114c34b043a18fc114823c81d740dc8148613207500ce0758033078e2b8482143c78d0e00cc87a803301d617521afc9cd037624f21aec921037e273218aca051a022672075c0eb06290c761648966862b0b241678966859b26d40fb8990854f1954024429b83b244ea12fc01f054d08967ef8f311fca4f3c76e4223859e0af44b4418d955625dc3278a1282c7110421d91810c0904ce24980110916005421e822f117a1ad208fc2cf05a225ba075cb0704460f8c1ab811f03e618e41af816301d600cc242805f063a04cc0c6881b044a03ac3ef8493091610f4349825f0c5a1b6436b86c114d240ea112c0eb092200541c084290d26075c0ec81d10b86030408a83c6831b0c741f181f301d61214220843f087a4464408822507021e2c21486931316263c4c8818d09d218dc8cf91270bf61cdc45390d0844b03ac3ef82250d26097e4bf81a713210896349898f0c6e2642111c11f03e618e41af816301d62c1c220843d063a04cc40e91190d2603ac3ef897f131e26443178637034d047e166811f0c720d7c3438163160e088c0198493088210ec008848b0d4a0c7414d81330866198c37a825f008e22ac037822507c644c421442258882124c18e829b0dea03ac40e822507e244c2112c3350c5e518c13e8224859b0d7c343844108761bf4306831c823f00f418a8b070d4a058c075841f044600cc1ab8261023e18b41f183810c720d7c34387df09261244242844108760044245801506ba183432b86630e6e1bd402394f701ba4a2c07995810d6a20442b784bd002e004400a817104d20b3437c892d036a4d6a1aec31d06bd047e0b180eb160e088c01984930022122c3a3811f101e199435a9581007a037218ac35f062a04cc18e4315807a058c07588230c720d7c5838223006600441ae8315063a0f34130866326e90d7621d8011087a11641ae825f29dd0c561918b0702c603ac40e83f1062a0d7c343843b063a4a2c2194459960e058c075881d087a110488c835f0c72088c019843f04c2194c8cf83cd0b1a2abc9018693131e26144c484e708b2429a329c639078916360b180eb104618e4331858d0ace1cf231cc35f0926110418e820d0e720a6a2c6c16301d62c1c40e882307e216342e3462f93060e6c4bf426fa0ce2c041378b3286bf121424986a100be) (ReplayFast.packedGroup 6 0x1214065805d037a24c4274905f0382072414081f683830344065893d01f2109c0198817101a1244008848b087a07040da8913125a0816ac685952286101a0fbcc9b0d063ed20dec491090a122c00a81bd039213a482f8c7119363aec47c95ea839313a46bd40f981f205840e483890fde1fa450241c981f200f401981c90e662b7c0b08a09100254a450d41c981f200f40b080d1006627ac3f7880113ea27c40c6c72915bd03e601e8485019601740688033088210fc008801501f2058c4fa893d0e920f9c1ec9401105e063491780c71356072420d82388393565435789bd0b7e0e3419a41638066013e21d843f009d03e63de803d02c21214065805d01a200cc2488441087e00543f480f9077a0ecc20d811902c61e6c0e483692b2224f40628268839310ec21f81c882c71fa43de848500ba124c245874b0e8e5164574894715961aa402b8c4681f300cc0b180f90f6d0726342831082c70344019856503ed03e601e80d10066124c2428441091603e42b283d720b503e601e84850196017406880330922005407c89f1127a564428680c302321aba07cc7f90065032e019843b087e00541df80cb044600f40b1856b040a03e435282cd265e524434280c482c7088c01e81c9019600cc1df80d1002227ac2b681630f6e1a9416691d50859088e0e4803301a210ec21f8817044627aa0e4c0cb00660efc0e48237058610bc406892b132a070416482f589d23e02161c03d05860bd411b81c9019600cc4068683125607042748c9a85eb00cc06586a5007a0b0c16681c9077e0f1c21642cd877e124c24884850882122c19883e107ca416cad642c3846e00cc1df80d1059a0b0c20883e70f6e15b44fa42cd83920f1a161c237019600cc1df80d1087610fc216880d044627d211bc033087610fc11180d1019600cc249801709d208dc085826a8393032c01983bf01a2501c0b189ab058627d416687df102a27c427494a3046e23948fd81c8859b124c00b86fb29210b0e406949482c702ec0b142378f7a1684248848b12ae166c0da85811f61072608589bd2a1e15ec2be858313d1032e242805f0195058e3998162819700cc0eb80d1019627ac2b6803301a21fe44f540cb83ae122c00881c900de00cc0688491087610fc06587bd0b36088c10cc95709d21fbc2c081611ba63a3421380792069032e068803301960b8ca81873515be27d2065c0330392074c0d680d104321f7c40688151372032c2648a1a84471ccc2b685108433058401980d1100213a4a948cf513e2286c3998ade819727d44b2892b0e66058c0658341237507dea9489f082c710ec21f856d0a31040e079803481d303a44a040d1806654a406840f980660efc0eb856b0d4a05e2068c0d10c5a058c1678033044600f408180f903ee26d41148219124d08a611b82f48433122c00881630066088c40b80d10c5a0b3c01e810301f207dc4da822900de0cfc10c823509f612442208017087e00540ec829b2922452c35283bf041e14bc4a380c704731e6c1344229867e0b3c114823790ea218c11c42298e4e0bc417a83812a5e249a10cc441087a0cb41e783e3168e0f941f3899f0c56258410d845900d256f411b41f782c600cc111823509f600440c6832f006a01120c6d1d7102e00549978b5103b2030a07cc03302c6088c1678817007a0344316810302c213ec1a587190fd206340fb873523ae0d3c56f8c8d220a268c10c821d07c62ba49978b510e9603e20fbc81713720f9ca00912d109a15ec114418d8066088c40b81610fd2058c167803d01a218b4081823509261214220843d031a1cc433481f70d3e0814583911912960e8c47041f78c5a205c11a899507ce0f64a00884d0d6615ec38c9415191a4414472899b0632467428f418d902e05843f48719007a040c56f899515be1fa4220843f220a238410e838b15d227243a587770e21040e40b816103e654b416681030e622b7c58581f7159503460b180330446205c01e8161046a0fe409980d103e654b40c68731020626d40fd8a0c820707cca96881702c20d2c3f4810307ce5004896884d0af608a40fd895d290227e2114c951290226b2081c103161506360f9844108762b7c3058b0b03f62c4450840d18066058c11a82cf0446205c01e83f90266058411480d08267110421f818d0f861d2c2c687312351034601988170f0e0fe401e8161090a40245548adf143604cc2c68ae90d52414402f8df100662b7c0998d27102e018c008848b01a204148818cc705862d445724229859e08d4327871920122aa456f858d15d20874882422382c60b3c019803d0712088c327834b0e320c542678a3f0066058c167843b007a0e241118315097e16342678719088207cca969597059e08a450581fb136512fe0b182230e3200cc167843b007a0e2418a84cf0ee623b446f864f088212fc27486ed0d0e179c0f9963b071200cc0b182230c9e0b3c01e8315099e1c6425f84e9046a0d2c9f186a7088210f4334862b0432472a2f3c2cf0c9e1c6454644bf82c6088c38c8033059e10ec01e8389062a133c3b988ed11be218c47291fb0696193c11a84411412179c311862f0c72280c10e86a9046e12fc3744639888210fc21e874b1466445c3888649133a1d9c1ee462f8926122c35386b50dd619543244623888210fc21e93ed0cd21c443b387771446))) (q (q (ReplayFast.packedGroup 6 0xcc2498441002e10fc01e87950d06022c39a80dc81170b4421f809f01460584a7a8033088200f43ca90170d06022c0d680a1002e1d5408c872906ea291c10a813113010466168843f013e0584a7a8033088200f43ca90170eaa1a0c00b882115be1cc410a80f90262263408c83d3121d04c61cb826f0d2226c208cc9810216253207cc9b5072e2642076c719135503a61ea83d11391033606680330926005c06eca4704d5033604f89830066005c39887350f421e744e989a7042a09bc6cf8b0103fa09dc6c540a3813e028c05ec805037a2742051c033013e02f43948441087e00f438887771591022e051808b013e00cc01e8adf014b0b1c11f89d08117028404580dd0065022e0518033088210fc04582e50199022e01e809f02c253d405080a3011602940ba81010066124c2208017087e2b7c388876704da027c220843d01f2276c4dd83db06da220448487c101a31a9c35480bfa22e2752052c09f0066110421f89d1140a1d1c168803d202e1c443bb89c1070a262a045c0a1006603440b080a51932037404580bf131503762498b08817f028405180d102c2029464c803315be03a4220843f011602fc4c080cd8eee114438840bf932a0f540bc809d02ea04041a4803309220d943b795ad01ba2204a098755280e02fc48b8987281a521c06688e5131247ec2c1857b0e8103761a4890911ce521c06e89c907aa1d042bd857d0b0626fa06ec88d12120f442008405070614b407680dd2a1d03b64dc80bf13e903a60198161013e03a44c1808b811632546ba90170d060a047c3408b8116309c6bb868304ee0ada074c09f0066110421f8795130632540458c2681a31d3c40081b6814b00cc050809f0fbe02940e281b512aa042c56440a58066027c19d940713a226bc0d994a312b623c408588911382224c162898a8147028404f80330e261cc439487350146034405287df0f4205e404e80e9038a28044d7832703fa262a074c9d3134e16f40fe898281a3027c4eb81c5140902960b080a3014a16cc81e80831bb9029601987350e62027c21d801713a228041fd83fd202e1eac10a823c814700cc39480a3014a027c0b080d110062742068c80102c1029604f81610fda275a051c0a1014600cc3ce87a10e6a1cc404f8017134e08544bf82c5160235d2051c43b1f3200cc3d081790f3a1cd43948731013e005c05289d7141a028c10a8991058a3daa052c09d00661e743ef87310e26027ca5185bd0686239c43882f3014626341cb89d2814717947e040a1813e00cc21d8015014a0cec0f180a10fbe034438987330f421cc4394873526f21e7409a8913127a250c4a3893501463b3476c85e50b790346074809f014a0cec0f18c9900662b7c05087df0922110421f801501a224e4489894b02621e543418711148e1d9c08c8f290a5a0d1c4a584910876122c2ca893f019a15f40e190631f3a03b45488fc682631244245874d246a32842be893e81a3028404f80a50676078c64c803301a231b464f81a50f663ca2068c441087e1e5406840e98142027c052833b03c632640198441087e25040988c6d01a306bc38840a1813e029419d81e3193200cc0b080a113a2034456f823e81a300cc39481b681430584403809f014a078c19d80330ff2247c49c8015018627342a980a11da9029604f8033002a034407487330f421ca439a8161018e06dc4038939139a02944d340e981a2027c01980e913a225040dd813102c247fc0dbc09f15722742098c09f13a20e040198441087610fc3ef87a5007a1e5456f874b0e8e28245018a0507aa0d24200888f11d204c450086050c5a1d62098c7170c621d4a074c0d10066110421f813101d2027c0b081b7037b20044eb41b7a3fe00ca098c13110d102f63a38749017904c60688033088210fc074c7a5007a1e54248848b246a027c22881df097a061c19883371fb206aa068c0d1002a00cc248935f2b82027c220843f01d21cd48e094f50e2103a601987f9002a027c21d80c701d224e449e8bd1058a24c2074c0330ff200540638491022a027c09a818701d206dc09889cd014b154c0528f0e836f26ac2a98f0f20c204fc6ee41318732405c1628a21014a261a074c015018e27444d780e90732380c49d901681f3071416882f481bb0b144c4857d1329034604f80330876034402180dd01ee1fe4357893d127224bc1658bd081bb0344021809f1ac624e44a0892f059607147c140d1813e005c008848b002a03446b1893912821be422881c509ca32647c082b90c8e24cc06e8e3281a300cc21d80170022005407b87f90d5e24f44a086f909ca032eb34907e813f124c00b86fb049603e40198011013e205c14d91d50855027e07c80110e0603e424280cb00ba03440198011091606dc4f5893d18ba04c44fa84e920be027c0e68aad00de086204fc0150186475c04f83a9028a3562098c0cb036e3174068893d01f200cc008880d280210ac93d93eb0316070409841b7836e06f418341c1802a4a420dec033019610ec0088015087a03dc06080452a5a095c23e41b7964a00ca0d7c491002a1ddc3c981191ac503e601980f9102e00f420e8427101a1214065805d01a21244008848b087a06f44a089eb13161ccc02b81c1036e06bc491820512b50706220843f1aee309c1c887110eee27020dec03301f2205c01e841d084e) (ReplayFast.packedGroup 6 0x5c398803d0d061c44306877703e628fc4b640178fbe4ee4473887101a602fc06880a1002a00cc409809f090a10ec00b82130cde11b402f82dd0492069ca5d8fdf1b160e5c1cc95d9126215ac7f240d3817e034405087df0bd2197432b86a70692034c38d93b927c6239c273887113be443c4c240d3936226a438b831a81a30b4405040bf81420b4400a8033101602843a58735088210fc17187110eee03a41a487df017e239447891fb112210143a58735088210fc17187110eee03a43b3843d037606fc0d980d1280e24ac51187c128a22462068c7671296244c4968a2306a6034c8a48932819b044c1d08912818b027c019835f280e0d7205fc0330e961cd4220843f05c61c443c980a106921f7c21d801129a61d4c38c917913da195432b8048814b028c0508349002a00cc40587df142e0b441ea80a5136602fc202888f11d21d4c38c804f13dd02f605180a106920054019880b0fbe163450b82d107aa02944d98735017a23c44488405017f06ec0df8945280e249205ec7df088210eca69875314161c6430289ef0f461fe2052c34927722af44788399070622444a289c3080a042c0d9895e8147028400a80331016110421d862d0c82193c2c68af712ee1cc4302860b05a208343d2898f049e26cc1cb9016814300540198813013e275c050862d0c6e193c57c40a1813e1f7c01980151016276c050881313ae02f4220843f017e1c443bb89bb014a242c47487930ea2028a05fc09f002a00cc40989d70fbe1ccc3988735139a274c4d38a5311da22fc05f89d5130607f489240bf8fbe027c00a80331026275c39a89a70e62274c1a186410e2602fc08f85d512dd02fe01980151016163404f87df13b6204c4eb8735134e1cc44e983430c821ccc4e68713014202f4341843f08821e54242843b0bd2197435389cb09ce111402f898320b24f8a05ec2e305ca269c4dd83430e36029448588e90ee61d4c316863715f102963b783db088210f451187c101a22662051c7f91399028604f80150066202c4ed874b13aa1aa4245849328b2345200ac033002a028c0b087930f3e027c220843f29ea00f43884015890a017c00a408b8732100a00ac08b055a027c0198491088210fc01e80a502c253d40508795002a49843b38777017a02fc4e88a091382256c07480cd036626bc062838701ba250205fc4e9017d0376ad6940703c102fe248803d014a05840508015017a122c2cd808b0876037205ec03301160ab401e80a502c2027c050843f088253d43ca801524c21ddc3b388210e5210f405e80e713b626ec27483db031a18b41ee890d28ba266435380be81bb169c06e418d93b6110421d858d0c0a2754a3689d2826326e408cc441087a288c3e089970d4e1aa488b89b281cf022c00a803d014a058404f80a1087e00cc22094f50f2a49843b38777017a0714045803d014a058404f8015087e00cc22094f50f2a028493087670eee02f4274843b01bb432483f94251b9d02f601982ad007a02940b0809f104210fc22094f50f2a02844e88a09138203a405e80cd135e0a5c04e80c5070e2504a0380e71245031682f80c5080503361c1889320be0316833888b0d8a212205ec09f13a200f40198011091606b419d81bb06c2034c4a092b1280e0cd41c189ae802b00f405281610066202456f87310e6a02f400a8a05135e280433e8a52802b02f4019803d15be1cd421f80a502c2110404f94f50f2a02843b8916b002a03344d584e920be0e5c4c34015817a0714019803d15be1cd421f80a502c2110404f94f50f2a02843b8916b0922122c00a80dd0232165c098817924060312098c4910916165c04f920303c1046605e81c501ba122c21f808b007a02940b080330882027ca7a879501421dc48b5811903c203dc56b83ed267e0a448b182db044e44c208cc033007a2b7c39a809f092200540bc95ad018a530407d83ed24164cfa06ec48b002201bc05e803301160ab401e8adf0e6a1cc421f80a502c2110404f94f50f2a02843b8916b1012124400a80c703be045409a8335224e3ca44a38943126e0d9c48740cd817a0714019808b055a00f456f87350e621c4c21f80a502c2110404f94f50f2a02843b8916b1012004400a83f3019a1f74353922f01ba031c08c8135066a08844a38943126a0bb42749468823300cc3b883f30fba00f404f848b03c60a448b1857105b5037601e8011002a03740e380c5286e05da06ec1a902f103361f980bd0066022c156803d15be1cd4398843f014a0584220809f29ea1e54050877122d620240088593019a03740ba8199033a509c884846d0f862b1462a8d7c81bb00540e3818b250103362bd8015018e033409a818b0d5d03364a38943127e0d24320890f062e22c205ec03301160ab421d803d15be1cd43988713087e02940b08441013e53d43ca80a10ee245ac404878313a2275c4e689d3134e13a4320834314a64f8c47288ed11de1a9c8ce88df118a1bb43488689017a15ec3e685b9035a06d400182e112aa03342db8938819b00f40ba817903320274885866f0b7a41fc2368886817b10fc21e87dd27f60cbc4aa85312a82273a052c09f006602940c680bc8143027c01994f50d05022e04f803301460584a7a808b13a213a40508cf50d0502860518161013e53d404580cd0066110421f834c8117027c051816129ea)) (q (ReplayFast.packedGroup 6 0x13f49a2889b22ba13a42b041b3849e15ca0d7c1331c6506763c5827d033906a609981a59c6602047c1419d89d212920ccc01100b653440f4805f2bea12248ca932307d21bdc38292a527a202c498c8604831b11bc9e7416b89fa156a0b3c6ff2645058e008919903d257d414f9477065209e2099d3c90265058629a85a30ab904ce098868721e904c68c08fc0825713dca5e411f8cf617b208cd12729c5044e00880ed228e449a085c53b27e503e624e849f1f9503c60a2929681db136468640e98022024400c40e7844e195c8d740dd800639d2069c83f04a9034635b860909aa4afa067c12b0c9503360408d3e818b3d3c7808e89218a232c6e740bf8ace588a05ec011276a451c43c40a586a20834ad440a381460294043807921ea38c2052c0a30aaa3e02051c077010a020c7ec8e588143004411582310031027e00883f12001022e57f91af0ca1018e017823280bb01ec72b40578c9e2a32027ce6d02ce3832019d0d91d5a01fc7ea4017a512417a00ac46f1b8d0046008804f0c5a005c0b0809f0066110421e8ac1007a2b7c099873123ce05aa008c04f0c5a005c00a8033002256445428046809f013c00b8063002a027c019808b0142269c4e9805d01e256444e6891f088a272c8ba811f00ae25ba02ec09f009e02844d382df0116274c00b806302c20054019849309162b044eb8771225a1cfc1a1805d12aa273422289cb15e6273c06788b10af650548ed87d911ca0f3c1f88a5b23ba20c44cc865d043625ba050c08b009e005c0318161002a00cc40182d1007a02848968adf00ba1ca44f889b5141a258422282df067a0f4c4f18af313f61d1406780a3014a284c05f899f0d2a1fcc019801700c600f456f8729141a11142458011002a44b40378fe3020a02f205fc21f0d5621ea05eca0d00661dc400b848507e21f5c02f8991266a1a446cc40a5888210f431d40a3802e05844018033002a013c04580a1225a0b4401e8adf0e52258450689b509160044037809f088210f4554897903f640243349119133e0b6c0348e4081430b4400b81610fe2018c00a809f00662b0450889b901e256444fa81b9125645d402b897c8117005c0b08015013e00cc0088731007a2b7c56095912372011202ec1630029015e0fd8228809f00cc39a82e315be005c0b08015013e0eac560401780660054409801701161cd402e80d105c6028405183490916124c40586110d6a1f7c2208435087e013c1ea805707fe10141c081bb037e033406287190ea6239447691fb11be1aa43e087c527c61ba43b3876f0eda138427180850e220e5462386870f724efc647405d8c22110421d862d155605ac106860a80af222c8fd888f11d202841ea80a30692005c3ef87530dde1aa43e0404f811602840518349002a00cc40587df05a2015c02788f1112210140dd81bf1296501c495404f8146005c00a8033101618dc05083490fbe1d4c38c804f13e9015e019808b0e6a0b8c050801510161214220843f07a603a44b28777076e042c388805d1296265402b839d185d022e051801701420054019880b0fbe02944dc863705a24ee447888911126272405e83d312ca042c4a581bb011502f69dc88f11122224c4e48349157a10141cc81b31296042c4b240a581420b4405083d50146005c3ef80a5017a02fc48588e90c6e4ee205fc0a30e3602841ea83490066005424584931016005c30886b50fbe1214354863727c61f043e293b9157a1bcc2bd88e511e20e6401e88cf11221854202821d043e06b40df81b3010a02fc02e8913125e24b44998c47115502fe00a80330ad6171a05ec0a101460d2400b80150066202c3ef89a50c6e02f409886ef0ea623c44488405037606cc49a810b12a102f61a4843b1216244447488910ea6101438c81bb037e26ac49a8a931235029605083d50146005c30880150066204c3ef876f017a029408c40bd8692110421d838311262af4447862d02d621cc398860b03e615e2052c3490876242c48888e91122224c1ff8405070e06fc31b893512361d4c54980ec8147005c05080150066202c40987df14360b4435483d5014626d405289c50ede545444940a58142005401988130146202c50d80170d520b4424584930c221ad43bb82e5136a0cf41ea87df09261214220843b087e03e44c883ff111e222c43991fb221e1f0450686ef0e620bc438881f319aa540430640a3802a00cc40588131436005c35480a105a2122c24986110d6a1f7c04f8441087e0b8c39a80a3138a1ddc1db8711064a332c965952a81470f543b787c11222224405f8347124e501c4c88947070a28a200bc0a1002a00cc40588130fbe110421e80171436284c16883d50b1a18b405e87670eee0c744e284e7014a278c4da865d12f20d1405180bf87fe10141c381bf128e501c49340bd802a00cc409801714261d2c220843f017a26d417187350e2102f600a80331026005c509874b01420b444058a1b0fbe110421f82eb014a271417287950d061c443988a0d01f228bc4c840a587aa110421e88930ede028e44591fb2a3e1f04a28899e802f028400a803310161f7c05180bd014a02fc06880d3002e26e44b583d501ba26c4a9e890f11ca06ec0d991fb126a2544098810b0ede269206ec011054d005e3a580d301a202841a480330fbe110421d843f0e364ee447888911126) (q (ReplayFast.packedGroup 6 0xf4188423f874e115c010807f1a56115c343832b017a0d9c18840bd874e0d9c22b80bd230203441c6929b257e0a44a7182bf22c502f61d3845701a20f6c1ec80d120be0e9c1b3918105c208fc05e8d3d1ce611c41f640bd874e02f41ba423f847e364205ec3a706ce0b8423888552436225445084cb0c220a44a719163052e1adc16c84832b16203405e43ed84f657ac12f43dd84f6097a1ecc0d1074e115c1ec83dba3020e361b4838c87b30d9c22b800703dd08fe72480771ee507be258823e81a30e9c22b8021011201fc04283d9074e115c010807f06ce460417086e103de0a4494d80d105b24afc406958b22c50f668c08d34847f19d4148929b2642500c16c92bf03e208fc40686b687af0a643e5841129350f5614c840f05b10f4e2d283778a6a13f40118376874f08c41d343d1825a097a1e7c14504bd0e9e1b3845705d60e9a1e3c54f2105030e8b980c2876b05140978e1a8767088419c40c981ee4aec285815f255a029406443aba54a025c00c43a989620c3439d85ff08a9034e1778a7f0406034c41a425f8bc6129c12f43a7a3020e721d1c41f0b890e863d2884e87330e6469f439d8722117c69f836d07210e660408da6872b01e474442f1a6060bc21c8c35f1d110d9e31a9181249e0d9c1c383671d110e362ec926b011200821c4c0871a7d0e1e69f8385810e396a1b3c63523020d9a1b6c0811a350d9e1b6808106cd0e0e2a5966a86db46041b6437595ea36e21b6c63506bd0da6323864286cf019468d436184f63f821afd03106bb01e46e74351a2624a7a118c675249a003c118434f896a0c3439d87a90aed0c4e0c08312824f049c0968ec285e303dc0af85050a164aec29482f0868f0d1c22a434d80fa3eb21a5c091028e4db21a4c19511990d1e0e28506868b052c2ba40d981b2076a1a1c10521050d069779366867b0cf4941433f947a1904520433d865a46bc8ee433b8dae2a5a157c2af209d09161228598866b11bc239908c8653471c965432780062e9c2378e7a863b05747c682fd01ee586a18dc4b52779042e9cd842729ea042c4449607031e1d6c50f95a50c3644aa094c6750252093c37a86ff28b24f94ac487b52b15095625a8254863312742d1967e862f126c24e8dbc8537170c9a4829b091e321a050c0a111790c560018d48862312d433a82912bae4d5ca018c730e624afc0f8823e860f000c72942f980063a5a17ac0031d3d0bce40f93e485e317fc2f7936e847f0a44a71823f2a8d0bb60018ea685d70a4494d94e305b24afc207842722c61adc26c877d0fb10b963cb857684db09b46f142df8d8a1b3c6fb42cda2624682165c0031c990a3ea1692a480e3057c06c8a7880db571c801828f001e0b64038806d0836562c0c388f2858f3acc3678eb0858b00f412e8abf0c650b0e34090ac8573000c72842b7812e49da157c6d70d96414a153c5b100410a960018ea2853f1a0414890ac853b49ccae6411f83d2047a0c6c18d1522313c2d79017083e411a14dc7a318d6211214bc29129c6449c35b4279855e2e1a137c00f005a19dc10741a1866e0cc40d0923884db1b6c6f341598a8205642ba42678006392a12ac675268d08de11b904707f6405a125c75b01a9092672280031fbd08ae26c81c3045508fe26c81c5045508f698d8de0847312e4aeb40fba51e0ce407d82f8846f0fdc9d74231854a099a115c4d928b245340dc40958f32500a008c011012908a600884f084470044231422180224c3210fc01106510876008900081c3004407040d58022035210dc011194908660089552840b00448aa41fd80220e9a0fdc0111fb500fe008803e83ef00449ca40b5802202d20e6c01124b907260089222838b00443ba41c380224f1a0e0c01122ad06fe00891208373004424b40b1802202c200cc011003106d63e8878082631f242e34021804204c403d80031c6506be7eb8fce8353025ca5e4103849e17dc85495ed02064be2099c27b04bd00860108d7c826300846be80f9810e3e0a020c2631aea02046984021a2f600840d4804101f206ec7b840f9808200840d4805b02aa3ca40b68fa71f2a580c76784fd086e46047d485e5278a0a7444a83650986538c7d5404180423e540d491811f5230947c580411ee2017c02d863d096e04742368fa7036a059c7674041804201048da8fa6808300848c08fa900b60474019c4e7033900868bd81af005210e402881a902664604098816d2c06016c02f80f9023a05542448f29037206ec0198f9b1ede3b3429b8021011a20a41488fa10082215c41581bda5fa4b420ddc05b049e53441da9250806711bc02d81551e52017c244811d02da580c014843900a206ec29b86c5037a02340c684c70046342c9a288290b4201a444a8291107a22849cf8032837b580c76941bb805210e40288ed51eee02340119555112a06ec41241b99f3e3f2c76c846f031a342c9a285a10b4601a444a8fd3107a22849cf41b781ae17342cb4131835230940988199849e059c70a82dc82cf07a402f848923024fc40b38198826304c47cc81a900be12dc02d811d08de17f40db93f10372127c76a8f7705de09f42f2915103771b140f2929b1f9906de0d481af00be120c25b85fd08de122402d811d036e06e60ce8f74836f11bc7bb95550d8a22547e688a129c60a4426591270c221afa0dac78b093e) (ReplayFast.packedGroup 6 0xc41508a770131047e26a80310542324c00c812b26f9012e26a80310542012c8fa820901c249da060c0c100760e9c26a8031054219d45a080e9042630ac0b140e988524964add40c1806200ec03180c1041a082c10c8044818300ec018811f0cea07ac0318601298603040ba92c704122364018803b09aa0a841a940c189aa00c415080e90122324c10480c10719047e03184d500620a8408f836d0d3207148e7436d80760d4ea01922502c5047e01d80630c02180c0f58a730c1e03dc09886990236047a098c8230262207208dc4d500620a84649836c816f02dcafe40b3823629bc0c4927680c700c4031803b0d3a02cc333825306a60112144d20d1a360ddc144439787b645da1a3c4d50cea516428a85c7043e1f241e7433f98d20062181cf6121263c5c54890ec85f70bec602880317990bee3fe87fb0fea2f2a175c7e30ff62f3a15ec1dd2426078a143c2bd050d0b8e42a8f5921aa15446ed42e18a8a584a15ec78d272630143f38bca8553441c07142a18e9a5742143c39720d5067e66380e281730e546e74079a06e01e46ea4063806200ec03180b3016e02e40cf804484c70b2416882bd163d084eafc90f281c70bac020c04104c6022414340c187b651641bd96648167525c01d406389aa19d4a2c803b03d60304171830300c647741ed91c501c6024404980b30e221f4435d83e303b600c46b1804708c24fdc2cf85c7144a4832071c03b01820b8c26a867528b200c403183db238a0c0c0f583d9033e4b1c6b180e2833f081c00c40e3aa0e0cfa031c0c105c600ec26a867528b20bec1a380e300c64e1496340e385f60b8c9c28303040e49dc079928f011e08841ea4063818200ec17180632a0e0bec26a867528b255ac19c82e10c422c3a031c03b01820b8c17d84d50cea51640718013011e0ce415092770c42018a071c03b01820bec17184d50cea51641a3938500324b9c1d28207033d030626a8675074e030418f83db07ce030433a84d507b60e9c1f7803105520baa060c4d50cea516401d93270182090c129858b21ce00c407140c1ac0a084c00981e701824b049c343e781ee076c20988d707ce4f621f7c67509aa00ec343832b28b2058a1f6c4d507b61f4c1e7433f867e0b821edc3f307de1aea1a3c4d50cea51640f5834681c7023ca6d80f32b7e038a1a1c3431ba90f669aa811487ab5784071431789420c5a1e9c7c90b8220821e8c29927b21f2c8df433f867e193c3228aa4879f135435a84610b3d0ed60068013011e090410782fb0672287c96143a5a5ce0e7e19c94db021d0e361c880bb00890e2e1c68b2909fe2e8c1c58bae861f2f4c18784ed0fea2f521cbc3b5073e2eac1cb8bcc873f0e941cf8b9e876b2cb45b8839b16850e9e922803a87235274a609254871b0fd45cd8b28835f433c0d74385826e04b21bad0470e123cfa0b0c49d02c10db69aa937c868f12c41a3869a86d302140104367811202146d1403ba49e460401d43659d1601dc6e842eb86d249ac2ec403b85d600ec6e780771d110d7e1ba8e72825b128c096403b80763eb4175d18106be0bac01d8e3286bf021469f82eb80fe00ec1754323ac52463c40e42eb80f635f214bc71d2a1507ee83a854f20f107be03f80208077460401d416b88ea4102096d2db117605aa08cc4fd14cd00ee08c803b072101e603c8e8e80770a5c096803a8307435c7a981832c8d00ee08c8e8902320d7cb1c81191d12046482f82970c3200c401d81fb05d6373c7978e5506ca07bc19142eb807a135433a94590522538c686916306ce4d5c16b83d5224e18840c58013221244c401c41fb8232417c14b861900760c446e78f2f03f60bac1b2c079206d0bae175832380f23f82175c03103df178c13d81ef070a09ec2f18079297240ca0fdc03b062239520f7d0c308963c0208cc1190ad20c8c14b811914f6186401d81fb05d651ac72a8475010e07bc80b8e4107a23862096ca7b0c3204b20fdc3231a7d04b626a81fb02590c8e1b682eb852e135408c81fb0c3229ec096c12d06cd09560c78038825b09542e187a3084e04b441183230e561d8a096c2550b861e8c21383d7104606ac395860f25e1046608c812d2c72117a12fc14107a507fe0b7833882670a0c1b281fe825b046414b82eb00f60e3409683a703de18641da946b08ea097c725412d8942186474d83cf08ea39347108e6b0bc604b409943cf876a186474d84751c960f3c12f438588da494a0f7c1ef1c8609d472042eb852e04641c6807b05d60e121d3c0871cb90bae30c8e9b1d2e00c41758475074e392c1e7c27b0bf90e9eaec8dff079e380a1ccc6e514d90e3608c803b00f639d208cc3992c720a5c1c683a71bbe046407643a789aa19d4a2c868706560a4494d94e31a1a0b5c1ea8311002607b443c91092262062c01c438d89aa15ec1888367a9c621e46864311884e55d2175c0f7256a0d2a14bc0bd00ba18d417540d181a233c20f7c27b052d00ee05e931b03de00ea15fd2a501d10a5e13890168077017423b931725aa00ec89e405d80ba3714814405d80ba34ec0408da280bb021c02e41ef800e4c6c33a829728b217d40f74297a63613540f740d1986601ec63140bda49e0e9c1b38457017a4604068838d2702093c16b82dd047e326c61b807718cd08fe127826f197102f61d38457047e0f6c05e836708ae))))) (q (q (q (ReplayFast.packedGroup 6 0x18c0259405013100e601d8063009657bc481940509aa00c4150932703d60c7402b8513013203bc084811522620ce40c78039012e086a08ac4d50fa6065406087110a464a82060c6750f320dcc1704099a36e45f410b40578076018c02595ef1206501426a80310542015c060840b226249dc2e28099040e0eec11081dc8183018c02594050b8a0302084c2ff0f561cf2060c03b03d6018c26a80310542012c02b8109063a0302084d5ef0296042417f820726aa07f41b88189022d04260a595ef042a0f341e180130f560dc41ec818524ed030602b803b00c6012c04c80c10086078c1e0869c8183081c018833f23e9026601d804b292d015e01d84d500620a84031804b2bde240c02b840b2b35015e01d804b00c650142e2821709aa19d402b809907820f6c0ef409980961a7202bc04b006200ec26a82a1120657bcacd404b8096042404c803b0096018c97780c100ae093c129843107ca47148c080e280af018c04c80c100ae0cbc18f840907ca471408f80311b6d04360bc817502ee41bc7d8409586264634718405780c6012c97780c1013200c402b92790861015e01d806300964bbcb0482930c02030420680990b9207ac08d84d500620a8499381f30cea0ab48c08003082a0254a0181a30bb60efc117839f0a2609a451d8a7115422a743f480568183018c02580c10076082408a810d0075047ea0880e28133012c04c810980763e4c26a8031054219d408441158f32047a084c1ff25790266031804b0132045401d82090212564a08ac40b0076135401882a12c12069c022409980c6012c97785c51f260262086c20d04120f14084d37d0efe047a060c03b00c6012c928820b0212047a04cc03b00c6012c26a8031054219d43508799297a018c025867500761a843cc92ef0526180426a80990ebe00c415082130252532499382e321b64df408f887909e6082c7a483c308ca047423681228133459c077404b8076180426a80310542018c33a84870d32489404c80c1021a14542e687c9045e04543b18131168228c402581e9068d045604c80c10076018c24386990062489408685cd0c0210640958130821b180426a8031054207ac33a810d1682069c0e88047008a0f3c0df92770f9e06a2086c4d500620a84086820d037e0f141e681d50396011c1e783ed056e467a086c4d500620a84024804507da073c89883cf0b0e05ba077c25305ee105c07e83628183026434c803b0c02018c26a867501820a243b180ef1682043490f8430821b19d40318099007603041448031244a121c127810c81df00ec01892250d3212e4243860109aa0a8499381eb0cea043410681bf078a03bc049808f297a0dcc93b410d89aa00c41508049008a0fb407980ff0672079ca6340f38a4e527a077c3cd078a144c5ee817114a2529c8cf40c18062489424384d505420e841a481af22ce1f3ca5e852302de165c89881b5031e49dc19c841706c50266031810d01320e8c2e34099807618040b187630cea13540868b410062489434c848705424c9c1a980990862206c06087c70026079c10494bd0672149427c956b0a2502661a981630cea13540868b41007600c4912860105424c9c0318003049e026417e83b5298e530c19c839101e60f54ae581a2813300ec0318163021a1074149800306a618043b18031244a1a6425c848709aa0a8499381eb0a260db420380d501fe004c10580d701320f2c08a887904d22a2454a8aa11516289c0778a9e86db4b3401d43538076018c33a84d5021a2d04018922509720a8499381290426107c14981a7008a012c10481bf24ee11b4047822103ba047409141a781ea00d4a61913082c7043401d803104a649e2086c03b0062489434c84870c021354150932700c60a243b1810d0b8a171c40e88b301821f1c3e585130026079ca5e93890671043601d80630062489434c84b909aa0a841a981a7041a06fc1e283cd021a058c0b841a786a600ec300828900c61d8c34c882305260bec018922509aa0a841c0867505ba0db40d382fd01e6530c1e2833910f254620d3d04703e6035410582d1034d0db6018804486a700ec30082890ec61a64411829305f604a4171d04705920b445a142898076293403141a797962e7c57e864f034d086e33a94590d3a1eac29041ff8a86298a0e2c3572b5d06d617b820b076506be91b848709aa165429188a882f306bc75f8fb882ef16b42d28fae82eb16d47eb85a91f8d04d68dc82dc81d30b8c84440c18f8e1f2ca5e93850032025c27a81fe813305c41d8966480c7460426a806300761804060803105420e9c33a8099238e2d04074813501ea05d47c9927682eb00c402484d500620a84a61803e826b00ec01880e92c3a10ac26a82a10426180c0228047041211b47c99277002205dc357822103ba16842e081239caa0a2430b409980c600ec300812b01820264091412b8c1e00c48c780448133026407a803b006204d4104804323ea086c27a812b013504d601d8601006258741849250813300ec018961d09aa0a8430081eb0cea011412182091f2604d40bb811b00224d540df86990672026408681b4826b076c1ed822124ed048e060803b00c6180c1d3813502f205d4091825304120352091c5130a022f445478a390c9e048a0bac0310076135433a804504a606fc0958c6908d60e5c154412b89aa) (ReplayFast.packedGroup 6 0xe404d4079870615d2031c27b26090176124807b1b1d00e601c91ad2b1100e683e80630071012e025805d014a40da031c4b12afd00e60138039006a01e201cc03508361a74ad387d5061e1cac0314027804e00d401c959323320fa4a5a82ab24a2489c190802f0e720edc0fb811b01220c2205ec087019901e6025805d00f1029636890de8073009c05e8039014a53ac01380bd00721ebc71440bd8bee09449134039817a00e425895d6807302f499d8039259502f6013860103d2564c8cc828d0eee1ed420d94bf0772015cad840b38a6a04b2052c7af26c500e612780390539026e2e290da804f52a4013403b9e5e215418b8db8804f009c25a957e8073103c01892c90542069a013d181006a00ec013803915f656048cc4039806a00ec01c84c10842103c34e85dd0c06026c05280b321ca438474a8ddb2112184c0148f2f003e11c499540b3849e573462592a4814b00e401d869d0c06180420680a501660f1c1a140b38d3a180c23e80350d3a53541278650814b00e401d869d01361b8430182e900f60c9a04dc40f08420344127809280bb1b24371903a80971b9c1cc86cf20a100ee01a869d00764cfc301860126d100ee9658099006a0c3c823804b0076098a025c0392596026418790470d3a180c01a95cd04c608b42bf403b87be52d201cd181264e00c401a80270072562c34e95e5054218049a6961d0b8a00ec127956f014a010c073842b08d60f848ef95e101664a0201dc02703d2012a01cc0390e8e1d241878c768073009c01a958b0d3a17c43008039006200ec88991f7014a11ac28d80de80771d7414985c505f6411c01d811516860aec591403b80622324b0f88fa80731a7430085f12b16009c01a82dd049a47dc0528039065e00ec18791a505b100ee835838b07d20b62013c02720fa3c7c25e4027807641f434e86010c0600d401384b529fe05945e080750cf2553c23e805d081603fc079405d8d3a180c23e803529aa0f34187820d0ca20ba4870807b1d65009e013840b00761a7420b92a5034e180ca7740279e3e1a743008035004e47dc1068243078a4ed4187937f0179009e83e803b1e3e00d4260869d0c02180c2ee80e1065e0c7c1ef875f01de02f4187933f0faa01d4a7983c50e0e12640a5820b01360064013805d1caa098c700854f0046112444a88a108ba03ac82486e106e903be0ae80f709dd038601d869d0c060384077810881c31a7430086030ebe53b400795cc807700ecac58031054100eeaf2958b038200ea05ec263208d024e0d392f880771a742f8958b006a00ec20b840b270a069c0229113037e554493b403b9e3e1a74300875d0526171417d82e2807308241269113048203843b54035846200e433a8035007612d49944039806a00eca5b80bd0072024c02e410da6120aba045c62d011503c625480f0819f008c067405380a6043204cd167013104a63fe82ea824711ec162411f80564c6208dc7350a2d045e0118ab0821b10dc1c94103865a175a074c53d1489030624e8a74814311348c84097acfa48a2049c093007600d42fb94a921524cec1de83d1006a00ec85485f704a24fb4a5491d70d0e02f401c82c10205024e01a803b296e045a02bc221035500d68c0803b26a600e405e805d230200ec01c803500ae19d4074880d01264cec35a93d9257e0b4c108409380ae03a405e8039006a203433a8a6909ba034402b8687017a00e41608035101a030434c803b084610443c894bd012e4a9435b80a1257e024c1a040e9a59600ea02bd18100ad039e217835700860af202bc03b2702015a060c0e705a61ada02bc0c1021a02f401c803b0006093ca918217257e46dc58780e900ad045e05e80392aea017208ac2b104f22bf2086c687017a00e41608035007619d42f886010d3208ac01c80bd006a0e9c34c810d0cea1374102833d14d104368c0805c82134a94ae640ff84a608241d5927681e7012452192a481d307ec2a7907281bf17141498286806b460401a80c1807600e405e935300b900d601c803b0cea4e04ac5869d28b217c412782dd012e1ae495f862714b2083c199847d006a011a04bc03b270200e411f4063881a04d202bcdc9020a41e201cc619192600e2025d61d258e4d9a01cc039096a19d426a8031054200ec0f5905b257a14fc29e94bd007212d433a86a2807300ec26a867500c64c9c01882a10096501401c8057012e0714060824f168210c2060c675042e54d49ac91d7075e144ca3082e1272e4b7204bc03b280a1734af784d500620a840f580970fa6030406f87110a4653a206fc2ff0f560f141f58192812f460401d94050b9a025c129824f2bde240c26a803105420ce426b80e2812f00ecaf784d5006207acad782172a6a0bfc02280ff2a8a149c12280f280af00e401d80630096501433a8057038a037c1398097049e038a06fd21d077e14e204bc2172a6a475c34e4057807600e426a803100ae025c1279181033d025e02b831f065e00e402580310076018ca9a8db680af015c01d80630096501401c810d0b9257bc26a803105424c9c0f58109049e49dc8c080df08ca11b4021869d0f561e64ad08711012e4fdc27c84fb0a26436cae58aa701d1037e06f82a8821300ec031804b2bde240c26a803105424c9cad7953526b20ce4289804501ae1a743cc92dd09f2121c99a40578076)) (q (ReplayFast.packedGroup 6 0x17cc7c140a581c645ec05280a701c640c4a64923b202e04e409d81370c3e40f407380e12c5e3baa09bd017027604dc91d95fb08f258bc2898bd1169904ee91d962f17a204ec30f8619207a405c3c583191172226409f86c5204d04fe9e28fe2827705ac80f4139a47640f406290172c5e407c0708eea818b031480f4137a47609f402d8fe502b605242d18224826b05740f14131890612342ab412b81424c92094c74b08d1039e36b902281c7029c87a8d1a814f039c0718129014e43d4044923b1c6504a607380e321ea0e22073c08101c7039c05390f5236a038a08dc4fb01a5039e87a8e89014e48ec1ae40a781ce43d4053810981023a72073d0c9014f1b7c05340e186b622ec9a240a781c241fc86180a721ea039a053c11b0252532482f878b04ee042412b82cf05a2534402d8ad515c60f840a480a68253029408d94c920be1e2c29a8ffd0bca049cb178f00824f050c08c411b8dbe43d405c40e1a2f6046c07080871bc504862d190b082371b7c07040ff8b86059420f80ff109651d208ac4832621038607090c882131b6486340ff8b861e9ca3f40e1a2f60382073c34d1d11034e09f80d281c3373cb06924f0729029681f90c521ea020474c409ba1ea010204ac4ab014901e6258932501424ffa036c06d00721f7c01a804ba636012a036c03900da00d4367805c80db1b3c03640758c0656a2036c039006a45ec0368e9f00c701ec6f2405da2f60174042807b000638f202ecd8700fe0c5201cd18100ba00e4013809b1f62374c041903480bb460401c806300ba374c03b80031d19017601c806300ba0214031c027007236047d8807b000638da02ec07f0006350a01cc05d007212d402f403980c6017407f85ad0072009c3ef80790f7e0384073905f085e08dc25a87df006a01d45e786d11b4a04e404a8a7c81cf039c5b640e18072009c07f805d00c601e43df84b50b5a1f7c01a8075271e417c217823718e22d2c5e78a7d00961b442b594a906c2369203cc0350229018e8c08003006a00e407f805d00c6009c09386c90fbe172c03c40958ad655fa03cc0350212417c09387bf07f612d42d687df00ea03845e78095023601e469e411b8b5a04e403b810504f62a84747846d1c92054c2e74095812a068c566410982da1f7c01a85ad02621efc2e584b50fbe01d43d795e52bb615bc60487370fea04a460384150ec1018e02e84b501fe16b401c8035210e1efc266806302d23bdc1bf81571e95018e01c80270211017607f8039004e1f7c01a85c900ba417c031842f0242460408d4121a1a61b44819411b87f616b43ef8789179a476c5e787bf022b49b481d4063a302018a03cc181052e2b32031c07901fe00e402e905f0076018c001836480c7045436484cd0f7e16b429a813d24ae22d445285850302000c69e8e8f00c6557c7244115806a434c6ec8063200a01dc9998e9280f300e40138035022a4604084405d807203fc03c8035022a0174368903080bb16b401a90d3207649b429a803528223c2c09b805d0259045680e86d1210d01e68c0811b004e1f7c2e480ff0b5a00e401a812b02621b2403c81211ba259e4ae295c70fb635ac0928114824316b43ef8035026a59e4ae295c70fb63d440908114826b16b43ef8035027659e4ae387db022b04545504079899a00f43ef85c90b5a00d433d96790fb604d461b8dd11baa34f429a8181159a16140d188c100f2054445b93311ab104d63ef87db0b9216b4082846d00ee3a2c747813b1542450412e90f904d504c601a812682571efc093cdd900ee000c749411b804e1f7c2e480ff0b5a00e401a908721021efc26681090972504403a8ef7026e0dfc55081551e9504561d883b902523022084c00306bd03fe01380391f59039e3ef85ca81c301d45b940398dce00e206fc7790faa1dec0dc409b8072009c04480871af900e60138039006a1b3c04d80d1800603368c08dae81371b3c8c08c0e8073009c01c80032c9d00e601380850759009e01c86d10136009c81840c588de40aa04dc6cf007303bc01c80352302021c6f240278006009a01cc027006a000c8224027a30200e4744802700720d72013c039004e40c202ec5dd047100e68c08027070e0204013807b1b4d009e8c080271b9e0344013c0350072017425a87df007a009c06f905f01c2129c04d862d020a11b47fe825d019a4a7c3588fe701fa03143ef814d0a82511492d952f039e436a062c12722de20cc89780c48137037c86280df01de04243ef803d004e00e406f803500ba038407380ef0f7e12d404d84a70d920d0c07f846d01ee304c02341098d923a3a07fd05f04f6060c783814d0a820bbc09f834f14d503be01a90ca81d70bbc53f88590001039e3ef803d004e037c7fe40e1a0fe037e367803500f60bd204dc7790faa476c9b0405d8fbe1ebca7f81650836579c3bc935d061d00e602e8dcf00ba431402e87df007a009c06f80390136417c861803d00c632bc3649009020a09749a7846d05ba0f8c14583508073037c02e87df007a009c01a90d3200a018c01c905e81bf017401d87df007a009c8408ff10136029482f405d80ba034601a86cf1bc90336b0c951d25d10176906807b0fbe0ab401e80270136017417c826700c639a202ec07b007601740fc8e65014b007413d92b681371f7c01e80350073106ca2488852a3a) (ReplayFast.packedGroup 6 0x840f7808900ba398a050c0a1026a1b2c09c413f9cda4e848044135814201ec3658134827703dc9b1834b064a12c4ab8823b089a575a09cd31b1d3504d68bd823c82530d149d98549025101d603a85c4816b460469f40a1816a0104050802100020bd408ac07b22f6379205ac6c51d3a01ec8bd8de2814345ec023c08506a901060208477006202f40009559000e341c92992d5065e0cb4023933d22261c2c229404188ee010498b80b5269a028408a40b5806211dc97f404191ea3094018847709a604d4232852700824c5caac934d242a536405a8452826f23d48bd8040826b11dc01884d308ca148c91580bd0966447ca5085d10e6e070c38841298cf612c435194a511b904966ad84fd1bb901d603a87a50646501208fc8ad295a49f416a411b88da4b5a08cc15f2c8a4e8c9d5410f89f6292a086c5bf1b96042c6e640e78a262f62071c49b2c5e4f2c09b406f8bde01bc94691df088d034e913957724a1031e25787af02ca0b92029c08500a5031603f8fc8817b1d3409440b985be37d2057ceb50d9e3ada056ceb50d963aba040c2c70d961b8475c4005a3160c6c1bc85090a060c2c19293b1000901d699f94f30f4a0f22039c57717de0a84946406f91ba4eb403a80c680a738ec01a8e3c809702340118537024a04b496d8cb70362464a024c78b094617949e28049113a11fcaf94049894650f49e2401983d2016c00c80b702e5011e23b80312456401c0578114804f006c069401f8f1659f45bc40018092009c00f804700010126024801e804f009c8184049804e460468d4047a6ee01b2013c01f006a00043ef804b003e46040248081010e000400f8047004d012600f8001004e4ddc05c9181003d011e9bb8d3e80770594257844f0a06241c2f585f9255e01cc3cd81d910cd007e01d9043003e1b6c000403b803e1b9c000401fa062432436e800180de45ec0009377003e3a8400f810f208d007e0379181000217049bb8049008e39d400f8c930062134c23c94e508ce0a84056401f80de012491d801f033600049bb966300de170401d962f247602f2023c04900de48ec000962f003e4ddc029804708da4f2c73a819b017b3a5c70f8e09019e313c20f8e6880a70124037923b000258bc2e0801f26ee00ec0738e5b033639d474b86e50269012600085c100a6324c01884d30542038c02440ad815a01ca024c10f00a6007c08686a7017a1b5c82140478062134c1508c930b82535c023804901fa03d4113826124ee10943e6881e80a7007c037923b000258bc0cd85c100760314040811b17a2407c26285c10272228c08c903d023e410c79d8eeb0ce6014a09cc897285e3baa062c081018904de7128e11019e39ba09ace231c1a033c627841f1cd9039e19a80e6823f3bbc0c68f408237406c8168f391dce033c627841f202d0466265851d08b5043e040801e81df11d474d40e79ce211d4743406f80de00049bb8d1a817b411430c904080df000400f93770179007e818801f230201ba06dc46529b20cfa037d0cd003e45ec00f94c90002007c91d90c32c5e170406d8c930062134c15093cb00de038e23c94e500e6535c056c7cd0826196c410406f98a201bc82f80ad09463c0401190c90f163d3c29b8a91011a157c23688b9008e20fc97d40dbac5e01bc91d851301b641fc2e0803b18a2417c071878301ce42ac6778cf11e9a3bf429b8a91023211b42ee85e500e63fe418f82572266199c9c640e78946170401d93771e02039c06793451eaa387444a889b0d8e22848ae8f5708b614cc2af40e788da432467b8cf50d8e01cc86582a30585038e82f8f0101c6432436395832196074c96c40e38946417c07180cf1e9d038e82f846d2afa01348648ffd29961e2c1778ba881b711f4056854f05922d3201dc1491f8a151c0c5803b247902b684286d9210501be78084fd20fd007e818801f1b9d016607b93168077036cb2f401f803e0002015c0f70269007e9bb8394800302948c0803b1b4e0294000803b003e4c6c015403b814a000400f8087006a4c6c02c401fa0620004052931b01c500060008da70002029401a801f0da63792015c6e51bc1007e6e78001814a000401d806f003e411c80f80ad207e1a1c19580e70056330481e902b0d163bac07b912324fd039e01584791f1e0642056c4b5014f1e8cabf406f8002029401a808700b3410436590448077346c00fc087000340c486280a529f6039c01d80590d0e007c673908919b621142e187a3023a05940a68f4b00de3bdc046905f04ea006c66d868719ce12d47f88a5705de1774675856f09f602b4421885b059e000200fc0a500b2433401a801e80df17dc14d811e803f170c25a87a32b0a31ac00f84a7086e00ac67a90cb1e9e3c04422816520be09d4932838f02f619c4aaf806f26923ff424685dd023615ba02cc02b01ee56e493f815f0a0a072423c86630a524fa468487e503b6043c2dd928a8077431483f80e729f60294866803b005600d486190cb0a6a029c7a780ef1e02016413a827120be3ff43d294a880b314d421b9265071e05ec338806f09060162077ccf519ee00ac07b95b924fe4c64b2640a7830e1564a188f010906123c053805989fa050400f8059089620dc2ee915d266d039e05280e381de1b3486340a7ab1609d43d2905e814b02940539042814b43d405380a52062))) (q (q (ReplayFast.packedGroup 6 0x75c3db8ba1003d022eb3e80070a9e11f45ec819d010313f47704071802a53240d6805d001a00ec8308031256a5324038830509a60a8400384332cfa016c02f8149090e011402185c103ae1edc5d08b2f168a0e6c5bc4043848e134c01882a1007a020402191310692036a040c4d300620a8401e944703c2165c20785272211011624392b5007a011407a81d503a6071c16a8a510b2e31a404f407189a600c4150803d00e1017600a805d0116187c00380930102008204bc24f007a000c0d08173036602dc16e82d707c609bc96480b103ee02ec0f38390811700fc0454019800e016c1c0863d08fa00c401f824f003100fe02f848300b6093c01e8007299258bc31e847d00620a8496492b503aa074c0e3803f2cba0b541f88a5081275324b178e2880bb0174045803d000e1b1436d909101ae424a02ec01500ba022e0038f99010301fc06e405d800e10cc01e80810062134c1508071256a5324182800720aa3fcc04b8ef904fa0172040c00708fa00f400386c50dae1b6c84f8ce52142341c14c81032cb501c607b815b288e036202ec2ef165d00560538071007a005401884d30542017412e847929ae1874aa6835080bb1b146f2808100b9005603880a1001a221400a800708fa024c78f8d970866022a049c00701ee057401793070185022e09280e680e3029c038808b0c3202ba045c08b00e21364050800d000e12ec01e92450d020a4414f81cd20321edc9d4809304ba458c08980ed254e0b6c30d92410b1e164421092a900260b32049c015000e11f46cb843317c5022e03881ad248a00ea038c6c51bc900be01e8062801b46d4006809b236a029c006c02f001a00049cd803109a60a8401e929b002607b495a913104aa0ce2017c001001a00c426982a1007a16fc017847904ba535c30e8351081e065492483f105a900fe0f3952320ba530a017d23b007e3782006c001001a491405c402d849e00f4965825b0125003600085bf247602e4127800d083648c40b2852b01fa077c127803d03d21a5c61d821e801b000405c800d005e38a4ab08071005a1bfc9f781e90b7e046433f8495264500beb2b8000801b022c00380010172093c01e85bf24765734620800d001e00bc954930101a648c40b2852b01fa0b9c0ef408b800e000405c824f0c5a5734017810b0c5a001c23e80990115042e3168007000202e4127803d0b7e14ec085852b026211f49fa923501e5042e00380010172093c31695cd001a4c0400780d3849e001c73e80d30e0a174c99140df849e39f482e9250817306b42a6803a807f48ec3608de4807700f401080010d8a1b5c36d84e7007e00ec31a80b881af097495384271a5a1704a7a83d3052a1d6cb2e40b9853e43fa01dc4d90db61b149bb8007000248ec2df803b017204340858dc31a96456c44a88a12caa132a05cd23b000202be14f805c807f000401f90fd2cda440201fc007000248ec2df8dc1062a311c6e58df11b3637e48ad84271a5a2254141883d28ce05ec145828d03c200fc1a840a1800e36ea01dd23b1b25001e0038001026e001c0008021011200ec92780a1000e396a050c07f000e000409b802080c7106c9d2815d01ee06540579446800f001c156803b006a02e451a40078076018c94d800f015a001c06f847709aa47d4915931725aa035c12c912880c71b5c050803b01be186403184a10006491405c8114814302e406f803b006a186492280a105f10456736813f028a1e2c41b915d02c23aac14f90b481bf018c1b482ad0076048c05c86d7146d02e603d8062815f003414740ad86de538a031d17b00c6029e001836a80c745ec0314081884e1f242e082f280c700ec01a8de30076048c020405d8dae1b6c6f940418dae378201dc0af008200ec02e4041808200ec91d806305e900ee01d9181022a020405640058f5e000cace841b02ca2cac1e68005014e0cdc19283310dea06ac9d2830a814f1ebc20d8b2b02ca0f340028003095e0bc4063850902710206001803b2636010425786cf0d9602e405380808173460403d80a71be500ee01d80af808204548da80ad88ae04d201dc11508ae0104001803b02d202b412792ad02a102b6020803b0a164aec08a816924de000c22b84af015a03dc95680c92606106c9189489231e51d426f80df0602181c2e98223061e3a8403d86c51bed02b622b8021010a04aa01dc041095e017c00180410076162436286cb029500ee01d8003022a115c02081530d8a13a436584e720ce02e4042807b004202b405782b902aa383a05cc4e709d2115c02080b91b3221dc6b08def00420556177847b0b862e920a9d36b061a1424a45403b8006045422b803b1e3e054602380208077001c001811508ae010436286cb0076052e056807b1bdd00ee257847b04ba55648a0844f009a2afc0178fef050a00ec12582b48257115c0018355004104568bd812b022a00041b380208257045409580210082000c0a5807b1d05052e91d8dc68273106c0b295e7217a3fbc543830a8257010408a8003095e01fc042805f1a75045602084af02564c42050c4af2589010608a80a1000601040008021011202148bd8dae826b000401080850112369a08ac0410142000c00080210112021408a91811b4d04568bd80410142000c0008021010a02243628dac81430104050813500020bd40508114826b) (ReplayFast.packedGroup 6 0xe4042803900aa012c1ce8015804200c4007804304ba00cc719800f04ba003423c8031017a1a1c19580148097010c0038c611c5e39e402586cf1cfd0086007862d0042000408280432cc100e600691810072022402380031b4d011e02180b50019006602180011c55003e0078019008e000c0428001001a00d40438f88808f010c007800d00321a1c02980010086003c020c00d006a0bd200cc019001e010404480030002003401a91811b0d010600c8003001e003401a80cc8033003c021800d006a46046a4400f801e021c0078089001e0ab40008040801f003c00c80851b4e00348c08003008e003e007804f001a46040218007000603bc3658ba6809f000c02180071ce90116006803500023e22021c07f00f600e2019c1ed006500e600c8d7d008600348c0803500721b2c6f24039809e00340038001230200e4022404f801a46046f04043801a460401a80431bc9012e00680010d0e0cac98f40438d961b3c00680012302010c022c25d27ca379a021c00d00024604343832b18824c7c6f940419afa00668c0800c802b599c1a8400d801a3f640848015001a01fc51a4015801a005403d8a34802b005400684e909ce00646f1816d00c2580ca648fcb1e524f3c76c401989ce00347e08de3003258bc00a800d20ce126c78980cf27963d7a00ccfc121d2378a00ac007211e00360068085001a006401d8fd9002a38ca01dc0370001006600c80870019009600080a28033003404280150032001c7bf80031c5d0066003801501ba000200ac07b001b00340528019002a06ec01e800703310056012800d0006006400a90710082010c02580210b5601140b6960300b6047401d8e471d0a38142f280b28077580c030816d070216ac12e800308de00ecaaa8081112a1b6c8979629276e384a01dc003059600ec6ff4045801a005400c8025008241c40018043009600842d5825d009e1b1402e808b1cce598c022408b8b560974001846f008a4dcc7374045987e011202ed373060d013e8da8018809741c40019663299248ec12e86c5008a4dcc0714045a6e60bb2021c00701b90106001825d0d8a4dcc7564025802a00640129071012607ba012c00d0032005483880410d8a010c0f790712476532402281211ff6012c2fe8535004a00f4838825d0f1601c467990b71dfe18cc0ad92a308da043a025d07104ba4dcc85d4045a99248ec12e82ad08de01142759373009643aa022c25d26e64032021d07103de5324831825d00821b1491d90711492010c025825d26e6404a021d37321ed0106362825d000e4dcc84840199fb20e747ec8d3f00fe0062019c61d051608ca00ccd7d002a1b1413688271bc9005600680431fb201040198019001a010c020801500673f6402286d70066022c02d809b009e017c25b805d00fe025a04dc05d00be12dc04580970b56026c030807f054a05fc711409b80be12dc00f811b20d9025e05380ae8117017402f84b7007a001c1c0801f08da022c0b3809e8117038404b40338dae01147ec967d011646d401980a9015e026cb01807f1cd9026e04d80af9f22580c76b40a9814e16ac0548535070902a603f82a4814f3f247c88e390b46220c0308f288067011436b91b5014e01fc01982a4814f00cc7e4409f9dae026e03f8e0c812f0314152408b8dae01147ec805d9fa201fc7554045a992011436b805d299248ecb3e808b20da14d42d180972c5e3bd204bd3150259022eb179009011601c4788408b8db648ec19d831121fd01c613e84fd0286012202ed3cb03d2034a022c6d721dd010e00386d72119007e31e805a802b43d400a400d801a43d400a8019811217cc00ac0010349003e0008f82801b003400a805d003e017c243848300b600640078097007f01140dd85fc8033010c01f80712c064fc400c85fc80e3001c04c847d00624b24236824f0006026c038808b0b62000c469807f0f0a1b5c16e8e6d083a3aca04dc007013211f401892c901ca11b402d811d164201c47698023268a226c42080a9011a027c79440718702037a021c0710c3e003c0218020812f580c9f88096808b0e04714400f80be120c02d824f29924f2cb17800f259201140ea9236801f093c0079273041e17ec1944071807e01c204cc05b049e290c31e804d2272580c06a403b80064f3c469807f0f16027c70b401f802a007c838805d00060034003803b0042010c1538099013601fc416409b987e026c050d6030bf9026e61f915b00fe226c8ae80030136020404fc0610bf9026e9ed8e088103097400182ad1e6e1b6cb148e268077005400f805d001a532401d85fd010241c49e5809f2c5e026a04fc25d007a001c236866b0c661b14658409b84fa1e2c2f2803d000e1b1444386db08fe049c78a80d706050206838808108de3fea040d62f0102026c45c8899268a3b8204dc2ad299213ac12e805b27ca0474060900e807706b400f90710075012e02d811d0339007e02e967d002a000c006801f00e200cc02d809b013e012c04e807f009d012e8328f1100c213f40258f5c813f16c4001847500fe17f403096031c3e4f3c704409b8dae3efa019c05b023a00cc7ba809980fe099a045c07f1c1101c67dd804380fe0be200fc05d002a0034a6480710bfa001cb178513299210ccb3e805b00be04740a48483090e022c01882a1256a011418280430b82)) (q (ReplayFast.packedGroup 6 0x12041ad400784fa5962000c005000e000402e800b00f6314c04d804b001e1b04040400f800e1a9c000805d001601ec629800f010a00f4049804500b2011c04d804b0c2600a4268806f005619ec01085fd027602a404f8145010e18a44198537114201ac967806908da2c9c1468d06801f021401e8093008a003c13d8081011201bc015400f84fe0a040228089049e57fa005c00b000e0004032805d0026001c011800f008e00c4025808500020174353800700ca023c0228c530cf602a408084a7088600f407b925308da486c44f883b09b60224017841b252a00ac0ae96792bb603ec05f826500ad003e025800100ba110c01480770ac6005405280448017001c01e800100ca002c007802900ba021404380170a9e012c62a85630022011200bc00100ba001c03280138c5a041423686b118a5003e023800b8886001c000803100ba02140438c53007a156495c92c6800f0154032839c800b004c029400198a6003c01a8053001e001c03d80170002167402240018002005c01a8079008e00a421c931b0096021401e801b013a01440f98005004219ec0949679010e341c046846d29c2228c42881bd0015005e98d804b000200d403c80470c2602740449363008a0ea4177827b0cf62cc40548628801f001c0078001007a020403d80850d86013c36092ab0095003e040800f00a5001e000809d006e007411a825d049e02040258045002e0224626801d04ba012c11a824f008a005c04485e3010a00dc040803d088610dc00d809d0042001c0a092db0896225444d889f2cf244bc42080672212021c0c28624803b00dc2218437003602740408085003a01140138021000e05049f2804f005a11b4931825f2bb24d141ee807f112a226c44f80892ce244bc4208067010d009e00e8045010a00dc0408027005b013489c80fd01ea025a013c4a7088611b4931921b0c5a225444f847d225e20ec53f8089263a056403f88cb010d007604280370102110c04e8e81003a009c23e81e90062587496484b5007a548c10793670c0217c411487af02ca01ca013c03d148644d4079913925524d9c16a87af190100760108141003a01343f59139056500760108443013a001c740801b08da11f49a2803111364b24420808a802f129c2f1827b01d50046048959303d246641bd80112bea0872001c0390006005c87a4019a2f601ea00bc0172302003200bc0190002020c00a4013802e003e00e8001001e004c00e829f009e02dc36a804a803b314c01d401380fe00ec05d804504fe007401e8085001e018c00a8001016e0a4402585e10026008401685351072216c0138089012a02cc02785a125c60f5c11a82472212080489881e504424bc2013c2912536106c0f2955705a9004e05d8045001e01fc0318015016e012c2f08001052200ec13f803d010a12b43408687095e004c04480c900ba238c1018027010e079427d80af029a4904453845517de0df42e1929c80274a6ca7180ad083603fc0b2801303da07c4027887910a644c438681db01d21e6a031c0770077003c8bd800c805b011400e8021010a4b7c04f94fd00ba022409780f700c6021c05a9294804b017429b93ef010d003e03d800f002f00d4040400f801e00ec629800f802e028c007401780fa003e00780172c5e003200bc00d00320054343800f002e05a4b0180210112491414f8045009e17343db827d0221005e03f8015006a020400781692c064fc401085fd002e021c05594b2801f00d403d800f004a003c011c0750101003e00780b8803f014429b817d032d003e007801f001a020402e804500421794053401f801e003402e80bd0046001c016847d003e532404c402d8042021402d811d049e00f416b8299005a03cc058801508da4eec03f40bd80f6020405e8075004902f605d807b0c320204022805d001a402c05c91b50042029e96d8071112a226c2fe912f10824574a648061002a029c04340bba48a02e6000801900fb01f400a4075806e314a037c0752606142c95d815f018e01ba024c007009102de0918000816b171407b814725e600f495c92e48167027c8af80f08163095c26c805f05ba0b5c243848904de0a5498c8a3106b21f24b4282e7036d02be2a081b8815722d4a71912f1535023e0f488fb2bea023c04b4093849e07a4aff80931bf657d415f408b81ca022a04bcf93012d012613e8048815307b49bd40a789fa045a052d4eb0001028e156800080eb17fc28788dc8057057420d806300ea00aa04fc4ab2741015e10c805703b501ae41e912f00d604cc083409b88f61ac2033c051011a019c98940978cf64d5c9bd92ec80cf019c0fa409383d257d4049828d248d024e0f4811e811702ac47d4007800e032a00bc007002d0226003905e810f001c7a74085800e33da040c007219101fe00390c480f7001c83f406d800e3c1202ec0071e01014e00390ca809f001c866404b800e431a023c007214d01160038ffc8087001c7ff4041800e3b7a01cc0071d1100ce0078021800e430a00cc007206100560038fac801f46d4006cdcf000f001c0438038800f001c006800f010a0112007c00700860102006c007001a00d40688046800f00e40428039000e000c00080f8800f00e40428007007200540438018800f008401c8043000e29742bd800f00860034003800104ba01b49f28e7e8043) (q (ReplayFast.packedGroup 3 0x2426880510f16002c0228071004a001a005c019001e0014339800909a20144005962f0f1612a403680410a6a001a007c0b9001245eca64962f2796017c244868703d24c8c37b87050bbe1814128820f238e0b72004c015001e002400284d1230245ec04084a90ce6004400f8086802310dc03d400980120172007c0610112005409e800922f6003c05c854d007e01ec0248044801701c40058042801f4604040400b8a6a128c21b86730015002605c80a1001204f400a400980120052003c43710fa001a004c05b029e4604040808702fa001426884a90ce61e2c00488d5070200f48bd81670ce60114003807a8017) (ReplayFast.packedGroup 1 0x18005000200ca002c001001a46040408009000a532404440058032003c00286730952)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32737 : (runProg 6 (evenMask 217) (s32737,get4 s32737 0) p32737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h44 h56 h66 h68 h85 h86 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32737 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3281 56),(R Z7542 u104 104),(R u1 Z6 1)⟩,⟨Z906,Z4652,Z906,Z906⟩,⟨Z1629,Z5845,Z1629,Z1629⟩,⟨Z2585,Z7041,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z363 8),Z3591,(R Z7742 u104 104),(R u8 Z363 8)⟩,⟨Z1115,Z5150,Z1115,Z1115⟩,⟨(R u37 Z1888 37),(R Z6204 u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7137 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z618,Z3878,Z7842,Z618⟩,⟨Z1352,Z5377,Z1352,Z1352⟩,⟨(R Z2140 u44 44),(R Z6620 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2936 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z733,(R Z4324 u86 86),Z733,Z733⟩,⟨Z1500,(R Z5507 u86 86),Z1500,Z1500⟩,⟨Z2392,Z6941,Z2392,Z2392⟩,⟨Z3155,(R Z7426 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3315 u120 120),Z7646,(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z5057,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,Z6038,Z1649,Z1649⟩,⟨Z2639,Z7062,Z2639,Z2639⟩⟩,⟨⟨Z472,Z3642,Z7765,Z472⟩,⟨(R u85 Z1188 85),Z5177,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1909 37),Z6332,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R Z7157 u44 44) u108 108),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z673,Z4088,Z673,Z673⟩,⟨(R u91 Z1380 91),(R Z5421 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),Z6672,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2953 57),Z7289,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z771,Z4416,Z771,Z771⟩,⟨Z1516,Z5602,Z1516,Z1516⟩,⟨Z2435,Z6972,Z2435,Z2435⟩,⟨Z3197,Z7451,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3417,(R (R Z7669 u44 44) u108 108),(R u68 Z177 68)⟩,⟨Z1016,Z5085,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6088,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2658 56),Z7083,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z506 u66 66),Z3752,Z7793,(R Z506 u66 66)⟩,⟨(R u8 Z1213 8),(R Z5221 u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1960 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2860 56),Z7178,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z689,Z4164,Z689,Z689⟩,⟨(R u27 Z1397 27),(R Z5452 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),Z6895,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7341,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4488,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1545,Z5693,Z1545,Z1545⟩,⟨Z2471,Z6999,Z2471,Z2471⟩,⟨Z3233,(R (R Z7471 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3510,(R (R Z7712 u44 44) u108 108),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1037,Z5108,Z1037,Z1037⟩,⟨Z1799,Z6132,Z1799,Z1799⟩,⟨Z2688,Z7115,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R Z7814 u104 104),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5324 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u56 (R u8 Z2021 8) 56),Z6548,(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨(R u56 Z2876 56),(R (R Z7208 u44 44) u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z711,Z4244,Z711,Z711⟩,⟨(R u91 Z1430 91),(R Z5478 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2355,Z6914,Z2355,Z2355⟩,⟨(R Z3101 u108 108),(R (R Z7382 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z828 u72 72),Z4572,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),Z5776,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2554,(R (R Z7018 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3265,(R Z7504 u104 104),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R (R Z7548 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z913,Z4672,Z913,Z913⟩,⟨Z1634,Z5852,Z1634,Z1634⟩,⟨Z2590,(R (R Z7046 u44 44) u108 108),Z2590,Z2590⟩⟩,⟨⟨(R u8 Z373 8),Z3613,(R Z7747 u104 104),(R u8 Z373 8)⟩,⟨Z1173,Z5155,Z1173,Z1173⟩,⟨(R u101 Z1892 101),Z6248,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2754 56),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z643,Z3882,Z643,Z643⟩,⟨Z1356,Z5388,Z1356,Z1356⟩,⟨Z2160,(R Z6628 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R Z7269 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z753,(R Z4340 u86 86),Z753,Z753⟩,⟨Z1504,Z5552,Z1504,Z1504⟩,⟨Z2415,Z6945,Z2415,Z2415⟩,⟨Z3174,Z7432,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3321,(R Z7652 u104 104),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),Z5067,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6048,Z1653,Z1653⟩,⟨Z2645,Z7068,Z2645,Z2645⟩⟩,⟨⟨Z481,Z3668,(R Z7771 u104 104),Z481⟩,⟨Z1194,Z5184,Z1194,Z1194⟩,⟨(R u37 Z1913 37),Z6342,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u56 Z2811 56),Z7162,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z677,Z4116,Z677,Z677⟩,⟨(R u91 Z1384 91),(R Z5431 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2217 u108 108),Z6704,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7300 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z775,Z4432,Z775,Z775⟩,⟨Z1520,Z5623,Z1520,Z1520⟩,⟨Z2443,Z6976,Z2443,Z2443⟩,⟨Z3201,Z7458,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3434,Z7674,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1022,(R Z5089 u86 86),Z1022,Z1022⟩,⟨Z1735,Z6098,Z1735,Z1735⟩,⟨Z2662,(R Z7087 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R Z511 u66 66),Z3764,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z511 u66 66)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5283,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u37 Z1970 37),Z6484,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2864 56),Z7190,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z699,Z4184,Z699,Z699⟩,⟨(R u27 Z1401 27),(R Z5462 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),Z6899,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7350,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z806,Z4512,Z806,Z806⟩,⟨(R Z1550 u86 86),Z5707,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2485 u104 104),Z7005,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3245,Z7475,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3538,(R (R Z7716 u44 44) u108 108),(R u8 Z308 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5114,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨Z1815,(R (R Z6142 u44 44) u108 108),Z1815,Z1815⟩,⟨(R Z2695 u120 120),(R (R Z7121 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3860,(R (R Z7820 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5333,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u56 (R u8 Z2031 8) 56),Z6560,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R u56 Z2881 56),(R Z7230 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z715,Z4260,Z715,Z715⟩,⟨(R Z1469 u21 21),(R Z5487 u86 86),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2369,Z6922,Z2369,Z2369⟩,⟨(R u57 Z3106 57),Z7396,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4592,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1590 91),Z5795,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,Z7023,Z2568,Z2568⟩,⟨(R u56 Z3269 56),Z7510,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3300,Z7554,(R u65 Z27 65)⟩,⟨(R (R Z932 u66 66) u86 86),Z4692,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1641,Z5860,Z1641,Z1641⟩,⟨Z2594,Z7051,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z437 65),Z3619,(R (R Z7752 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u85 Z1178 85),Z5163,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1898 101),Z6296,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2766 56),(R Z7149 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z660,Z3886,Z660,Z660⟩,⟨(R u27 Z1364 27),Z5405,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2164 u108 108),(R (R Z6644 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z758,(R Z4360 u86 86),Z758,Z758⟩,⟨Z1508,Z5574,Z1508,Z1508⟩,⟨Z2424,(R Z6951 u104 104),Z2424,Z2424⟩,⟨Z3186,Z7440,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3341,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z982 91),(R Z5073 u86 86),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,Z6064,Z1657,Z1657⟩,⟨Z2649,(R Z7074 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z486,Z3716,(R (R Z7776 u44 44) u108 108),Z486⟩,⟨Z1203,Z5192,Z1203,Z1203⟩,⟨(R u101 Z1937 101),(R (R Z6374 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2845,Z7168,Z2845,Z2845⟩⟩,⟨⟨Z681,(R Z4132 u86 86),Z681,Z681⟩,⟨(R u91 Z1389 91),(R Z5438 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z6886,Z2222,Z2222⟩,⟨(R u121 Z2977 121),Z7308,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z784,Z4448,Z784,Z784⟩,⟨Z1529,Z5663,Z1529,Z1529⟩,⟨Z2450,Z6982,Z2450,Z2450⟩,⟨Z3205,(R Z7463 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3443,Z7683,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1028,(R Z5095 u86 86),Z1028,Z1028⟩,⟨(R Z1761 u66 66),Z6110,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u56 Z2666 56),Z7092,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3786,(R Z7804 u104 104),(R u91 Z541 91)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5312,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u37 Z1974 37),Z6520,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2868 56),(R Z7194 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z703,Z4204,Z703,Z703⟩,⟨(R u91 Z1422 91),(R Z5467 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z6903,Z2341,Z2341⟩,⟨(R Z3073 u44 44),(R Z7371 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z813,Z4528,Z813,Z813⟩,⟨(R u27 Z1554 27),Z5741,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),(R Z7010 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3252,Z7479,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3564,Z7728,(R (R Z349 u69 69) u72 72)⟩,⟨Z1107,Z5131,Z1107,Z1107⟩,⟨Z1821,Z6156,Z1821,Z1821⟩,⟨Z2700,Z7128,Z2700,Z2700⟩⟩,⟨⟨Z592,Z3864,(R (R Z7826 u44 44) u108 108),Z592⟩,⟨Z1329,Z5339,Z1329,Z1329⟩,⟨(R u121 Z2100 121),(R Z6572 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),Z7238,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z719,Z4280,Z719,Z719⟩,⟨Z1476,(R Z5492 u86 86),Z1476,Z1476⟩,⟨Z2377,Z6928,Z2377,Z2377⟩,⟨(R u121 Z3132 121),Z7402,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4612,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),Z5808,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z7032,Z2574,Z2574⟩,⟨(R u56 Z3273 56),(R Z7523 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3309,Z7640,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z936,Z4724,Z936,Z936⟩,⟨Z1645,Z5872,Z1645,Z1645⟩,⟨Z2626,Z7056,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z450 65),Z3635,Z7758,(R u65 Z450 65)⟩,⟨Z1183,Z5172,Z1183,Z1183⟩,⟨Z1905,(R Z6318 u104 104),Z1905,Z1905⟩,⟨Z2796,(R (R Z7153 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R Z669 u69 69),Z4068,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1374 27),Z5410,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2168,Z6660,Z2168,Z2168⟩,⟨(R u57 Z2949 57),Z7279,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z763,Z4380,Z763,Z763⟩,⟨Z1512,Z5589,Z1512,Z1512⟩,⟨Z2431,Z6956,Z2431,Z2431⟩,⟨Z3193,(R (R Z7446 u44 44) u108 108),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3378,(R Z7664 u104 104),(R u65 Z129 65)⟩,⟨(R Z1012 u4 4),Z5079,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6074 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2653 56),Z7078,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z497,Z3745,(R (R Z7781 u44 44) u108 108),Z497⟩,⟨(R u8 Z1209 8),(R Z5212 u86 86),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1941 101),Z6396,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2855 u120 120),Z7172,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,⟨(R u91 Z1393 91),(R Z5445 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z6891,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z7334,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z789,Z4468,Z789,Z789⟩,⟨Z1536,Z5677,Z1536,Z1536⟩,⟨(R Z2460 u44 44),(R Z6993 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3209,(R Z7467 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z272,Z3491,Z7694,Z272⟩,⟨(R u68 Z1032 68),(R Z5100 u86 86),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1773,Z6122,Z1773,Z1773⟩,⟨Z2681,(R Z7110 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R Z7810 u104 104),(R u91 Z550 91)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z5318 u86 86),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z1998 101),(R Z6538 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2872 56),Z7199,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z707,Z4224,Z707,Z707⟩,⟨(R u91 Z1426 91),(R Z5472 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2350,(R Z6909 u104 104),Z2350,Z2350⟩,⟨(R Z3077 u44 44),(R Z7376 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z822,Z4548,Z822,Z822⟩,⟨(R u27 Z1565 27),Z5755,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R Z7014 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3260,Z7484,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3572,Z7737,(R u8 Z356 8)⟩,⟨Z1111,Z5136,Z1111,Z1111⟩,⟨(R u68 Z1854 68),Z6168,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u101 Z2734 101),Z7132,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z603,Z3874,Z7836,Z603⟩,⟨Z1345,Z5360,Z1345,Z1345⟩,⟨Z2112,(R Z6606 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2932 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z723,Z4304,Z723,Z723⟩,⟨Z1483,(R Z5497 u86 86),Z1483,Z1483⟩,⟨Z2381,Z6936,Z2381,Z2381⟩,⟨(R u121 Z3142 121),Z7407,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,Z4628,Z896,Z896⟩,⟨Z1621,Z5816,Z1621,Z1621⟩,⟨Z2581,Z7036,Z2581,Z2581⟩,⟨Z3277,(R Z7531 u104 104),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3282 56),(R Z7543 u104 104),(R u1 Z9 1)⟩,⟨Z908,Z4656,Z908,Z908⟩,⟨Z1630,Z5846,Z1630,Z1630⟩,⟨Z2586,Z7042,Z2586,Z2586⟩⟩,⟨⟨(R u8 Z367 8),Z3596,(R Z7744 u104 104),(R u8 Z367 8)⟩,⟨Z1148,Z5151,Z1148,Z1148⟩,⟨(R u101 Z1889 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7138 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z621,Z3879,Z7849,Z621⟩,⟨Z1353,Z5379,Z1353,Z1353⟩,⟨Z2148,(R Z6622 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2937 121),(R Z7266 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z739,(R Z4328 u86 86),Z739,Z739⟩,⟨Z1501,(R Z5508 u86 86),Z1501,Z1501⟩,⟨Z2401,Z6942,Z2401,Z2401⟩,⟨Z3158,(R (R Z7427 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3316 u120 120),Z7648,(R u1 Z44 1)⟩,⟨(R u91 Z967 91),(R Z5058 u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,Z6040,Z1650,Z1650⟩,⟨Z2641,Z7064,Z2641,Z2641⟩⟩,⟨⟨Z475,Z3644,Z7766,Z475⟩,⟨(R u85 Z1189 85),Z5178,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1910 37),Z6336,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2804 u86 86),Z7159,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z674,Z4096,Z674,Z674⟩,⟨(R u91 Z1381 91),(R Z5424 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z6676,Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z7293,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z772,Z4420,Z772,Z772⟩,⟨Z1517,Z5606,Z1517,Z1517⟩,⟨Z2437,Z6973,Z2437,Z2437⟩,⟨Z3198,(R Z7453 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3418,(R (R Z7670 u44 44) u108 108),(R u68 Z187 68)⟩,⟨(R u68 Z1018 68),Z5086,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨(R u56 Z2659 56),Z7084,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R Z507 u66 66),Z3756,(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z507 u66 66)⟩,⟨(R u56 Z1214 56),Z5233,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1961 37),Z6472,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2861 56),(R Z7180 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z690,Z4168,Z690,Z690⟩,⟨(R u27 Z1398 27),(R Z5457 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z6896,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7343,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z796,Z4496,Z796,Z796⟩,⟨(R Z1547 u86 86),Z5695,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2477,Z7000,Z2477,Z2477⟩,⟨Z3234,(R (R Z7472 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3512,(R (R Z7713 u44 44) u108 108),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u85 Z1083 85),Z5109,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1801,Z6136,Z1801,Z1801⟩,⟨Z2689,Z7116,Z2689,Z2689⟩⟩,⟨⟨Z560,Z3854,(R Z7815 u104 104),Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5325 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u56 (R u8 Z2027 8) 56),Z6552,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨(R u56 Z2877 56),Z7212,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z712,Z4248,Z712,Z712⟩,⟨Z1446,(R Z5479 u86 86),Z1446,Z1446⟩,⟨Z2358,Z6917,Z2358,Z2358⟩,⟨(R Z3102 u108 108),Z7384,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z829 u72 72),Z4580,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1584 91),Z5777,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2557,(R (R Z7019 u44 44) u108 108),Z2557,Z2557⟩,⟨(R u56 Z3266 56),(R (R Z7505 u44 44) u108 108),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3293,(R (R Z7549 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z918,Z4676,Z918,Z918⟩,⟨Z1635,Z5854,Z1635,Z1635⟩,⟨Z2591,Z7047,Z2591,Z2591⟩⟩,⟨⟨Z406,Z3614,(R (R Z7748 u44 44) u108 108),Z406⟩,⟨(R u85 Z1175 85),Z5158,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1894 101),(R Z6262 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2755 56),(R Z7146 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z647,Z3883,Z647,Z647⟩,⟨Z1357,Z5389,Z1357,Z1357⟩,⟨Z2161,(R (R Z6630 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u121 Z2942 121),(R Z7270 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z754,(R Z4344 u86 86),Z754,Z754⟩,⟨Z1505,Z5556,Z1505,Z1505⟩,⟨Z2417,Z6947,Z2417,Z2417⟩,⟨Z3178,Z7435,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3327,(R (R Z7653 u44 44) u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z977 91),Z5070,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,Z6054,Z1654,Z1654⟩,⟨Z2646,Z7070,Z2646,Z2646⟩⟩,⟨⟨Z483,Z3670,(R Z7773 u104 104),Z483⟩,⟨Z1199,Z5185,Z1199,Z1199⟩,⟨(R u37 Z1914 37),Z6362,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u56 Z2813 56),Z7163,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z678,Z4120,Z678,Z678⟩,⟨(R u91 Z1385 91),(R Z5432 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2219 u108 108),Z6706,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),Z7301,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z776,Z4436,Z776,Z776⟩,⟨Z1524,Z5636,Z1524,Z1524⟩,⟨Z2444,Z6978,Z2444,Z2444⟩,⟨Z3202,Z7459,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3437,Z7675,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u68 Z1025 68),(R Z5090 u86 86),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1737,Z6100,Z1737,Z1737⟩,⟨Z2663,(R (R Z7088 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u27 Z518 27),Z3776,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u27 Z518 27)⟩,⟨(R u8 Z1218 8),Z5296,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1971 37),Z6488,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2865 56),Z7191,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z700,Z4188,Z700,Z700⟩,⟨(R u27 Z1403 27),(R Z5463 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z6900,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7354 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z807,Z4516,Z807,Z807⟩,⟨(R Z1551 u86 86),Z5735,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7007,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3246,Z7476,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z326,Z3539,(R (R Z7717 u44 44) u108 108),Z326⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5126,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨Z1817,Z6148,Z1817,Z1817⟩,⟨Z2697,Z7122,Z2697,Z2697⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3861,(R (R Z7821 u44 44) u108 108),(R (R Z589 u4 4) u44 44)⟩,⟨Z1307,Z5334,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z6562,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2884 56),(R (R Z7231 u44 44) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z716,Z4264,Z716,Z716⟩,⟨Z1470,(R Z5488 u86 86),Z1470,Z1470⟩,⟨Z2371,(R Z6924 u104 104),Z2371,Z2371⟩,⟨(R u57 Z3112 57),Z7399,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4596,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),Z5796,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2570,Z7024,Z2570,Z2570⟩,⟨Z3270,Z7512,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3302,Z7559,(R u65 Z31 65)⟩,⟨(R Z933 u66 66),Z4700,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1642,Z5861,Z1642,Z1642⟩,⟨Z2600,Z7052,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R (R Z7753 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1180,Z5164,Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z6302,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2768 56),(R Z7150 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z665 u69 69),Z4052,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1365 27),Z5406,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2165 u108 108),(R (R Z6646 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2946,(R (R Z7275 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z759,(R Z4364 u86 86),Z759,Z759⟩,⟨Z1509,Z5579,Z1509,Z1509⟩,⟨Z2427,(R (R Z6952 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3187,Z7442,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3372,(R Z7661 u104 104),(R u65 Z125 65)⟩,⟨Z985,Z5074,Z985,Z985⟩,⟨Z1658,Z6068,Z1658,Z1658⟩,⟨Z2650,(R (R Z7075 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨Z488,Z3722,(R (R Z7777 u44 44) u108 108),Z488⟩,⟨(R u8 Z1204 8),Z5194,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1938 101),(R (R Z6376 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2850,Z7169,Z2850,Z2850⟩⟩,⟨⟨Z682,Z4136,Z682,Z682⟩,⟨(R u91 Z1390 91),(R Z5441 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6887,Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z7309,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4452,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1530,Z5670,Z1530,Z1530⟩,⟨Z2451,(R (R Z6985 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3206,(R Z7464 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3445,Z7685,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u68 Z1029 68),(R Z5096 u86 86),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1762 u66 66),Z6112,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2675,Z7093,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z544 91),Z3787,(R Z7806 u104 104),(R u91 Z544 91)⟩,⟨Z1232,(R Z5315 u86 86),Z1232,Z1232⟩,⟨(R u101 Z1995 101),Z6522,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2869 56),(R (R Z7195 u44 44) u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z704,Z4208,Z704,Z704⟩,⟨(R u91 Z1423 91),(R Z5468 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z6905,Z2342,Z2342⟩,⟨Z3074,(R Z7373 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z815,Z4532,Z815,Z815⟩,⟨(R u27 Z1559 27),Z5750,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),(R Z7011 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3257,Z7480,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3566,(R Z7733 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨Z1108,Z5132,Z1108,Z1108⟩,⟨Z1824,Z6158,Z1824,Z1824⟩,⟨(R u37 Z2703 37),(R Z7129 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u68 Z593 68),Z3866,(R (R Z7827 u44 44) u108 108),(R u68 Z593 68)⟩,⟨Z1330,Z5354,Z1330,Z1330⟩,⟨(R u121 Z2102 121),(R (R Z6576 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2923 57),Z7242,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z720,Z4288,Z720,Z720⟩,⟨Z1477,(R Z5493 u86 86),Z1477,Z1477⟩,⟨Z2378,Z6932,Z2378,Z2378⟩,⟨(R u121 Z3136 121),(R Z7403 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z883,Z4616,Z883,Z883⟩,⟨(R u91 Z1598 91),Z5809,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2578,Z7033,Z2578,Z2578⟩,⟨Z3274,(R (R Z7524 u44 44) u108 108),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3311 u120 120),Z7643,(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z4728,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,Z6030,Z1646,Z1646⟩,⟨Z2627,Z7057,Z2627,Z2627⟩⟩,⟨⟨Z455,Z3637,Z7762,Z455⟩,⟨Z1184,Z5173,Z1184,Z1184⟩,⟨(R u37 Z1906 37),(R Z6320 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2800 u120 120),(R (R Z7154 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z4072,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1377 27),Z5411,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2169 u108 108),Z6662,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2950 57),Z7280,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z764,Z4392,Z764,Z764⟩,⟨Z1513,Z5596,Z1513,Z1513⟩,⟨Z2432,Z6957,Z2432,Z2432⟩,⟨Z3194,Z7447,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,(R Z7665 u104 104),(R u65 Z130 65)⟩,⟨(R Z1013 u4 4),Z5081,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6076 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2654 56),Z7079,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z498,Z3746,Z7785,Z498⟩,⟨(R u56 Z1210 56),(R Z5214 u86 86),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1957 u104 104),(R Z6462 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2856 u120 120),Z7173,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z686,Z4152,Z686,Z686⟩,⟨Z1394,(R Z5447 u86 86),Z1394,Z1394⟩,⟨(R u101 Z2304 101),Z6892,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4472,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1538,Z5678,Z1538,Z1538⟩,⟨(R Z2461 u44 44),(R (R Z6994 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3210,(R (R Z7468 u44 44) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z3495,Z7696,(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,⟨Z1033,(R Z5101 u86 86),Z1033,Z1033⟩,⟨Z1787,Z6124,Z1787,Z1787⟩,⟨Z2682,(R (R Z7111 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z554 91),Z3823,(R Z7811 u104 104),(R u91 Z554 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5320 u86 86),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z1999 101),(R Z6540 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2873 56),Z7200,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z708,Z4228,Z708,Z708⟩,⟨(R u91 Z1427 91),(R Z5474 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2351,(R (R Z6910 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3096,(R (R Z7377 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z824 u72 72),Z4552,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1566 27),Z5760,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,(R Z7015 u104 104),Z2537,Z2537⟩,⟨Z3262,Z7488,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3575,Z7738,(R u8 Z357 8)⟩,⟨Z1112,Z5137,Z1112,Z1112⟩,⟨(R u68 Z1860 68),Z6176,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7133,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u68 Z605 68),Z3875,Z7837,(R u68 Z605 68)⟩,⟨Z1347,Z5361,Z1347,Z1347⟩,⟨Z2117,(R Z6614 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2933 121),Z7251,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,Z4308,Z724,Z724⟩,⟨(R u85 Z1487 85),(R Z5500 u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2382,(R Z6938 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7408,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z898,Z4640,Z898,Z898⟩,⟨Z1622,Z5821,Z1622,Z1622⟩,⟨Z2582,Z7037,Z2582,Z2582⟩,⟨(R u56 Z3278 56),(R (R Z7532 u44 44) u108 108),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R Z7544 u104 104),(R u1 Z10 1)⟩,⟨Z909,Z4664,Z909,Z909⟩,⟨Z1631,Z5850,Z1631,Z1631⟩,⟨Z2588,Z7044,Z2588,Z2588⟩⟩,⟨⟨(R u8 Z368 8),Z3603,(R Z7745 u104 104),(R u8 Z368 8)⟩,⟨(R Z1170 u21 21),Z5152,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1890 101),Z6222,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7139,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z640,Z3880,Z7851,Z640⟩,⟨Z1354,Z5383,Z1354,Z1354⟩,⟨Z2150,(R Z6624 u104 104),Z2150,Z2150⟩,⟨(R u121 Z2939 121),(R Z7267 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z751,(R Z4332 u86 86),Z751,Z751⟩,⟨Z1502,Z5530,Z1502,Z1502⟩,⟨Z2406,Z6943,Z2406,Z2406⟩,⟨Z3172,Z7430,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,Z7649,(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z5065,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,Z6042,Z1651,Z1651⟩,⟨Z2642,Z7066,Z2642,Z2642⟩⟩,⟨⟨Z478,Z3661,Z7767,Z478⟩,⟨(R u85 Z1190 85),Z5180,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1911 37),Z6338,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7160,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z675,Z4104,Z675,Z675⟩,⟨(R u91 Z1382 91),(R Z5425 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2211,Z6692,Z2211,Z2211⟩,⟨(R u57 Z2955 57),Z7296,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z773,Z4424,Z773,Z773⟩,⟨Z1518,Z5610,Z1518,Z1518⟩,⟨Z2438,(R Z6974 u104 104),Z2438,Z2438⟩,⟨Z3199,(R (R Z7454 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3432,(R (R Z7671 u44 44) u108 108),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1019,Z5087,Z1019,Z1019⟩,⟨Z1726,Z6092,Z1726,Z1726⟩,⟨(R u56 Z2660 56),Z7085,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z509 u66 66),Z3762,(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z509 u66 66)⟩,⟨(R u8 Z1215 8),Z5272,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1962 37),Z6480,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2862 56),(R (R Z7181 u44 44) u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z691,Z4172,Z691,Z691⟩,⟨(R u27 Z1399 27),(R Z5458 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z6897,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7347,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4504,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1548 u86 86),Z5700,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7001 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3236,(R (R Z7473 u44 44) u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z300,Z3515,(R (R Z7714 u44 44) u108 108),Z300⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5112,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨Z1813,(R Z6138 u104 104),Z1813,Z1813⟩,⟨Z2693,Z7118,Z2693,Z2693⟩⟩,⟨⟨Z565,Z3858,(R Z7817 u104 104),Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5328,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u8 Z2029 8),Z6556,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u56 Z2878 56),Z7228,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z713,Z4252,Z713,Z713⟩,⟨Z1447,(R Z5480 u86 86),Z1447,Z1447⟩,⟨Z2367,Z6920,Z2367,Z2367⟩,⟨(R Z3103 u108 108),Z7385,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z830,Z4584,Z830,Z830⟩,⟨(R u91 Z1585 91),Z5780,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,(R (R Z7020 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3267,Z7506,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R (R Z7550 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z924,Z4684,Z924,Z924⟩,⟨Z1636,Z5855,Z1636,Z1636⟩,⟨Z2592,Z7049,Z2592,Z2592⟩⟩,⟨⟨(R u1 Z411 1),Z3615,(R (R Z7750 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u85 Z1176 85),Z5159,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1895 101),Z6280,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,(R Z7147 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z650,Z3884,Z650,Z650⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨Z2162,(R (R Z6638 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2943 121),(R Z7271 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z755,(R Z4348 u86 86),Z755,Z755⟩,⟨Z1506,Z5557,Z1506,Z1506⟩,⟨Z2418,Z6948,Z2418,Z2418⟩,⟨Z3180,(R (R Z7437 u44 44) u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3337,Z7654,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z979 91),Z5071,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1655,Z6056,Z1655,Z1655⟩,⟨Z2647,Z7071,Z2647,Z2647⟩⟩,⟨⟨Z484,Z3708,(R Z7774 u104 104),Z484⟩,⟨Z1201,Z5190,Z1201,Z1201⟩,⟨(R u37 Z1915 37),(R Z6370 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u56 Z2815 56),Z7165,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z679,Z4124,Z679,Z679⟩,⟨(R u91 Z1387 91),(R Z5436 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2220 u108 108),Z6712,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),Z7303,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z777,Z4440,Z777,Z777⟩,⟨Z1526,Z5641,Z1526,Z1526⟩,⟨Z2445,Z6979,Z2445,Z2445⟩,⟨Z3203,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3439,Z7676,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1026,(R Z5092 u86 86),Z1026,Z1026⟩,⟨Z1752,Z6102,Z1752,Z1752⟩,⟨(R u56 Z2664 56),Z7089,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3780,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u27 Z522 27)⟩,⟨(R u56 Z1219 56),Z5297,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1972 37),Z6496,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2866 56),Z7192,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z701,(R Z4196 u86 86),Z701,Z701⟩,⟨(R u27 Z1404 27),(R Z5464 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,Z6901,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7362 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z809,Z4520,Z809,Z809⟩,⟨(R Z1552 u86 86),Z5736,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7008,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3247,Z7477,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3543,Z7719,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5128,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1818,Z6152,Z1818,Z1818⟩,⟨(R Z2698 u120 120),Z7124,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3862,(R (R Z7822 u44 44) u108 108),(R (R Z590 u4 4) u44 44)⟩,⟨Z1319,Z5337,Z1319,Z1319⟩,⟨(R u121 Z2093 121),Z6564,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2885 56),Z7232,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z717,Z4268,Z717,Z717⟩,⟨(R Z1473 u21 21),(R Z5489 u86 86),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2374,(R (R Z6925 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3116 57),Z7400,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4600,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1592 91),Z5800,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,Z7030,Z2571,Z2571⟩,⟨Z3271,(R (R Z7515 u44 44) u108 108),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3303,Z7561,(R u65 Z32 65)⟩,⟨(R (R Z934 u66 66) u86 86),Z4704,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨Z1643,Z5866,Z1643,Z1643⟩,⟨Z2616,Z7053,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z443 65),Z3632,Z7755,(R u65 Z443 65)⟩,⟨Z1181,Z5165,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z6304,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,(R Z7151 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z666 u69 69),Z4060,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1371 27),Z5407,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2166 u108 108),(R (R Z6648 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7276 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z760,(R Z4368 u86 86),Z760,Z760⟩,⟨Z1510,Z5584,Z1510,Z1510⟩,⟨Z2429,Z6953,Z2429,Z2429⟩,⟨Z3188,Z7444,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,(R Z7662 u104 104),(R u65 Z126 65)⟩,⟨Z989,Z5076,Z989,Z989⟩,⟨Z1659,(R Z6070 u104 104),Z1659,Z1659⟩,⟨Z2651,Z7076,Z2651,Z2651⟩⟩,⟨⟨Z489,Z3742,(R (R Z7778 u44 44) u108 108),Z489⟩,⟨(R u56 Z1205 56),Z5199,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1939 101),Z6388,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2853 u120 120),Z7170,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z683,Z4140,Z683,Z683⟩,⟨(R u91 Z1391 91),(R Z5443 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),Z6889,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),(R Z7312 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4460,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1532,Z5672,Z1532,Z1532⟩,⟨Z2455,Z6986,Z2455,Z2455⟩,⟨Z3207,(R Z7465 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z247,Z3446,(R (R Z7690 u44 44) u108 108),Z247⟩,⟨Z1030,(R Z5097 u86 86),Z1030,Z1030⟩,⟨(R Z1763 u66 66),Z6114,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2676,Z7108,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z546 91),Z3810,(R Z7807 u104 104),(R u91 Z546 91)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5316 u86 86),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u101 Z1996 101),Z6528,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2870 56),Z7196,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z705,Z4212,Z705,Z705⟩,⟨(R u91 Z1424 91),(R Z5470 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z6906,Z2345,Z2345⟩,⟨(R Z3075 u44 44),(R Z7374 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z816,Z4536,Z816,Z816⟩,⟨(R u27 Z1560 27),Z5751,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),(R Z7012 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3258,Z7481,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3568,(R (R Z7734 u44 44) u108 108),(R Z352 u69 69)⟩,⟨Z1109,Z5133,Z1109,Z1109⟩,⟨Z1830,Z6160,Z1830,Z1830⟩,⟨(R u101 Z2729 101),(R (R Z7130 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u68 Z596 68),Z3868,(R (R Z7830 u44 44) u108 108),(R u68 Z596 68)⟩,⟨Z1331,Z5357,Z1331,Z1331⟩,⟨(R u121 Z2106 121),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z7244,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z721,Z4292,Z721,Z721⟩,⟨(R u85 Z1481 85),(R Z5494 u86 86),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2379,Z6934,Z2379,Z2379⟩,⟨(R u121 Z3137 121),(R (R Z7404 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z888,Z4620,Z888,Z888⟩,⟨Z1606,Z5814,Z1606,Z1606⟩,⟨Z2579,Z7034,Z2579,Z2579⟩,⟨(R u56 Z3275 56),Z7525,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3312 u120 120),(R Z7644 u104 104),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4732,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,Z6032,Z1647,Z1647⟩,⟨Z2630,(R Z7060 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z459,Z3639,Z7763,Z459⟩,⟨(R u85 Z1186 85),Z5175,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1907 37),(R (R Z6324 u44 44) u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7155 u44 44) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z671,Z4076,Z671,Z671⟩,⟨(R u91 Z1378 91),Z5417,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z6664,Z2170,Z2170⟩,⟨(R u57 Z2951 57),Z7286,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z765,Z4396,Z765,Z765⟩,⟨Z1514,Z5599,Z1514,Z1514⟩,⟨Z2433,Z6958,Z2433,Z2433⟩,⟨Z3195,Z7448,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3382,(R (R Z7667 u44 44) u108 108),(R u68 Z175 68)⟩,⟨(R Z1014 u4 4),Z5082,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6080,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2655,Z7080,Z2655,Z2655⟩⟩,⟨⟨Z501,Z3749,Z7789,Z501⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5215 u86 86),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1958,(R Z6464 u104 104),Z1958,Z1958⟩,⟨(R Z2857 u120 120),Z7176,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z687,Z4156,Z687,Z687⟩,⟨(R u27 Z1395 27),(R Z5448 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),(R Z6893 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2998,Z7337,Z2998,Z2998⟩⟩,⟨⟨(R u8 Z792 8),Z4480,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1539,Z5685,Z1539,Z1539⟩,⟨Z2464,Z6995,Z2464,Z2464⟩,⟨Z3211,(R (R Z7469 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3508,(R (R Z7698 u44 44) u108 108),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1034 68),Z5103,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1788,Z6126,Z1788,Z1788⟩,⟨Z2683,Z7112,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R Z7812 u104 104),(R u91 Z555 91)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R Z5321 u86 86),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z2000 101),(R (R Z6542 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2874 56),Z7203,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z709,Z4232,Z709,Z709⟩,⟨(R u91 Z1428 91),(R Z5475 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2353,Z6911,Z2353,Z2353⟩,⟨(R Z3099 u108 108),(R (R Z7379 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z825 u72 72),Z4564,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1571 27),Z5768,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R (R Z7016 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3263,Z7501,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3577,Z7739,(R u8 Z361 8)⟩,⟨Z1113,Z5147,Z1113,Z1113⟩,⟨(R (R Z1865 u104 104) u108 108),Z6188,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 Z2738 101),Z7134,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u68 Z608 68),Z3876,Z7838,(R u68 Z608 68)⟩,⟨Z1350,Z5366,Z1350,Z1350⟩,⟨Z2135,(R Z6616 u104 104),Z2135,Z2135⟩,⟨(R u121 Z2934 121),(R Z7257 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z726,Z4312,Z726,Z726⟩,⟨(R u85 Z1493 85),(R Z5501 u86 86),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2388,(R (R Z6939 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z7409,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z901,Z4644,Z901,Z901⟩,⟨Z1626,Z5837,Z1626,Z1626⟩,⟨Z2583,Z7038,Z2583,Z2583⟩,⟨(R u56 Z3279 56),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3284 56),(R Z7545 u104 104),(R u1 Z15 1)⟩,⟨Z911,Z4668,Z911,Z911⟩,⟨Z1632,Z5851,Z1632,Z1632⟩,⟨Z2589,(R Z7045 u104 104),Z2589,Z2589⟩⟩,⟨⟨(R u8 Z369 8),Z3604,(R Z7746 u104 104),(R u8 Z369 8)⟩,⟨(R Z1172 u21 21),Z5154,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z1891 101),Z6224,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,Z7141,Z2753,Z2753⟩⟩,⟨⟨Z642,Z3881,Z642,Z642⟩,⟨Z1355,Z5385,Z1355,Z1355⟩,⟨Z2152,(R Z6626 u104 104),Z2152,Z2152⟩,⟨(R u121 Z2940 121),(R Z7268 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z752,(R Z4336 u86 86),Z752,Z752⟩,⟨Z1503,Z5535,Z1503,Z1503⟩,⟨Z2414,Z6944,Z2414,Z2414⟩,⟨Z3173,Z7431,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z7650,Z88⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,Z6044,Z1652,Z1652⟩,⟨Z2644,Z7067,Z2644,Z2644⟩⟩,⟨⟨Z480,Z3666,(R (R (R Z7769 u44 44) u104 104) u108 108),Z480⟩,⟨Z1193,Z5181,Z1193,Z1193⟩,⟨(R u37 Z1912 37),Z6340,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2806,Z7161,Z2806,Z2806⟩⟩,⟨⟨Z676,Z4112,Z676,Z676⟩,⟨(R u91 Z1383 91),(R Z5426 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2214,Z6696,Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R Z7299 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z774,Z4428,Z774,Z774⟩,⟨Z1519,Z5611,Z1519,Z1519⟩,⟨Z2439,(R (R Z6975 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3200,Z7455,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3433,(R (R Z7672 u44 44) u108 108),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u68 Z1021 68),(R Z5088 u86 86),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1734,Z6096,Z1734,Z1734⟩,⟨Z2661,Z7086,Z2661,Z2661⟩⟩,⟨⟨(R Z510 u66 66),Z3763,(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z510 u66 66)⟩,⟨(R u56 Z1216 56),Z5282,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1969 37),Z6482,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2863 56),Z7182,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z698,Z4180,Z698,Z698⟩,⟨(R u27 Z1400 27),(R Z5461 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),Z6898,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7349,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z804,Z4508,Z804,Z804⟩,⟨Z1549,Z5705,Z1549,Z1549⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7002 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3239,Z7474,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3536,(R (R Z7715 u44 44) u108 108),(R u8 Z305 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5113,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨Z1814,(R Z6140 u104 104),Z1814,Z1814⟩,⟨(R Z2694 u120 120),Z7119,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3859,(R (R Z7818 u44 44) u108 108),(R (R Z587 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5331,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z6558,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R u56 Z2879 56),Z7229,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z714,(R Z4256 u86 86),Z714,Z714⟩,⟨Z1450,(R Z5481 u86 86),Z1450,Z1450⟩,⟨Z2368,Z6921,Z2368,Z2368⟩,⟨Z3105,Z7394,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),Z4588,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5788,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,(R (R Z7021 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3268,Z7509,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R (R Z7551 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R (R Z930 u66 66) u86 86),Z4688,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨Z1640,Z5856,Z1640,Z1640⟩,⟨Z2593,Z7050,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R (R Z7751 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u85 Z1177 85),Z5162,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1896 101),Z6288,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2764 56),(R Z7148 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z656,Z3885,Z656,Z656⟩,⟨(R u27 Z1363 27),Z5403,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2163,(R (R Z6640 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u121 Z2944 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z757,(R Z4352 u86 86),Z757,Z757⟩,⟨Z1507,Z5570,Z1507,Z1507⟩,⟨Z2420,Z6949,Z2420,Z2420⟩,⟨Z3181,Z7438,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3339,Z7656,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z980 91),Z5072,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1656,Z6060,Z1656,Z1656⟩,⟨(R u56 Z2648 56),Z7072,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z485,Z3715,(R Z7775 u104 104),Z485⟩,⟨Z1202,Z5191,Z1202,Z1202⟩,⟨(R u101 Z1936 101),(R Z6372 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2824,Z7167,Z2824,Z2824⟩⟩,⟨⟨Z680,Z4128,Z680,Z680⟩,⟨(R u91 Z1388 91),(R Z5437 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2221 u108 108),Z6884,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),Z7305,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4444,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1527,Z5661,Z1527,Z1527⟩,⟨Z2449,Z6980,Z2449,Z2449⟩,⟨Z3204,(R Z7462 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3441,Z7682,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1027 68),(R Z5093 u86 86),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1760 u66 66),Z6104,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u56 Z2665 56),Z7091,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3784,(R Z7803 u104 104),(R u27 Z531 27)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5305,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u37 Z1973 37),Z6512,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2867 56),Z7193,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z702,Z4200,Z702,Z702⟩,⟨(R u91 Z1421 91),(R Z5466 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,Z6902,Z2339,Z2339⟩,⟨Z3052,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z810,Z4524,Z810,Z810⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R u57 Z2490 57),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,Z7478,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3563,Z7720,(R (R Z348 u69 69) u72 72)⟩,⟨Z1106,Z5129,Z1106,Z1106⟩,⟨Z1819,Z6154,Z1819,Z1819⟩,⟨(R Z2699 u120 120),Z7126,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3863,(R (R Z7823 u44 44) u108 108),(R (R Z591 u4 4) u44 44)⟩,⟨Z1324,Z5338,Z1324,Z1324⟩,⟨(R u121 Z2096 121),(R Z6570 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z7236,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z718,Z4272,Z718,Z718⟩,⟨(R u85 Z1475 85),(R Z5491 u86 86),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2376,Z6926,Z2376,Z2376⟩,⟨(R u57 Z3118 57),Z7401,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z872 65),Z4604,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1596 91),Z5805,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z7031,Z2573,Z2573⟩,⟨(R u56 Z3272 56),Z7519,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3306,(R (R Z7636 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R (R Z935 u66 66) u86 86),Z4708,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨Z1644,Z5868,Z1644,Z1644⟩,⟨Z2618,Z7054,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z447 65),Z3633,Z7756,(R u65 Z447 65)⟩,⟨Z1182,Z5171,Z1182,Z1182⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6308,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2778,(R (R Z7152 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R Z668 u69 69),(R Z4064 u86 86),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1372 27),Z5409,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2167 u108 108),(R (R Z6652 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7277 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z761,Z4372,Z761,Z761⟩,⟨Z1511,Z5587,Z1511,Z1511⟩,⟨Z2430,Z6955,Z2430,Z2430⟩,⟨Z3192,(R Z7445 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3376,(R Z7663 u104 104),(R u65 Z127 65)⟩,⟨Z1011,Z5077,Z1011,Z1011⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6072 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2652 56),Z7077,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z491,Z3743,(R (R Z7780 u44 44) u108 108),Z491⟩,⟨(R u8 Z1207 8),Z5205,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1940 101),Z6390,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2854 u120 120),Z7171,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z684,Z4144,Z684,Z684⟩,⟨(R u91 Z1392 91),(R Z5444 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),Z6890,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),Z7332,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4464,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1533,Z5673,Z1533,Z1533⟩,⟨(R Z2458 u44 44),Z6988,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3208,(R Z7466 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3449,Z7691,(R u8 Z261 8)⟩,⟨(R u68 Z1031 68),(R Z5099 u86 86),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1765,Z6116,Z1765,Z1765⟩,⟨Z2677,Z7109,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z548 91),Z3813,(R Z7808 u104 104),(R u91 Z548 91)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R Z5317 u86 86),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z1997 101),Z6536,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2871 56),Z7198,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z706,Z4220,Z706,Z706⟩,⟨(R u91 Z1425 91),(R Z5471 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,Z6907,Z2348,Z2348⟩,⟨(R Z3076 u44 44),(R Z7375 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z819,Z4544,Z819,Z819⟩,⟨(R u27 Z1564 27),Z5752,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2525 121),(R Z7013 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3259,Z7482,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3570,Z7735,(R u8 Z355 8)⟩,⟨Z1110,Z5135,Z1110,Z1110⟩,⟨(R u68 Z1848 68),Z6166,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u101 Z2732 101),Z7131,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u68 Z602 68),Z3873,Z7835,(R u68 Z602 68)⟩,⟨Z1344,Z5358,Z1344,Z1344⟩,⟨(R u121 Z2109 121),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),(R Z7249 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z722,Z4296,Z722,Z722⟩,⟨(R u85 Z1482 85),(R Z5496 u86 86),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2380,Z6935,Z2380,Z2380⟩,⟨(R u121 Z3138 121),Z7405,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,Z4624,Z894,Z894⟩,⟨Z1620,Z5815,Z1620,Z1620⟩,⟨Z2580,Z7035,Z2580,Z2580⟩,⟨Z3276,Z7528,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3314 u120 120),(R (R Z7645 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),(R Z4960 u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,Z6036,Z1648,Z1648⟩,⟨Z2632,(R (R Z7061 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z471,Z3641,Z7764,Z471⟩,⟨(R u85 Z1187 85),Z5176,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1908 37),Z6328,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R Z7156 u44 44) u108 108),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z672,Z4080,Z672,Z672⟩,⟨(R u91 Z1379 91),(R Z5420 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),Z6670,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),Z7288,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,Z4412,Z768,Z768⟩,⟨Z1515,Z5601,Z1515,Z1515⟩,⟨Z2434,Z6971,Z2434,Z2434⟩,⟨Z3196,Z7450,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3415,(R (R Z7668 u44 44) u108 108),(R u68 Z176 68)⟩,⟨(R Z1015 u4 4),Z5083,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6084,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,Z7081,Z2656,Z2656⟩⟩,⟨⟨Z504,Z3750,Z7791,Z504⟩,⟨Z1212,(R Z5216 u86 86),Z1212,Z1212⟩,⟨(R u37 Z1959 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z7177,Z2858,Z2858⟩⟩,⟨⟨Z688,Z4160,Z688,Z688⟩,⟨(R u27 Z1396 27),(R Z5451 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),(R (R Z6894 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7339,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4484,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1542,Z5691,Z1542,Z1542⟩,⟨Z2465,Z6998,Z2465,Z2465⟩,⟨Z3219,(R (R Z7470 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z3509,(R (R (R Z7705 u44 44) u104 104) u108 108),(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u68 Z1035 68),Z5106,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1797,Z6128,Z1797,Z1797⟩,⟨Z2687,Z7114,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R Z7813 u104 104),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5322 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2009 u104 104),(R (R Z6544 u44 44) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 Z2875 56),(R Z7207 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z710,Z4236,Z710,Z710⟩,⟨(R u91 Z1429 91),(R Z5476 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2354,Z6913,Z2354,Z2354⟩,⟨Z3100,(R (R Z7380 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R Z827 u72 72),Z4568,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1572 27),Z5774,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2553,(R (R Z7017 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3264,Z7502,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3589,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u8 Z362 8)⟩,⟨Z1114,Z5148,Z1114,Z1114⟩,⟨(R u37 Z1885 37),(R Z6202 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),Z7136,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z614 u108 108),Z3877,Z7839,(R Z614 u108 108)⟩,⟨Z1351,Z5376,Z1351,Z1351⟩,⟨(R Z2138 u44 44),(R Z6618 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2935 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,(R Z4320 u86 86),Z728,Z728⟩,⟨Z1496,(R Z5506 u86 86),Z1496,Z1496⟩,⟨Z2389,Z6940,Z2389,Z2389⟩,⟨(R u121 Z3150 121),Z7424,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z905,Z4648,Z905,Z905⟩,⟨Z1628,Z5841,Z1628,Z1628⟩,⟨Z2584,Z7039,Z2584,Z2584⟩,⟨Z3280,(R Z7541 u104 104),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32737 ok32737)
