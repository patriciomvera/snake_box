import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s35295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 5682263785514463297550) (lf 57349)) (node (lf 125905424130181) (lf 878304193193394216) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151800) (lf 9298167905236374257692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425509) (lf 9150621011627589025888) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 92919001325701) (lf 3162411) (lf 8707601874500905631764) (lf 92919001325701)) (node (lf 59927477723173) (lf 954870335869190202) (lf 59927477723173) (lf 59927477723173)) (node (lf 761933) (lf 7822320299542938452008) (lf 761933) (lf 761933)) (node (lf 16846282987) (lf 98416223518740) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 3440987) (lf 15570108504) (lf 99516071190661)) (node (lf 466967) (lf 1135032463510175844) (lf 466967) (lf 466967)) (node (lf 103367511432038939215052822) (lf 8412670155297269645356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056419) (lf 1044943977214443590) (lf 2056419) (lf 2056419))) (node (node (lf 51129237020685) (lf 878294296514854936) (lf 1153042459476590680) (lf 51129237020685)) (node (lf 35738221977645) (lf 9371657643955939688476) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053652125) (lf 9298023803242437673012) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727732019261) (lf 8707854069482969071624) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1597575) (lf 3260675) (lf 9530179598) (lf 1597575)) (node (lf 11342766215) (lf 837764098019508268) (lf 11342766215) (lf 11342766215)) (node (lf 12027664488512367419398) (lf 7379472335485979164702) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 108203214782563847118798886) (lf 12013600776) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3020136461) (lf 3408183) (lf 108861986488346) (lf 3020136461)) (node (lf 61026049810447) (lf 1026927930309902400) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449731087) (lf 9371954888128416448552) (lf 7449731087) (lf 7449731087)) (node (lf 15906676909) (lf 13288128563) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671562903) (lf 3457381) (lf 130857722298476) (lf 10671562903)) (node (lf 1368215) (lf 7379454317788934766616) (lf 1368215) (lf 1368215)) (node (lf 66526963769429) (lf 9150620983040286703660) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564533) (lf 1062977067421630568) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730829) (lf 756690508633669660) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 7084324429206577840156) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 8412670166292385923136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067049149) (lf 8559955859918876213260) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 172037) (lf 3326221) (lf 8117459183229922230286) (lf 172037)) (node (lf 128104447402149) (lf 1135014320024813612) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 6862963506918730334248) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 806234502648332300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574514024582) (lf 3440961) (lf 120957285662756) (lf 7600842271574514024582)) (node (lf 368681) (lf 1144024269602144328) (lf 368681) (lf 368681)) (node (lf 1843401) (lf 9297942734051098345516) (lf 1843401) (lf 1843401)) (node (lf 17114718415) (lf 15838576691) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573028832560971784) (lf 3260783) (lf 1071946878650351652) (lf 10330573028832560971784)) (node (lf 12416622761) (lf 9150395792063801491480) (lf 12416622761) (lf 12416622761)) (node (lf 14967087323) (lf 8486367060699206123566) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 8117233999950018412552) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592731) (lf 1026906486276390940) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 9371729701549977747484) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161129118) (lf 9150539933640156676168) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872510601273245884) (lf 140746884644876) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355786375) (lf 3195163) (lf 84672327663636) (lf 13355786375)) (node (lf 3020251173) (lf 1135014320159031342) (lf 3020251173) (lf 3020251173)) (node (lf 12175328519692063703050) (lf 8486285992607378423848) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 136904835899593) (lf 9530433550) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46731190542357) (lf 3195211) (lf 12617187388) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 1135024766928781398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076821) (lf 7896071249239915102252) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105577) (lf 1062947929356861476) (lf 2105577) (lf 2105577))) (node (node (lf 87421711769747) (lf 3539321) (lf 8560181066288524214332) (lf 87421711769747)) (node (lf 855787295844221082) (lf 8265096191712208519192) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105181121531399715726983244) (lf 9298113871936450363438) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 7305649318299359805448) (lf 2056315) (lf 2056315))) (node (node (lf 55528357437477) (lf 954870333990141982) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 8265042150715703230492) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 8265105231896812109908) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841401) (lf 7305757406889440149516) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 90119) (lf 141304224751809) (lf 7305577264003856629774) (lf 90119)) (node (lf 6641602578041397330052) (lf 954870334661230632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 9298185919634883772444) (lf 1630403) (lf 1630403)) (node (lf 134706081079461) (lf 9372063005305799114848) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812293645844612) (lf 3309867) (lf 990873288056700948) (lf 900812293645844612)) (node (lf 130303739076749) (lf 1026927929907249210) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241755149) (lf 9150485872852442087464) (lf 6241755149) (lf 6241755149)) (node (lf 13429788191944845590604) (lf 10335739930) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117110136283269) (lf 3293533) (lf 122060555403356) (lf 117110136283269)) (node (lf 93696104730989123072213014) (lf 1135033563021803622) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553853078) (lf 8265105209906579554348) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 120952453791795) (lf 1859763) (lf 1859763))) (node (node (lf 10478164998020038606860) (lf 878307490654584856) (lf 1062977062656868440) (lf 10478164998020038606860)) (node (lf 68723839311917) (lf 7084306414808068325404) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811278492) (lf 9371846811632964010042) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889361469) (lf 5682236762817187397644) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335443) (lf 3514795) (lf 129751902421006) (lf 1335443)) (node (lf 11745419399) (lf 900827139401121836) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 9150359766565317345310) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777095) (lf 846775145363636232) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918820095354028164) (lf 3522871) (lf 127553684439066) (lf 918820095354028164)) (node (lf 130854635823270) (lf 1135012668542779456) (lf 130854635823270) (lf 130854635823270)) (node (lf 1695887) (lf 9150620980841263448104) (lf 1695887) (lf 1695887)) (node (lf 9298226494919463764140) (lf 1466456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 3457383) (lf 90165859401764) (lf 14429642899)) (node (lf 1515577) (lf 8412471985918548705304) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 7084360467899201519662) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114389) (lf 1112519965682810988) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282651873420) (lf 878297595318222876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021021) (lf 8412490002516081475612) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025195679) (lf 9371900858127027437632) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224653533) (lf 693631311247785996) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 1062927584633487374) (lf 11074084997)) (node (lf 128104447385737) (lf 864786795295408174) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 8264916056523206393896) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 846775145632071692) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 149534520999944) (lf 3195205) (lf 130852890460196) (lf 149534520999944)) (node (lf 1466419) (lf 1026937276360065108) (lf 1466419) (lf 1466419)) (node (lf 12470404365078758055954) (lf 9371756731943835041836) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140203773452463) (lf 15972810803) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122707067016) (lf 3482023) (lf 9445795905419894161444) (lf 84122707067016)) (node (lf 12953526425) (lf 9150422813661565763608) (lf 12953526425) (lf 12953526425)) (node (lf 14967070931) (lf 7822320302841473335342) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 90169080578056) (lf 2039929) (lf 2039929))) (node (node (lf 999886538786652302) (lf 1116999920441557020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 7084387479601361141788) (lf 1564735) (lf 1564735)) (node (lf 53332690051161) (lf 9150548940839411433544) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457138711704186634616894) (lf 8117306059743079727116) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355901063) (lf 3326235) (lf 90169885884436) (lf 13355901063)) (node (lf 33538124898341) (lf 900827139937992756) (lf 33538124898341) (lf 33538124898341)) (node (lf 1925325) (lf 7084360464600666636328) (lf 1925325) (lf 1925325)) (node (lf 15638012073) (lf 846775145766289422) (lf 15638012073) (lf 15638012073))) (node (node (lf 83418980840616371656237074) (lf 3342667) (lf 129754989428796) (lf 83418980840616371656237074)) (node (lf 103916265447573) (lf 1026943873429831776) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 9298023798844391161900) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007699) (lf 108863664209962) (lf 1007699) (lf 1007699))) (node (node (lf 8043492070650799079562) (lf 3391869) (lf 990900775847395398) (lf 8043492070650799079562)) (node (lf 1126004372998078618) (lf 9150593950447406153752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105181121517887267174711324) (lf 8486511175887282241582) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114833147) (lf 7305757404690416893960) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274378863047984037892) (lf 1026907585788018718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 9298059818845317169180) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 9150593983432754987092) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808577) (lf 8117459182130410602508) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 9518673074317735018500) (lf 17249018081) (lf 84671925010446) (lf 9518673074317735018500)) (node (lf 8412526040113556504708) (lf 1026927928699289640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221260487196744) (lf 9298275991627431346204) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1099005867797004452) (lf 9372063008604333998182) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 106507) (lf 3326257) (lf 8560280123490093989908) (lf 106507)) (node (lf 129753983254668) (lf 1135014320964337722) (lf 129753983254668) (lf 129753983254668)) (node (lf 1679501) (lf 8265096200508301541416) (lf 1679501) (lf 1679501)) (node (lf 110016824868412175078228012) (lf 12013830180) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7822230218758660702340) (lf 3244383) (lf 140752253354076) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1144050657881211000) (lf 1515671) (lf 1515671)) (node (lf 66526426882133) (lf 8412724198492798189612) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389599349) (lf 127555362160728) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186389) (lf 963877532842246168) (lf 8560289170271767347292) (lf 103914386186389)) (node (lf 68723570810909) (lf 8412471988117571960860) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 9298167921729048674362) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 8707502790911056789516) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3211529) (lf 9445471634152094990350) (lf 1089541)) (node (lf 1384489) (lf 1008900883859898412) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9371846796239801221150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 1062947927477813256) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3506491) (lf 7305649328194964455450) (lf 1171471)) (node (lf 1071961176664227982) (lf 963880284506996808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 9372080988917983051816) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 16577691740) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1253401) (lf 3195245) (lf 8117414159328276348964) (lf 1253401)) (node (lf 8120639541) (lf 6641602569237720039448) (lf 8120639541) (lf 8120639541)) (node (lf 66526426767385) (lf 8486313017503677579310) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549813) (lf 5682236760618164142088) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636696870927) (lf 878307490923020316) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557073053) (lf 9371720694350722990108) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 9298167925027583557696) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527037) (lf 103363488743436) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3277077) (lf 8707854072781503954958) (lf 1105927)) (node (lf 1044936279962468488) (lf 954870335063883822) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012041) (lf 9297933724652820332584) (lf 15638012041) (lf 15638012041)) (node (lf 15638257893) (lf 1112510063635562508) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403094675) (lf 3342661) (lf 720938) (lf 10403094675)) (node (lf 417811) (lf 1135023663659057236) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 7896044227642150830124) (lf 14698602707) (lf 14698602707)) (node (lf 17248936173) (lf 17181335680) (lf 17248936173) (lf 17248936173))) (node (node (lf 101165338624136) (lf 3539315) (lf 1062952873400696874) (lf 101165338624136)) (node (lf 16711622809) (lf 9371810764144247308312) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 8486403089496225153070) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950812216) (lf 9127526408) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1335331) (lf 878294296917508126) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 8412553052910864777244) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695256) (lf 8486529204579442917448) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304358756543) (lf 9445471633052583362572) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2751668233) (lf 3178789) (lf 9932832788) (lf 2751668233)) (node (lf 59927477723179) (lf 1026919680415924276) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925327) (lf 9297996775047603634216) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 1044933529370951694) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3359063) (lf 120959567364166) (lf 99516071190675)) (node (lf 134702859460757) (lf 1135030260728823904) (lf 134702859460757) (lf 134702859460757)) (node (lf 134154714497172) (lf 8265042159511796252716) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056437) (lf 130853897093162) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 3539325) (lf 1071965570348023878) (lf 1286173)) (node (lf 35738222026781) (lf 6198817663272125448220) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 9298185929530488422446) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816747) (lf 891787498916200456) (lf 17114816747) (lf 17114816747))) (node (node (lf 99517145063587) (lf 1135014319085289502) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 8412670146501176623132) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 9371972926716181774420) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 1062926485121859596) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335429) (lf 9482770506747171569856) (lf 90169483231246) (lf 1335429)) (node (lf 6912548903) (lf 1144021519011135528) (lf 6912548903) (lf 6912548903)) (node (lf 1459221260487196676) (lf 6420223629252828135454) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 57731273482311) (lf 806221308240166920) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1155211) (lf 3473717) (lf 9445777882225291624468) (lf 1155211)) (node (lf 3154468879) (lf 963877535526600768) (lf 3154468879) (lf 3154468879)) (node (lf 6375989319) (lf 8265105207707556298792) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 2023466) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080579607) (lf 3375457) (lf 140752387571806) (lf 2080579607)) (node (lf 1466519) (lf 6346436649659320827928) (lf 1466519) (lf 1466519)) (node (lf 53332287348761) (lf 8486529189186280128556) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566565) (lf 1153042462899437660) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719730843) (lf 1116976279800709144) (lf 8781695135152958406748) (lf 121508719730843)) (node (lf 106115557187765) (lf 9371702679952213475356) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451359) (lf 9150485886046581620800) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224768221) (lf 7305577262904345001996) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 846754801177296910) (lf 1409392645)) (node (lf 57727112224777) (lf 1035935128222482476) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028807) (lf 9298113863140357341214) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 9395658764) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 783713206178758790) (lf 3277117) (lf 11006197796) (lf 783713206178758790)) (node (lf 4362461225) (lf 1117002668079775816) (lf 4362461225) (lf 4362461225)) (node (lf 1843407) (lf 8264925065921484406828) (lf 1843407) (lf 1843407)) (node (lf 17114718443) (lf 15570108467) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 8707755005684329529380) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 7895981166252251250712) (lf 3825541145) (lf 3825541145)) (node (lf 6376104027) (lf 8486340039101441851438) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 81372987424776) (lf 991351) (lf 991351))) (node (node (lf 10551960982613777367054) (lf 954870333855924252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971885) (lf 8264925057125391384604) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699579551) (lf 9372062987713613070400) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131196) (lf 122055186694156) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 8707908115977032499214) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 1026927929101942830) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 745551) (lf 7084333443002902364200) (lf 745551) (lf 745551)) (node (lf 15638257833) (lf 1071955127001006092) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 15838576682) (lf 7748434236364146507923)) (node (lf 1466515) (lf 1008923977362178134) (lf 1466515) (lf 1466515)) (node (lf 51133264076883) (lf 9297996777246626889772) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105583) (lf 891811143516471332) (lf 2105583) (lf 2105583))) (node (node (lf 85231410240267290920763402) (lf 3424633) (lf 120952453791786) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665770) (lf 9150485864056349065240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 7896161322331974303790) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 129751499767816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235080355) (lf 837756401438113822) (lf 15235080355) (lf 15235080355)) (node (lf 4228243487) (lf 9371783744745506291740) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 9371981927318366765128) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 999876089398771724) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 129752305074196) (lf 79791760605869319544422404)) (node (lf 7315234853) (lf 1135014320561684532) (lf 7315234853) (lf 7315234853)) (node (lf 1925339) (lf 8486367057400671240232) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 9932529684) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 3490135) (lf 130855172161606) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 1035953271707844708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 9298059827641410191404) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 108863664357446) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 3441023) (lf 8560289158177139441734) (lf 33537051025421)) (node (lf 68723570860085) (lf 7895918118056491204636) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 9371981913024715604014) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 990866690986934280) (lf 16846119099) (lf 16846119099))) (node (node (lf 99517413531813) (lf 878296496611885096) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705601592) (lf 8265105201110486532124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 9298167937122211463254) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002337) (lf 8560289126291302236172) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 90117) (lf 141304358772929) (lf 81373390077966) (lf 90117)) (node (lf 99517413499013) (lf 864783496760524840) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 9371954881531346681884) (lf 140750441922748) (lf 140750441922748)) (node (lf 130307497681061) (lf 9298194964217533874272) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110512261243017) (lf 3195179) (lf 891794095985967124) (lf 110512261243017)) (node (lf 59926403915789) (lf 963877535123947578) (lf 59926403915789) (lf 59926403915789)) (node (lf 893005) (lf 7896107275837910876200) (lf 893005) (lf 893005)) (node (lf 1126030764565946594) (lf 990890334245060628) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117108257235077) (lf 3178845) (lf 15838576728) (lf 117108257235077)) (node (lf 417815) (lf 1144039659006836836) (lf 417815) (lf 417815)) (node (lf 1108007568553951430) (lf 9150539918246993887276) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 1062958375723958342) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569877) (lf 878296495538143256) (lf 1044957166320730200) (lf 51131384569877)) (node (lf 35738221977629) (lf 6346436651858344083484) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 9371846808334429126708) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889558109) (lf 9445723832432693313544) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1204363) (lf 3293443) (lf 120955809267726) (lf 1204363)) (node (lf 15503532199) (lf 878304193461829676) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106405347334) (lf 7822194193255813709854) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214755541699262988326) (lf 16577003528) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017453136196747268) (lf 3424567) (lf 10335485978) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 1035935129564659776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695943) (lf 8486529186987256873000) (lf 1695943) (lf 1695943)) (node (lf 16980484301) (lf 13289021510) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893319) (lf 3539301) (lf 140753327095916) (lf 10268893319)) (node (lf 2023591) (lf 7822176175558769311768) (lf 2023591) (lf 2023591)) (node (lf 53332287332377) (lf 9298276000423524368428) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852433461) (lf 1071984266676387944) (lf 7852433461) (lf 7852433461))) (node (node (lf 846763051944411276) (lf 878294296783290396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100906021045) (lf 7379472334386467536924) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 8486457142587358347328) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 8707529812508821061644) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 303109) (lf 3162383) (lf 9445624756539425865742) (lf 303109)) (node (lf 128104447402121) (lf 1144021519279570988) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047159881) (lf 7084324435803647606824) (lf 7047159881) (lf 7047159881)) (node (lf 57731273269289) (lf 1112479277309526028) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 122893) (lf 3522881) (lf 122056797306916) (lf 122893)) (node (lf 532525) (lf 963886881576763476) (lf 532525) (lf 532525)) (node (lf 123159128408264) (lf 6862999537914772619308) (lf 123159128408264) (lf 123159128408264)) (node (lf 17114718383) (lf 15839158380) (lf 17114718383) (lf 17114718383))) (node (node (lf 84122774184073) (lf 3285391) (lf 8707854084876131860516) (lf 84122774184073)) (node (lf 12416622745) (lf 7379535382582227583000) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 9150449847353957941294) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 8559955857719852957704) (lf 2089207) (lf 2089207))) (node (node (lf 122606218043535) (lf 1026927927893983260) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 6862999529118679597084) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918370892693662) (lf 9371900862525073948744) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 738667307521572876) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3244315) (lf 6051225691885624573972) (lf 10134610055)) (node (lf 4094009387) (lf 1144021519413788718) (lf 4094009387) (lf 4094009387)) (node (lf 1695949) (lf 9150368779262130241576) (lf 1695949) (lf 1695949)) (node (lf 136904835899561) (lf 16577052686) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801155093) (lf 3244363) (lf 120958896275516) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 1144031962425442390) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973385237) (lf 8265006130714777223212) (lf 5973385237) (lf 5973385237)) (node (lf 140753462198504) (lf 1071955128611618852) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 102815008792731) (lf 3187075) (lf 990895278289256508) (lf 102815008792731)) (node (lf 1126004373065261234) (lf 9150539907251877609496) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105180088500219139439820828) (lf 9371900848231422787630) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523849851) (lf 738665111585325064) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894308389) (lf 963857191004717086) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 8412616103305648078876) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 8412679184486756958292) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 8560136003903971360780) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 666610816082149390) (lf 155655)) (node (lf 8412526040113757855906) (lf 963877533915988008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 9371972895929856196636) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611234) (lf 9372081019704308629600) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7379454317793297612932) (lf 3326251) (lf 1044916484390453268) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 1035935129162006586) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315496973) (lf 9298059825442386935848) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845590572) (lf 16577151002) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6641530511650192507012) (lf 3342685) (lf 127558113624156) (lf 6641530511650192507012)) (node (lf 1515699) (lf 1144040762276560998) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 8412679162496524402732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 120958292295768) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663780156267462668) (lf 900827138058944536) (lf 1071984262045827160) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 7379454319987958022172) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 8265096210403906191418) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727329366109) (lf 78074720927756) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3547567) (lf 130851414065166) (lf 1597587)) (node (lf 15503581351) (lf 954857688331354156) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 9297933719155262193694) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608413863) (lf 98415418212360) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891447050372) (lf 3359035) (lf 129752707727386) (lf 918828891447050372)) (node (lf 130853629116558) (lf 1135014321366990912) (lf 130853629116558) (lf 130853629116558)) (node (lf 14966972615) (lf 9371981909726180720680) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 2023512) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3539303) (lf 990882084149346340) (lf 10671546503)) (node (lf 4362543157) (lf 9150341748868272947224) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769417) (lf 7379508373079091216430) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114357) (lf 1153057310131617900) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282651824268) (lf 878300893853155356) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557138605) (lf 8486276978811053899804) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 8486466149786613104704) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653501) (lf 8191048000041778364428) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 1071934784022446094) (lf 10000375941)) (node (lf 828755251310133384) (lf 878307492130979886) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638012103) (lf 8412490009113151242280) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 891811141905858572) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 3227973) (lf 140748495257636) (lf 1812111379)) (node (lf 434227) (lf 1035944475614822484) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 7084387488397454164012) (lf 14430150867) (lf 14430150867)) (node (lf 140203773255855) (lf 15973376110) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 101165338640532) (lf 3359091) (lf 891816085010481194) (lf 101165338640532)) (node (lf 16711688377) (lf 7379562404179991855128) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 7896107279136445759534) (lf 16846151899) (lf 16846151899)) (node (lf 70926621024345) (lf 9127149576) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 999903581552459926) (lf 1134992877333479452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592315) (lf 7379535384781250838556) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329693) (lf 9371909869724328706120) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711701987074490430) (lf 8191093036038052151308) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 9932455956) (lf 13356032135)) (node (lf 24741897609229) (lf 954870335466537012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679499) (lf 7084387486198430908456) (lf 1679499) (lf 1679499)) (node (lf 136904835670185) (lf 891811142040076302) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371454885892) (lf 3162451) (lf 130854501072956) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 1035951072684589152) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 9371810775139363586092) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007667) (lf 12013207594) (lf 1007667) (lf 1007667))) (node (node (lf 8043618172539944263818) (lf 3416479) (lf 999907975236354118) (lf 8043618172539944263818)) (node (lf 1548349) (lf 9298167903037351002136) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715324264476) (lf 9298167915131978907694) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980599019) (lf 8117414143935113560072) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 1026927928028200990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 9371846795140289593372) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 9298167936022699835476) (lf 15504007331) (lf 15504007331)) (node (lf 70927023611969) (lf 8560181039900245147660) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1106053) (lf 17249018049) (lf 693632413846421518) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1035935127954047016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1459212463857270788) (lf 9372062967922403770396) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1099008066820260004) (lf 9372081023002843512934) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 122891) (lf 3375413) (lf 8707854076080038838292) (lf 122891)) (node (lf 129754989961356) (lf 1144021520219095098) (lf 129754989961356) (lf 129754989961356)) (node (lf 15906611405) (lf 8412670153098246389800) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944442740780) (lf 16577232932) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7822230220957683957892) (lf 3277151) (lf 127558247841886) (lf 7822230220957683957892)) (node (lf 2023609) (lf 1144052856904466556) (lf 2023609) (lf 2023609)) (node (lf 48934106603545) (lf 9150593961442522431532) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131109) (lf 130853897093208) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230805) (lf 1008889888743620632) (lf 8707863122861712195676) (lf 121506572230805)) (node (lf 68723570745373) (lf 8486258964412544385052) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690001951) (lf 9298185936127558189114) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852565098911132447113276) (lf 9445372553860781031436) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 78071231496206) (lf 1409359877)) (node (lf 2751782921) (lf 1008913530458210348) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 8265096195010743402526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 1071955126732570632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154370575) (lf 3522875) (lf 1071941381091835930) (lf 3154370575)) (node (lf 3154485289) (lf 1008916280780783688) (lf 3154485289) (lf 3154485289)) (node (lf 14966972559) (lf 6862972516317008347180) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538181550126) (lf 14898937907) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 48929945346069) (lf 3244397) (lf 8707709969688055742500) (lf 48929945346069)) (node (lf 4362543145) (lf 6862963498122637312024) (lf 4362543145) (lf 4362543145)) (node (lf 103972048137830297584173128) (lf 7084387489496965791790) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16443547861) (lf 78074452492296) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 900805696709787676) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 6862972507520915324956) (lf 139101174472877) (lf 139101174472877)) (node (lf 122610245099679) (lf 9371954901322555981888) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664395965) (lf 108861046964236) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764803079) (lf 3326229) (lf 8781641049076476379150) (lf 4764803079)) (node (lf 1044936279962452104) (lf 963877534318641198) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127556839325832) (lf 9371720700947792756776) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108608659657) (lf 1112511163147206668) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161191059) (lf 3162439) (lf 14764703786) (lf 14161191059)) (node (lf 1482931) (lf 1135023667417153620) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 8412553061706957799468) (lf 14430134419) (lf 14430134419)) (node (lf 1958125) (lf 17181892736) (lf 1958125) (lf 1958125))) (node (node (lf 1269787) (lf 3252619) (lf 1071960072789655594) (lf 1269787)) (node (lf 1531963) (lf 7822320290746845429784) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 9150485876150976970798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643491687329514818043960) (lf 120955406614536) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2885984291) (lf 878296495940796446) (lf 2885984291) (lf 2885984291)) (node (lf 4228341807) (lf 8486340029205837201436) (lf 4228341807) (lf 4228341807)) (node (lf 1585337444088922200) (lf 9150611991234194735176) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 140203773386943) (lf 846753699786473484) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4899151881) (lf 3195173) (lf 120956211920916) (lf 4899151881)) (node (lf 59926403964941) (lf 1026927929504596020) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695883) (lf 9371783751342576058408) (lf 1695883) (lf 1695883)) (node (lf 8255283307) (lf 1062947927880466446) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108257235091) (lf 3408215) (lf 122059079008326) (lf 117108257235091)) (node (lf 134702322458773) (lf 1135030264486920288) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 8412616112101741101100) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 140749501890602) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 3359103) (lf 1153030364848652358) (lf 15944730714125)) (node (lf 68723839311931) (lf 6346391615862070296604) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 9371972905825460846638) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816731) (lf 8117459179931387346952) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905424130211) (lf 1144001176099864606) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 9150539909450900865052) (lf 1581121) (lf 1581121)) (node (lf 7315693667) (lf 9372062998708729348180) (lf 7315693667) (lf 7315693667)) (node (lf 70926620958785) (lf 8191345237617185357836) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 9529802766) (lf 1597573)) (node (lf 6912598055) (lf 783720902490964012) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 9150341752166807830558) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 1112466082901360648) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1171595) (lf 3506485) (lf 90170288537626) (lf 1171595)) (node (lf 7449468971) (lf 1008911878976176192) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 9150548923247225389096) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 12616958003) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838675991) (lf 3490145) (lf 129757942218856) (lf 5838675991)) (node (lf 1564839) (lf 6420223625954293252120) (lf 1564839) (lf 1564839)) (node (lf 66526426882121) (lf 9150611975841031946284) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389566549) (lf 1112516666208354398) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386137229) (lf 1116999920173121560) (lf 9445777921807710224476) (lf 103914386137229)) (node (lf 106115557187757) (lf 6420241642551826022428) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 9298059838636526469184) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768189) (lf 666609716570521612) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 8781496933888400261134) (lf 2483134469)) (node (lf 7046766601) (lf 1116987274916986924) (lf 7046766601) (lf 7046766601)) (node (lf 4899528713) (lf 9298167906335885885470) (lf 4899528713) (lf 4899528713)) (node (lf 57731273498697) (lf 12013633548) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927828394254614662) (lf 3350935) (lf 103365099356196) (lf 927828394254614662)) (node (lf 385065) (lf 1117002671837872200) (lf 385065) (lf 385065)) (node (lf 15101173961) (lf 8412499018511429255212) (lf 15101173961) (lf 15101173961)) (node (lf 16040943791) (lf 15570722920) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330573011789929414664) (lf 3162479) (lf 8781541981979301953572) (lf 10330573011789929414664)) (node (lf 8120639529) (lf 9150359763266782461976) (lf 8120639529) (lf 8120639529)) (node (lf 6241869851) (lf 9150422825756193669166) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 6051198663690790535176) (lf 1040503) (lf 1040503))) (node (node (lf 87421577519247) (lf 963877533110681628) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 8412499009715336232988) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194702) (lf 9372081002112122585152) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345000124) (lf 127552744914956) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 8781695092272004923406) (lf 9597689991)) (node (lf 90068884532267570048622602) (lf 1035923581135798318) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876623) (lf 7822203205952626606120) (lf 876623) (lf 876623)) (node (lf 16712016101) (lf 1153019920293822476) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 3293511) (lf 15972810794) (lf 1220629)) (node (lf 1482805) (lf 1026938375871692886) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 9371783753541599313964) (lf 5704933397) (lf 5704933397)) (node (lf 17248919785) (lf 98417297260580) (lf 17248919785) (lf 17248919785))) (node (node (lf 85232590831888008332066826) (lf 3449251) (lf 1062970465587003434) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 9298059816646293913624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 8265096203806836424750) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284664) (lf 130851011411976) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1017911383462019235) (lf 878304192522305566) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341871) (lf 7822284264148849655836) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 9298276015816687157320) (lf 17248821469) (lf 17248821469)) (node (lf 9445881518900173848766) (lf 1044912086343565324) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92919001325703) (lf 3375401) (lf 130851816718356) (lf 92919001325703)) (node (lf 4094009357) (lf 1144021519816441908) (lf 4094009357) (lf 4094009357)) (node (lf 1794187) (lf 9150449844055423057960) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 9933086740) (lf 15906726115) (lf 15906726115))) (node (node (lf 86321931657349) (lf 3539287) (lf 140750776959046) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 1117018061242564708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 9371846803936382615596) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 135802974306374) (lf 2023651) (lf 2023651))) (node (node (lf 51129237069837) (lf 878287699444989976) (lf 999920069864292440) (lf 51129237069837)) (node (lf 33539064438813) (lf 8264852999531353325596) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218701) (lf 7084387492795500675124) (lf 139103322218701) (lf 139103322218701)) (node (lf 9372081034554964132026) (lf 1044909887320686600) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 95119098552453) (lf 783718703467708456) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744829) (lf 9371909845535072895004) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852630117) (lf 9371954913417183887446) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002305) (lf 8707863078881247084556) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155653) (lf 17249050873) (lf 6051198666989325418510) (lf 155653)) (node (lf 125906229502117) (lf 878307491728326696) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 8486529180390187106332) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307766132901) (lf 9371981940512506298464) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 756688309476966532) (lf 3244331) (lf 8117459186528457113620) (lf 756688309476966532)) (node (lf 103915460010125) (lf 1008913531397734458) (lf 103915460010125) (lf 103915460010125)) (node (lf 630797) (lf 8412616109902717845544) (lf 630797) (lf 630797)) (node (lf 1941613) (lf 10335182874) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3244381) (lf 15972810840) (lf 117110136316053)) (node (lf 516119) (lf 1144039662764933220) (lf 516119) (lf 516119)) (node (lf 1108007568553951382) (lf 9298113870836938735660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 1071965574978715718) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569869) (lf 878297595049787416) (lf 1062971565098647640) (lf 51131384569869)) (node (lf 68723839311925) (lf 6420223628153316507676) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265136760400524181660) (lf 9298185932829023305780) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 8781695088973470040072) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335435) (lf 3318163) (lf 122055320911886) (lf 1335435)) (node (lf 11745419427) (lf 864785695783780396) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 7895981169550786134046) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777123) (lf 806234502379896840) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293049477) (lf 3473719) (lf 120956614574106) (lf 95118293049477)) (node (lf 131404458745999) (lf 1116998270033264704) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827023) (lf 9150611973642008690728) (lf 1827023) (lf 1827023)) (node (lf 16980484269) (lf 16577511494) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429659287) (lf 3359079) (lf 140753461313646) (lf 14429659287)) (node (lf 2023575) (lf 7895963151853741735960) (lf 2023575) (lf 2023575)) (node (lf 66526426865737) (lf 9372062976718496792620) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980582645) (lf 1153049059969204328) (lf 16980582645) (lf 16980582645))) (node (node (lf 990878240020267148) (lf 774704907143184412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 103916399599773) (lf 7822194192156302082076) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424395685918) (lf 9150539929242110165056) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719069) (lf 84671790792716) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 990869989521817614) (lf 9463472261)) (node (lf 101716168319113) (lf 878300895061114926) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286921) (lf 7379472340983537303592) (lf 5973286921) (lf 5973286921)) (node (lf 66527500738633) (lf 98415686270988) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 122889) (lf 3547567) (lf 127554355527716) (lf 122889)) (node (lf 532521) (lf 1008922874092453972) (lf 532521) (lf 532521)) (node (lf 5839167571) (lf 7084360466799689891884) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 15838666860) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715094446217) (lf 3309935) (lf 8707863092075386617892) (lf 101715094446217)) (node (lf 16711622837) (lf 7896044216647034552344) (lf 16711622837) (lf 16711622837)) (node (lf 16846135515) (lf 9298023799943902789678) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 84671522357256) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592719) (lf 1035913685531148316) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 7084360458003596869660) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371950412022486253726) (lf 8265105225299742343240) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 6936714439023520940044) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208351879) (lf 3277083) (lf 7305604288900155785236) (lf 11208351879)) (node (lf 3020251149) (lf 878304193998700596) (lf 3020251149) (lf 3020251149)) (node (lf 1679555) (lf 9297942731852075089960) (lf 1679555) (lf 1679555)) (node (lf 16712016073) (lf 806234502782550030) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801187861) (lf 3260747) (lf 122058407919676) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 1144031966183538774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820693) (lf 8412580083304722071596) (lf 6241820693) (lf 6241820693)) (node (lf 958547) (lf 1153019921904435236) (lf 958547) (lf 958547))) (node (node (lf 120407194837147) (lf 3219847) (lf 8781641074365243818044) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 8265105198911463276568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 9150548926545760272430) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389615675) (lf 8117306057544056471560) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528894341157) (lf 1008893187278503966) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 8486403079600620503068) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 9150548947436481200212) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841345) (lf 8707709956493916209164) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286727) (lf 17249050817) (lf 8117234003248553295886) (lf 286727)) (node (lf 8412490009117514285188) (lf 1008913530189774888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 9150620974244193681436) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229092) (lf 9150621013826612281444) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 900812294652502150) (lf 3178801) (lf 1062930883168370708) (lf 900812294652502150)) (node (lf 103365704188044) (lf 1116999922454822970) (lf 103365704188044) (lf 103365704188044)) (node (lf 1810637) (lf 9371846801737359360040) (lf 1810637) (lf 1810637)) (node (lf 13429720636300764741676) (lf 1112518860668239898) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 129757136912476) (lf 7822122132367603810436)) (node (lf 1564857) (lf 1135043454868357240) (lf 1564857) (lf 1564857)) (node (lf 53332287348821) (lf 9150548925446248644652) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056518695862450) (lf 135804450734168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164998020038557708) (lf 954846693215076376) (lf 1071986461069115480) (lf 10478164998020038557708)) (node (lf 33538661785629) (lf 7822176177757792567324) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976408625308) (lf 8412670162993851039802) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68726792364093) (lf 8117206980551277395980) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597603) (lf 3383707) (lf 140747018862606) (lf 1597603)) (node (lf 15503515783) (lf 954870334929666092) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 9371720695450234617886) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266394310) (lf 1044933528968298504) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828892453707914) (lf 3391803) (lf 130852219371546) (lf 918828892453707914)) (node (lf 130854635823246) (lf 1144021520621748288) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040714439) (lf 9298275998224501112872) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 14764703795) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3309929) (lf 1062939679261016100) (lf 14429708439)) (node (lf 3825639465) (lf 9297915701458217795608) (lf 3825639465) (lf 3825639465)) (node (lf 53332287234073) (lf 7822230230848925761582) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549861) (lf 1153052358504087662) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 837755301926486044) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 9150359765465805717532) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025162911) (lf 8486511185782886891584) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224522429) (lf 90169349013516) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 1152999578523074574) (lf 11074117765)) (node (lf 1044936279962468516) (lf 900815592314437678) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13490512009) (lf 8486276985408123666472) (lf 13490512009) (lf 13490512009)) (node (lf 13282128667113555558440) (lf 1112497969007476748) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5570256915) (lf 3260741) (lf 12616957994) (lf 5570256915)) (node (lf 483379) (lf 1117009265149542484) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 7379535393577343860780) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 16577839214) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 828746454143238280) (lf 3391859) (lf 990895278289027114) (lf 828746454143238280)) (node (lf 12416524441) (lf 8265006119719660945432) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 8265042160611307880494) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950943320) (lf 103363220307976) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 999903581552459918) (lf 1135014318951071772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 7822257242551085383708) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329689) (lf 9150593976835685220424) (lf 70925010329689) (lf 70925010329689)) (node (lf 115457101795695841518534718) (lf 8560027917512914272268) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 103364025614356) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 963877534721294388) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695939) (lf 7379535391378320605224) (lf 1695939) (lf 1695939)) (node (lf 9150634525732254580904) (lf 98415820865550) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83418980840616371656237060) (lf 3227987) (lf 140750105870396) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 1117015862219309152) (lf 103915996881045) (lf 103915996881045)) (node (lf 134155184283858) (lf 7822320301741961707564) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 127555362160682) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618171440365453450) (lf 3441021) (lf 1044943972181147718) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 9371954879332323426328) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 8486529190285791756334) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 8560136001704948105224) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044227608580) (lf 1035935127282958366) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 7896161312436369653788) (lf 12819226783) (lf 12819226783)) (node (lf 15772442787) (lf 9371954912317672259668) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590881) (lf 990868890010189836) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138821) (lf 141303956119745) (lf 8781343811501069385742) (lf 1138821)) (node (lf 1368103) (lf 1116999921246863400) (lf 1368103) (lf 1368103)) (node (lf 1459221259950292996) (lf 9372080982320913285148) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1099008067021611172) (lf 9372081032898448162936) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 221195) (lf 3391797) (lf 9445723839029763080212) (lf 221195)) (node (lf 1062952877763625100) (lf 900827140743299136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832738445) (lf 9150539916047970631720) (lf 14832738445) (lf 14832738445)) (node (lf 15906726117) (lf 417834) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957885309060) (lf 3293535) (lf 129757271130206) (lf 7822230220957885309060)) (node (lf 1564851) (lf 7822122132363240767512) (lf 1564851) (lf 1564851)) (node (lf 53332287348809) (lf 9298167914032467279916) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131093) (lf 1062970470351863900) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 1008913529116033048) (lf 9445732885811436437596) (lf 103914386186381)) (node (lf 95507501207548606221221916) (lf 9150341751067296202780) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701855) (lf 7822320312737077985344) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792886373586534460) (lf 81373255860236) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 1062927584633110542) (lf 2483101701)) (node (lf 2751766537) (lf 1026915282369413164) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 8412670147600688250910) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1153019920025387016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044522893318) (lf 3178813) (lf 1062934181703254042) (lf 81605370723245044522893318)) (node (lf 4362461229) (lf 1026930679290298440) (lf 4362461229) (lf 4362461229)) (node (lf 16040714383) (lf 7379481350381815316524) (lf 16040714383) (lf 16040714383)) (node (lf 110621361574202983892762670) (lf 14899634270) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 48929945329673) (lf 3260781) (lf 8781496945983028166692) (lf 48929945329673)) (node (lf 4362543129) (lf 7084324427007554584600) (lf 4362543129) (lf 4362543129)) (node (lf 103971162662587912732344344) (lf 7822257252446690033710) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 639585916695986184) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551816850382935736334) (lf 900827138327379996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139101174472861) (lf 7379481341585722294300) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 9298185939426093072448) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104127525053) (lf 9395961868) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764852231) (lf 3375385) (lf 9445723835731228196878) (lf 4764852231)) (node (lf 32438747504683) (lf 1008913530592428078) (lf 32438747504683) (lf 32438747504683)) (node (lf 745549) (lf 6641611585233067819048) (lf 745549) (lf 745549)) (node (lf 16712016103) (lf 1044933529236733964) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3211591) (lf 14898937898) (lf 10403111059)) (node (lf 1532083) (lf 1144030866671910996) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 8486340038001930223660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248936169) (lf 98417296883748) (lf 17248936169) (lf 17248936169))) (node (node (lf 32437673631771) (lf 3375481) (lf 108857557303338) (lf 32437673631771)) (node (lf 33539064422427) (lf 7896107267041817853976) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 9298059828740921819182) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445145505848) (lf 122054918258696) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11208532131) (lf 878297595452440606) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 9150422815860589019164) (lf 4228341791) (lf 4228341791)) (node (lf 1585337444088905816) (lf 9371972920119112007752) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 9445881521099734106334) (lf 76971719868428) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4899282953) (lf 3227941) (lf 122055723565076) (lf 4899282953)) (node (lf 4094009381) (lf 1035935128759353396) (lf 4094009381) (lf 4094009381)) (node (lf 1794243) (lf 7379562412976084877352) (lf 1794243) (lf 1794243)) (node (lf 7315742763) (lf 1071955127135223822) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516339626131) (lf 3424599) (lf 127556637229126) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 1144037459983581280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134155184283796) (lf 8486403088396713525292) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007251) (lf 1044938479656304700) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025429) (lf 3383707) (lf 8560280150977884684358) (lf 33537051025429)) (node (lf 33539064504365) (lf 6420178592157042720796) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 9150620984139798331438) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816699) (lf 8560181037701221892104) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413499043) (lf 1144021518340046878) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575929) (lf 9298113862040845713436) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 9372081013107238862932) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002361) (lf 8560280119092047478796) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 103363622961166) (lf 1204359)) (node (lf 11342766243) (lf 878297596391964716) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 9297915704756752678942) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 806222407751811080) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 3522869) (lf 10335109146) (lf 1269899)) (node (lf 3154436111) (lf 1008913531800387648) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 9150593959243499175976) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 12617932860) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838725143) (lf 3514795) (lf 130857453863016) (lf 5838725143)) (node (lf 1564823) (lf 6862945483724127797272) (lf 1564823) (lf 1564823)) (node (lf 48934106505241) (lf 9298185928430976794668) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389566517) (lf 1112518865231642718) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572181645) (lf 1135014318682636312) (lf 9445795942803289505896) (lf 121506572181645)) (node (lf 106115557187741) (lf 6641602571436743295004) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364353055) (lf 9371846814931498893376) (lf 69825364353055) (lf 69825364353055)) (node (lf 139105067180253) (lf 8117234002149041668108) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 106501) (lf 3260685) (lf 9445579720543152078862) (lf 106501)) (node (lf 89464347826474012186542088) (lf 1116999921515298860) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57730333745223) (lf 9150611968144450551838) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498665) (lf 9396215820) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 927837190347636870) (lf 3375425) (lf 108862657576996) (lf 927837190347636870)) (node (lf 532527) (lf 1135017070347386952) (lf 532527) (lf 532527)) (node (lf 1679561) (lf 8486285994806401679404) (lf 1679561) (lf 1679561)) (node (lf 17114718439) (lf 15570231400) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988180) (lf 3211631) (lf 990882084149723172) (lf 10330573028832560988180)) (node (lf 8120639513) (lf 9371720692151699734552) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 7379562416274619760686) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 7305577260705321746440) (lf 974951) (lf 974951))) (node (node (lf 105014032031887) (lf 1008892087766876188) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905906333) (lf 9150368772665060474908) (lf 139100905906333) (lf 139100905906333)) (node (lf 8265145767599913156766) (lf 7896161336625625464904) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513899808129212) (lf 129751768203276) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 9445777878926756741134) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1035935128356700206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 647179) (lf 8264925063722461151272) (lf 647179) (lf 647179)) (node (lf 15638241481) (lf 9529876494) (lf 15638241481) (lf 15638241481))) (node (node (lf 46730922074131) (lf 3342663) (lf 17180917802) (lf 46730922074131)) (node (lf 33538661720085) (lf 1035945575126450262) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241853525) (lf 7379562415175108132908) (lf 6241853525) (lf 6241853525)) (node (lf 1941737) (lf 990890335318802468) (lf 1941737) (lf 1941737))) (node (node (lf 85232590957989897477251082) (lf 3473785) (lf 1044957166320730154) (lf 85232590957989897477251082)) (node (lf 94905178124557991190806554) (lf 9371846792941266337816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057693) (lf 8412670156396781273134) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 140746616209416) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1351717) (lf 878307491057238046) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 9298023790048298139676) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 9372062992111659581512) (lf 140752589668572) (lf 140752589668572)) (node (lf 9408965512754617893054) (lf 1062926485121482764) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 110511187370119) (lf 3457321) (lf 140747421515796) (lf 110511187370119)) (node (lf 7315365933) (lf 878307492936286266) (lf 7315365933) (lf 7315365933)) (node (lf 1925259) (lf 9298023796645367906344) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 806234503185203220) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 3211609) (lf 14764703832) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 1117018065000661092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 7896161321232462676012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 1112510067527876678) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569883) (lf 878288798956634136) (lf 1044956066809086040) (lf 51131384569883)) (node (lf 68723570860077) (lf 8412426952121298173980) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 9297996781644673400884) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 1152996279988191240) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 878297596123529256) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 8412724189696705167388) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 9150621006130030886998) (lf 7315693605) (lf 7315693605)) (node (lf 17249067257) (lf 8707908114877520871436) (lf 17249067257) (lf 17249067257)))))) (node (node (node (node (node (lf 286725) (lf 141304224751841) (lf 6936642382528994508814) (lf 286725)) (node (lf 125906229436549) (lf 900827139132686376) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441906360) (lf 9150611967044938924060) (lf 140750441906360) (lf 140750441906360)) (node (lf 134705812644005) (lf 9298276029010826690656) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 900803497552822404) (lf 3260715) (lf 8560181044298291658772) (lf 900803497552822404)) (node (lf 130304812884133) (lf 1026922978950807610) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315628109) (lf 8486403086197690269736) (lf 7315628109) (lf 7315628109)) (node (lf 68726792429613) (lf 12013748250) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136348821) (lf 3277149) (lf 17180917848) (lf 117110136348821)) (node (lf 319511) (lf 1117019164512288870) (lf 319511) (lf 319511)) (node (lf 1108003719927611542) (lf 9371900847131911159852) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 1153030368271532102) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020038606868) (lf 878300893584719896) (lf 1071978764487606360) (lf 10478164998020038606868)) (node (lf 35738221912093) (lf 6862945485923151052828) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344028) (lf 9298023806540972556346) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492541) (lf 5460875833932270125068) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597579) (lf 3326211) (lf 127552879132686) (lf 1597579)) (node (lf 15503515811) (lf 878307491996762156) (lf 15503515811) (lf 15503515811)) (node (lf 118210990497927) (lf 8264916051025648255006) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608643271) (lf 98415417835528) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 774704907278172292) (lf 3506487) (lf 122056126218266) (lf 774704907278172292)) (node (lf 104465350049934) (lf 1116999922857476160) (lf 104465350049934) (lf 104465350049934)) (node (lf 1958095) (lf 9371972902526925963304) (lf 1958095) (lf 1958095)) (node (lf 139104127590573) (lf 720947) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 3408231) (lf 846766893926006820) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 8264898033328603856920) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 48933972287513) (lf 9372080991117006307372) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712114405) (lf 1071986465699643500) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873428) (lf 878296495806578716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100906021037) (lf 8264916049926136627228) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195735) (lf 9298113881832055013440) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719037) (lf 6051225687487578062860) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 1044913185855569934) (lf 10000343173)) (node (lf 128105521160357) (lf 878304193596047406) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028745) (lf 7822194198753371848744) (lf 7047028745) (lf 7047028745)) (node (lf 66527500738601) (lf 135799081615372) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 106505) (lf 3178821) (lf 129753378816036) (lf 106505)) (node (lf 1369129474180087848) (lf 1008922877850550356) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6107619411) (lf 9297969755648862617644) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485231) (lf 16577822828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 828746454143238280) (lf 3342703) (lf 9445777891021384646692) (lf 828746454143238280)) (node (lf 12953526441) (lf 8264979098121896673304) (lf 12953526441) (lf 12953526441)) (node (lf 14832853147) (lf 9371810776238875213870) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 8191047997842755108872) (lf 2023639) (lf 2023639))) (node (node (lf 855771350710796430) (lf 1116978478823964700) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808193998979228) (lf 9297969746852769595420) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 8486466154184659615816) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 738667310608580620) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355835527) (lf 3293467) (lf 8559982885914686996500) (lf 13355835527)) (node (lf 7315234859) (lf 878307492533633076) (lf 7315234859) (lf 7315234859)) (node (lf 1794253) (lf 9371729708147047514152) (lf 1794253) (lf 1794253)) (node (lf 16712016041) (lf 98415820488718) (lf 16712016041) (lf 16712016041))) (node (node (lf 83418980732527781374738436) (lf 3293515) (lf 127555966140476) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 1026943869671735392) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 9150449846254446313516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 103366105989162) (lf 958515) (lf 958515))) (node (node (lf 6862900449933387776138) (lf 3375485) (lf 8781695117560772362300) (lf 6862900449933387776138)) (node (lf 1126003273486450842) (lf 9150548914451132366872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105181121531399715726917660) (lf 8412724199592309817390) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8523833403) (lf 846751500763217928) (lf 8523833403) (lf 8523833403))) (node (node (lf 88253503491431971867082756) (lf 1008913529518686238) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 9150485866255372320796) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 8412724220483030745172) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808609) (lf 891789697939456012) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 286739) (lf 141304224555201) (lf 9445399576558056931342) (lf 286739)) (node (lf 8412526037914533249156) (lf 1026913083346157608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6778691657) (lf 9298194926834138529820) (lf 6778691657) (lf 6778691657)) (node (lf 1062977070778040484) (lf 9298276032309361573990) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 900812294652502148) (lf 3211569) (lf 1153002877057957908) (lf 900812294652502148)) (node (lf 129754989961380) (lf 1135009370007896122) (lf 129754989961380) (lf 129754989961380)) (node (lf 1941709) (lf 7896161319033439420456) (lf 1941709) (lf 1941709)) (node (lf 13429788191944845393964) (lf 11006271524) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7822230220957885309074) (lf 3211615) (lf 130856648556636) (lf 7822230220957885309074)) (node (lf 1515687) (lf 1135043458626453624) (lf 1515687) (lf 1515687)) (node (lf 48934106603593) (lf 9371909854331165917228) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 135804584968280) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 954870333587488792) (lf 1153051255569743960) (lf 86322065875085)) (node (lf 68723570810925) (lf 8264898035527627112476) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 9298113878533520130106) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8559928838321111941132) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 8117306060842591354894) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 963877534184423468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 9150485867354883948574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 1112516660436992008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980775231620) (lf 3440955) (lf 140747824168986) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 954873085252239432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13893165199) (lf 9372062974519473537064) (lf 13893165199) (lf 13893165199)) (node (lf 13503516619794991923246) (lf 14765416540) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642887) (lf 3178861) (lf 7305757420083579682852) (lf 14429642887)) (node (lf 3825639449) (lf 9371702677753190219800) (lf 3825639449) (lf 3825639449)) (node (lf 66526963769369) (lf 8412526041208705155118) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549845) (lf 76974940848136) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915351) (lf 878304192388087836) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472885) (lf 9297933718055750565916) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 9150593972437638709312) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 9395585036) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3227925) (lf 8560280120191559106574) (lf 11074183301)) (node (lf 1044928033423917192) (lf 900827139535339566) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 9150359772062875484200) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757233557544) (lf 98415686647820) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10134659219) (lf 3293509) (lf 13288128554) (lf 10134659219)) (node (lf 417827) (lf 1117009268907638868) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 7822257251347178405932) (lf 14295916691) (lf 14295916691)) (node (lf 16040960233) (lf 17180917811) (lf 16040960233) (lf 16040960233))) (node (node (lf 101165338640520) (lf 3424627) (lf 1044938474622779434) (lf 101165338640520)) (node (lf 16711622825) (lf 9298023787849274884120) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 8412616113201252728878) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 108860778528776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999903581552427150) (lf 1144021518205829148) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592287) (lf 8264979100320919928860) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313305) (lf 9371954905720602493000) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304358887647) (lf 8707601870102859120652) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1122313) (lf 3490079) (lf 108861583835156) (lf 1122313)) (node (lf 33538124898317) (lf 1008913530995081268) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794255) (lf 9150422822457658785832) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 990890333842407438) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 3490133) (lf 13288276038) (lf 86321931657363)) (node (lf 134702859460773) (lf 1117015865977405536) (lf 134702859460773) (lf 134702859460773)) (node (lf 120960574963860) (lf 7896107278036934131756) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023669) (lf 129754385449002) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 3506557) (lf 1062958370959065158) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 9372080980121890029592) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890977949) (lf 9150611976940543574062) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 8781496930589865377800) (lf 16980598971) (lf 16980598971))) (node (node (lf 95119098552483) (lf 1116999920575774750) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 8265096193911231774748) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 9298185950421209350228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 1044912086343942156) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 9445426598155821203470) (lf 1204357)) (node (lf 3154452519) (lf 1135014319756378152) (lf 3154452519) (lf 3154452519)) (node (lf 1459221260487163908) (lf 6346436652957855711262) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1892455) (lf 2023475) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3424565) (lf 8707908119275567382548) (lf 352267)) (node (lf 1433647) (lf 954870336271843392) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 9298113868637915480104) (lf 15906480269) (lf 15906480269)) (node (lf 16980484331) (lf 1466410) (lf 16980484331) (lf 16980484331))) (node (node (lf 1237015) (lf 3318163) (lf 130856782774366) (lf 1237015)) (node (lf 1466535) (lf 6198817661073102192664) (lf 1466535) (lf 1466535)) (node (lf 66526963769431) (lf 9371954890327439704108) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 1112518865097424988) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572230797) (lf 1026927927625547800) (lf 8707908158857985982556) (lf 121506572230797)) (node (lf 95509714830349899919622172) (lf 9297915703657241051164) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825364451415) (lf 7896107289032050409536) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768237) (lf 6051198665889813790732) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 73733) (lf 3178765) (lf 1152999578522697742) (lf 73733)) (node (lf 7046766629) (lf 1026927928967725100) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 9150539910550412492830) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 806222408020246540) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3244349) (lf 8191345245313766752282) (lf 96217938911367)) (node (lf 385069) (lf 1035937878545055816) (lf 385069) (lf 385069)) (node (lf 1695945) (lf 7822203208151649861676) (lf 1695945) (lf 1695945)) (node (lf 16040943847) (lf 16577708126) (lf 16040943847) (lf 16040943847))) (node (node (lf 48932092846101) (lf 3309933) (lf 891802892078989348) (lf 48932092846101)) (node (lf 8120705081) (lf 7822194189957278826520) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 8412553062806469427246) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8559928836122088685576) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777399830) (lf 954848892238331932) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103915996946589) (lf 7822203199355556839452) (lf 103915996946589) (lf 103915996946589)) (node (lf 122609976598687) (lf 9298276011418640646208) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445872513900345131228) (lf 120955675049996) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 8560289127390813863950) (lf 4764917767)) (node (lf 90067113590792198824411146) (lf 1026916381881040942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 876621) (lf 6862972514117985091624) (lf 876621) (lf 876621)) (node (lf 15638257865) (lf 1062947927746248716) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161240211) (lf 3227975) (lf 15570108458) (lf 14161240211)) (node (lf 1466531) (lf 1008923973604081750) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 9150422824656682041388) (lf 1744981) (lf 1744981)) (node (lf 1958121) (lf 846775147242684452) (lf 1958121) (lf 1958121))) (node (node (lf 50031738740763) (lf 3408249) (lf 1071965570347876394) (lf 50031738740763)) (node (lf 67624059232299) (lf 8265042148516679974936) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605909) (lf 9371846805035894243374) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284712) (lf 127552476479496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15235063971) (lf 878300893987373086) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 9297996768450533867548) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 9150620998433449492552) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099734106302) (lf 990868890009813004) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 127553281785876) (lf 40134926082057)) (node (lf 3020201997) (lf 1116999922052169780) (lf 3020201997) (lf 3020201997)) (node (lf 1925315) (lf 8265006128515753967656) (lf 1925315) (lf 1925315)) (node (lf 7449960491) (lf 1153019920428040206) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108525670547) (lf 3473751) (lf 129755660517446) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 1144037463741677664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9150485875051465343020) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 1071960077420576828) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069845) (lf 3408255) (lf 8707854103567829532742) (lf 51129237069845)) (node (lf 33539064504349) (lf 6862900449926877265948) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 9298194936729743179822) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 9445624753240890982408) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229436579) (lf 774711504212951080) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575997) (lf 9371900838335818137628) (lf 8657575997) (lf 8657575997)) (node (lf 59930430971941) (lf 9150593984532266614870) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249067261) (lf 8707854071681992327180) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 108861181181966) (lf 1335431)) (node (lf 11745435815) (lf 878300894926897196) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504854519879) (lf 9371702681051725103134) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 61029808136231) (lf 9127223304) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3359031) (lf 103364428267546) (lf 1155085)) (node (lf 7449468943) (lf 1026926277485690944) (lf 7449468943) (lf 7449468943)) (node (lf 7449862223) (lf 9298167911833444024360) (lf 7449862223) (lf 7449862223)) (node (lf 16980484325) (lf 16577429564) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893331) (lf 3539297) (lf 140753058660456) (lf 10268893331)) (node (lf 2023615) (lf 7084306412609045069848) (lf 2023615) (lf 2023615)) (node (lf 66526426882073) (lf 9371972904725949218860) (lf 66526426882073) (lf 66526426882073)) (node (lf 7852564565) (lf 1112519964743286878) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730837) (lf 1144021517937393688) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 6862963500321660567580) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 8265096213702441074752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180221) (lf 8191020978444014092300) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 891790797451083790) (lf 2483200005)) (node (lf 92919941079177) (lf 1135001673426501676) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 6420241649148895789096) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 16577036300) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927837191354310794) (lf 3408193) (lf 11006574628) (lf 927837191354310794)) (node (lf 4362444841) (lf 1144024265844047944) (lf 4362444841) (lf 4362444841)) (node (lf 1843405) (lf 9150368781461153497132) (lf 1843405) (lf 1843405)) (node (lf 16040911023) (lf 16577790056) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573028832560988168) (lf 3244399) (lf 1062939679261392932) (lf 10330573028832560988168)) (node (lf 12953526453) (lf 7379481339386699038744) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357961242) (lf 8412580084404233699374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974935) (lf 666607517547266056) (lf 974935) (lf 974935))) (node (node (lf 122606218076303) (lf 1008913529384468508) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 9297942725255005323292) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194654) (lf 8265096218100487585864) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9335178535360133824700) (lf 130851279847436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3162395) (lf 9445804900524521013262) (lf 11208302727)) (node (lf 1417261) (lf 1116999921649516590) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 8412499016312405999656) (lf 876635) (lf 876635)) (node (lf 15638241449) (lf 12013649934) (lf 15638241449) (lf 15638241449))) (node (node (lf 29139004497941) (lf 3162443) (lf 108864268189756) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 1117010368419266646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672078421) (lf 7822284272944942678060) (lf 64327672078421) (lf 64327672078421)) (node (lf 2105581) (lf 1112510065246175268) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957988797898440714) (lf 3506553) (lf 1153049056546455594) (lf 85232590957988797898440714)) (node (lf 138001394393243) (lf 7896161310237346398232) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 9150539919346505515054) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186360) (lf 6936714436824497684488) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29140078370853) (lf 900827138461597726) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 7822320292945868685340) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 9372081006510169096264) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 1152998479011069964) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261111943) (lf 3522857) (lf 8117306064141126238228) (lf 110512261111943)) (node (lf 7315234829) (lf 900827140340645946) (lf 7315234829) (lf 7315234829)) (node (lf 8634058124478226382986) (lf 9371810772940340330536) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040943843) (lf 1112479277846396948) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525703317) (lf 3277145) (lf 14898937944) (lf 117108525703317)) (node (lf 466995) (lf 1135032459752079460) (lf 466995) (lf 466995)) (node (lf 103367511405016791359471638) (lf 8265096202707324796972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 1112511167039520838) (lf 2023603) (lf 2023603))) (node (node (lf 33537050976269) (lf 756688309610414104) (lf 1062970465587003480) (lf 33537050976269)) (node (lf 68723570860061) (lf 9297870667660967264284) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 7822284277342989189172) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 8560280116893024223240) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125906229469349) (lf 878300894658461736) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 9150593952646429409308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304280612) (lf 9298185957018279116896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067233) (lf 9445795892225754628108) (lf 17249067233) (lf 17249067233)))))))
set_option maxRecDepth 524288 in
private def p35295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83a432c94310c91e6e3cd87a70e194aee2e18908a5730b6416b802ea37746ec34752b78046005c24b80ae926f0224043834d0295170e48b89368b7f170c23785bea56b11c423c85bca5671b0435c847ea56304a428252418e860fac92047d98e861f621b0c3a70ede1ee217bc2d507420be417b8361009e07d4068802e961b0b4c07e834305f12a9616a92b0905f258c41741cd954a07345868aec91d323a423052b187d20d823adc7410eb54abe04d92788b631d042d852ab8e821994903475f8e821d7a4d6d2ab135a0df44d252ab86fe0e4c510526988f611cc2e092ab0b7525ce93489729263259449851d18e824742949c09d01364a4a921d24305c14ab61a891d0a557027404d83e3025a071a954c66725414a9e1f2880108090d6e166815506b52766166835a913b0f2c1e889d9113a27ca952c97512e54a8e333866501112a960e68aa4a5431d041a78758a53f14f40d9815aa53b0c7420248c992ca232294dd1bd106d16c633585b0a533132c283529788264a5642088bb11a14a4e1f682a70642071a44bc95b112d4a4607182e0915725d4455528f843e0a9c186824ca51b027404d80991f723e940d98f8aa4a3197c928528b8cb24a1a944c17b1e894a1e1118630a4f30f8493c5285823a131427f528395360b8291ec741069e48f2940c7410cc61d6293fc741247949f6396869f0f6d49ee1f18404a4f3087c1534aa98e720cc4554527787de1b0c158c21f056149d63a0834f0e4a199c3ac47bb8e061eea92cc72d24b149ce1a3927187ca0ffa937c1050b09499e39c871523621d4c478d26911e122761f59266905720ac44e42e185960b82936c7430ed21f52926c0db013a0264926526b85a60ebc19f873105f149a64ba895490fb252443e5267813a0b543ba8368a0ff1a943de5063918225664ad89589f2f41fc831817b1f2d4996414895e85fb0b4c17e52638d860aaa924c09d05aa4922930c87d1292257292fc2d3067e0be292ec6a50525496e35287b8a4b31a7c3dc525786761ce4165871703be2aa63a982df153722544ab41cd839a2bc43f78a9a839b1fb43f98aa88393072418e81cca4ab42a421c90a0a49b49340c0925382ee3e92928c72d0d3e182c38087b6a49f429c1aa90d4918720ac461524d813a02647db907302e64292925c5e30c1521664ad8858a4930f7c1b04929929224a24a5c7410e560d143ac482d905a252c3765247912a215a79dc0e303c63cea922c5e30c61490e45f889592d62252920c7750fb1227e416889f061124964ba8924a47f08ac35f8632a47b1c943ac523b8e0a0c9a91cc73505f5216e0bd9072905320a442d523785aa1d0c3ba870ca46b0b4c17b42fb85a60bea919c3d304aa1d941acc2cd06b12c363f88b0ca463122c13986750d1d48be4ba88f0855b1da43eb42ab85560c6c156522ba456039a916c1d5045d48ae466885192862142914c4cb09e11f062a3816885eb0b4c17a47bd8f821bc43de522785aa1dbc1b352258e8e04942658504a4471d043939200a4430b541b0521f8e82487a8fdc72f0f7d18563a091fa8c1f1d1411385eb0c5d101e30786f30c29054626e84e3201905260a883110291100e203830d080531ee63f8c770fce31ea90fc34f0e521d7290ecd0b0a2e344290dc7330c15486667187e91a2d485e40183e50fb148561a68250a42701348dc52118132012c054492d919e1934412c8251259483e04c8289092e0134055520d9266232e4a988caa4170c6c1ff45018e7e1402904c49500960674054520786961d7a47ec8c912ca23f2218c409086148163a085b1869e1d7a129c253063a1f6a27ac7470d7211fc26885b10ee6141418e87d889df13bc37a84f4a4071bc438184ec84a71d0c28287030fa9093e127830f04a548061a7875c96c32d845b18b670a1a2da28ffc10509e147f61a8875ea3f70d443ae4c9b9932326c64e850d192932668fd8c990a2232428fdc5170a42323a5b0d1f916ca14445b051f98a2e14845af51f7813602f28fac22b0bc618ba8f9c7270ead47c604d80bb017a0224043812d07da0d348d751b9813246e240fc4151196207c499868c84b3025c12c51ef92c622028f6c837118e104c26b80a302e2162a8f5c4830bea1a328f4c33f0801479e41e91e59286241a8f1c5fd0829478624185fd008610528efc72d0e1922264128888a3bb19e423f51cf8bf2105443bc8cf104a21dc8e751db808610540f591d9919e475e48b88769107259444151d58a9a11fa8e9c677053609628e8c7250eb5473e02182370bf207a28e6c089010e472e1a6824ca39325ac4a648d392c6234a8e3c01f003202228e2c6750d19470e184889312ea227a8b9c43b22e547061f682a8a37f092404447f987e21da43fc484392c6210a8dec96310bd21864308965108946ee49b8917107d46e624880aa90eb254c43a51b7895202f28dac301060a0fe28d9c5590e361e4248dc91d123546c626284fc8ff31d0c2d787f90fb103ee07780fb005d46be3a28223064d46b61f5877506c9080625a80c083e707cc100802ea3570d340928507234205342558061010610c28d4c34902951b263a186c9234f08ac31a51a5844618ba8d1c32b059607941c082dea34304942824dfd8e7a1cfc6fe4d3b87960f3469d519f8bbe18820fdc1ef03f600ba3a6c7390e992d0619583351681) (ReplayFast.packedGroup 6 0x4d36065817702b54d2e093812b005d4d2639984f2a68f121c3c28692a68b1ccc309534390be4a7a9a0c1d304b14cfe93388c6a67b17242b151d58962475299dc061005d4ce624387850d1d4cde049867511bd209e33a81d3104e23a2999d33304b14cd6346920d253d4cce44588e88c4b075c31249279202249a995c2a104b14ba626e8412a5cb075401752d38a760572964c1810072028a94fc4e508314a1648b86aea4cf14ec45251ff8a7647e6065815ea3e3187421151ed8846474e35791b1922e236a8d5c0d102d1189630086250bdd467e25a92eea16f19c414f86b08c5318a42184aa9801a02d24bac4af00ce02ea4b5c48523d925a625992c88d83016c8f844f58d8213d24b2c4cb2355258e13e9316817f12d405f495b8e2e2aa24a9c51124cd254625892e8929f1cfc942494d812a4a7a42dc17310b5252639b91fe84a71d0c12949438a5e47e212bc09704ad097604b825c92771cf48cf46238e7a188a310c73d0c41096e04b825a9243025c8e9435d859a0d7227ec73f09f9247639f91b08ea31ce43a847558e721d523a7c7390e9d1d4e39c875289ff1cfc27f47c98e761f223e5c73b0f951f3639d87cc8f8f1cec3e34159812a05620afc09502bd057604a815c82b702540ad42e585960b9216fc2cb05bd0b8e16582e2816b024c05a40a38122028a472c2d525c9231625990b691672314459487f918a21fa42ec8c510b922ee4ad88e49143256c45048279176209a445c8bb111521e645d887890d322ec43448539176214a423c8bb108d237e4b288de90e7259443948f9923a23e2477c91d11dd21ae48e886a921b2524490490192d6253247fc96b12d122b64b588ac90db25d443648ed928623fa264c953099120764a9881c91af254c46b48e392c6238a452c9631149206e4b1881a91d7258c49d48e792c62432376c9510dd923964a786ec8a7f240429f44c991da1322471c8eb09911186472846091c3238c23048df91c21182453c8e708c1229646f84608613229c18448a3914a0c22450c8a3061120864508308802320840084827904e0042411c8230021207640e80109037206c00852cf813a026c0e452c3888e17d401b881f8906207a956c74125594aae40992aaa50f1d14943528b8e8a4a2a958c4d325610ab63a182aca5030d3c940523f8e8a48fa922c745248949ce4009272a42f1d0c90b47c1813a1f028f9c74123e5481e3a09206a4031d0490051f58e8a47d20b5c09d02d5059e04e816682db02740b6416f813a05ba219c409086510b6204842c8173026c05c420181360802060c09b01811f563a187d496830cdc5a0436985aa0da21b3c2d506cd1f763a187dc8faf1d0c3eb4169813a05a226ac40b09a902b604c80ac815f026405740a78132029a3aec7410eb91d663a087588eaf1d043ab47db8e861f6a06cc2d901b10be616982f88c631d1431851a78e8a469a31ac7450c6918b63a2862ca3471c848d151a58e8a4692317c7450c5d18ce3a28632885f102421745ef881a17ba0edc2d703b502ee04d80baa36f026c8db40ab813202aa054c099015146863a391a08a071d1c281450b8e8e142a282c7470a0914263a38508817b12d405e46ff8dfe4b0a93ac4a9259d488e4029274913b0f3c44e46638cc6488a6fec7391bf925064a089139286244a418c8c9106125162a2932a922f245c4a251c98f8a1ac202ec05d00be0c9a41ac6710d61023e45d8834811b0234009808e88bb0c2437691c91141091e22e845925a5084e12383268417084c00c820a817b026c03282a301794cc639687bea65f0cfc1a4810aa65b06ec193532b8a861c32994c349067e0442993c88910cd22a618488c511514c960148110a6470d1c1fe53218092092410950b7813615340df90b6a63f3ec4871817b213d4c5e13f93169073259441c531d83fa093a98dc40b08fd4c6613f826522a14c5e1338fd2a597027496551ad85aa46b298aca9d155a1f9c5534907920e250c46652fd8a82161285bd2fd02d13fce85b8ff302fa3eaa85bc179030a42da989c7730fb14c463c6868ea5b332b464f87e71961220696c8880a61f016c0238084817f026c05f436585aa0fa41b252e7a5ce06140be8fa4a5cf3edc0bc90a4a3fb1d048fe40bf817602fc01092e6a61b0b541b2530b86aa43621b1c2d506c54c263c3878d2221141e3a3840b0a0d4c1e1aa8faea60b1d1c28348919176224297fc01325fd4c0e1228145010925364a686eca603007c10652ff803e082297ec01d017521be48e886ea413026490452f7a5ee01e297dc121126d4be6010847ea5ef20c4426c96510994bd610f82a8a5e716ec3a3812d0a0d213e4a9884e90bf217c96cc963118d23d64ad88f4a593026c96485bd0176132c96c52f180b647da94cc74725311a06340867f0e194bbe04d80bea5a74b4c1aa888710ca0572976c5cf0ac14bae015847ea5d31f4c2e052e78d7611fa972c76f06c54b8e206870c905f01e44178880a5c30d241fe52d388ba116c96952dfa3de24ba96ec935072e22e64a188b8908322ec42052db9102258c44652d980c6141a96bc93525ab47942b352d386aa096a966c09925994b4604e80d10f814b3e04d92cd80b602ea965c0d10a9a05a2964c7470e861712963c46708c64b163a387430b754b0e18b87090c5d4b064968414a57f209446752bd85b6)) (q (ReplayFast.packedGroup 6 0x1ce419e811911412e7608180f3005d0e362828942870f0e1c1c6837b1af52da65b48cc5173a0db45d04cc596d20dc41bb8cc499874a6c0514b69973e330c1c18cca96cf2da45b3549ba93633a4663836d19b1526ea4d8ccb06f23312a4dc373070a330aa02c0972809525e08e89529b9304146e45133883a45b2349c123023e00ba345c68b08ae1a4a7f2c6bf08613f363d6858696d309fc5b441ed846e0b740f64df7a52a028a6e6c83f0145372639b82fa96d309ec13b913296cf525c7f282751f9d2d967e685fd1ff92d5e5b28b6716d22d5c28b8b5896d3147c28c8dcc96cf2d946e28b550a5e37225b2cb691bee2d942958b669bef14c42968df696d3145428d851d16d152662c8891c816b015424e80b4a92f09fc13c827d1f894f8e38b93e28f2b1c741c882e10f2a20ac4b854959156259a5b0c04f0215250e5b08943292a14642898de8a92b37942918df6928714a44a1851f1bc1194e3299244a92706fc93a549184fe1a3aa47d1e70ac5163602a84228b0f161c233858ca91b1244054548b8256048404351cb810e022410f91caa91305b4a148168a90f12a426154858f8a168aa41c8671112096aa40c8e7118d46ee24591bb0145108627d8055084147fe8ff80eb06f215a2a3fc78d0ad14d3629d934ca8fb0a5c8db547b920e15a2a3cc44d098551de02591b928e2066c147490b90d2242aa3ac837014551ce20989070ac551c62489210a8df0514174c2e9021551b633a825ca8d7014c2105469806e11149b55467843218f411e54658412083432d894aa8c71f6c3ea830d0de21d6a900c66b24015186389874ca8bf1afca2ec22b0c5d247e3b485ab242d1b9609f85d310ba247a27ec11b065e04f442a8857245e225427e86e505c11f1e2d592170e0646823b6c02f25720894193476b8ed61db423f43db87b61f1aa2dc63912755166009801f0421515e14d825aa8ab113c03084aca8a71c5c3a954518ece2762a27c71b0abe1e429b7c06726dd51363b187c6a8971c6c19a83852521512688d911f0f0a442aa23c7f707de1b0c15652658e2a14a409e92650ea151161e883f8a8871bc437a85ab0a0a0c743ec54418d7a1f6aa1fc3cf07f150f695987d6a877144448e543987762c326ebc5210ea1374e071813c9ba3058c1b24c878d4615ec3de4c859ba232246438639190937466e986470c8237426e9cdd70c7a374aa1bc3cf20c71fbc19b875120c60fe2a1ac7690fb150ce2a084b108fd50c630e864d8c9a209446d542f87e21f72a16c8a5125e1a3a95ac471256a16ec1f887d6a85721f444c53d5a7aa46aaa14c3e911c9509e2a09416a84b11e42c25423809606740575421831e46aaa0fc54702d950763be8588a2a30a0c8a8541b8e0e1a0aa0cc29725dd209e065853b104d21e643c893883d3074c0f45417896616f2a0ac0431102478a8e7c043239d12ae2558430a82715340e753f78be24af28f1c48323c54b2e0df92caa6af1cd49fb4877806e21dc9ab5411a50a229aa07c3630eee11fa0adc29b02b54c363b7930ca81b09e4a0653e180864f82a06c67128064f2a0adc0950cea23a4434888b02b5502e8ec81e8a81300bc07a8210a787099c9e1537b89364deaa03c1c301754fa600e811082b74fa40ad54058cea099c34694038b86229aa00c4b301754ffe02185fd08314ff633a88a4a7f7235c47053f98096063c05453f7840a48d29fad2cd07da4bc29f9c4b3038a4b329f8c67504ce09629f7c67504b14fb60d380a8a7d7092410746c1895e018436053e5808a4f929f4c00f04b14f9e24a93e5832e02a29f1c3310e9d4f8643b9368a7bf17d440f53dd8906104a9edc8e712054f662c485850e5e1dac38653d78eea0fae1f587d6a7ab0fa40b6536780824d9a9e9c4b3037e4b329e8c8ff0f1d4f3e47688d8885b01ac317842ca5f74bec04353cd91ae218a9e5c5fd27294f2642080a2a78f0c9c0a2930ea78b04b428448fd882623f429a53c38cea47aa9e0c49f11491b0621786c108614efe1a182f8a70b4e1405153bd90a6242a9ddc3e706c54ee615182a5064d4ede2749382a76b070c0e28326a767134c98253b1852e47da9d7c193275b03440b653ab88fe05b43bb8362a75315042c153a783ee00ba9d2c30d03954e8e33b8258a743018c0328326a3e3126c8f8532d837a4cb29cfc3eb0eea0d8a9cec14500b94e6e00f820ea733050c193539780d60c9a9cac6710d19475633c809d23a918a61a1814e895b12b43145393808a02a29c8c88910454e3e4278862822b1cac08a538789f64e1a6e3c61d1b8d4e360f8802ea717042c39b810ca7130d0491a53878936187420f5385a52a10529c1c67d0cf61c32482c8d712094e0627d8420a65719dc0e9932aa6ff2514386867d08fd4df618e82aca6f719dc46f53798c8a2e529bbc8df121d4dd63838504a6a7126c9a94115868a1d6a087c115002e043a9b9c54f0e194c6e3d7879d128a4c6c386537187ce23929b3c48126cd4dbe25791f6a6db1394073536b89c6104a9b4c4390bf210529b3c4e508254d961f587750fb94d8e2f1862ea6c3132c282535f8a76057a99ec53926794d76210935ba6b2104a9a9c5f908724d4a9acc8d3118d4d5e2fc844708294d5621a8414a6a7105430e88c711a6108a9a8c10705f14d0e9a1934ca66b010499a44cf899e03629a7c5c31045) (q (ReplayFast.packedGroup 6 0x11fa581c7650f2129c638c8a7095ff4b9c98f4afb8b260502573c737020a4efa54fc7130c8e2a1e19d874e94e31a1c3b2837d0f1d295e19e94a2827701c409d4a0f873e489a4f4c3d72a91270608d813c913b1ca490047958e3a0b8200ac0150dbe1e5444e8afa8f2b1e5400a847d08d6026c4e08aff0d522b9c5438f93153e1b4c36f82ab14ae0aec5079273068e54f458183ff14e21f841f1837913d202cc81e4f938da6557a573d2491ffe2a7c15e8a5693830054352955c8f2b0054aae8fd315f60a1c04d8795153e557c36782bd058a295c9478a0e8f2b1a9457f879506d61a141cd83b107562a1c4e08a710da60cc4388809b0556295c15d8a0f068e2b9c3f092a716052b9e1e987650f1e25b44b3889711560b841ac80db05323e4a3cac68508f611ac3ef87ab15fe1b44aaf8a9f0762205c1d589c10b122b9c538924d0aba0cc43ca4fd3802a227440986d12abe2a7a44ec89d146b199c902489d941e005436e9207058a2a7a2cec71705bd0b96398923482af20241a591d0802b55b400a8a9f013a026c15e955f14ae1b0c10f9293054e2c0c4f483e7150e0b9494680c32052406c80890250916055c2ce940485cb55b400a8a9f057a295caaf86c31606026c10f82a707ce2a1c3b39293113a1aac04c92af2aba0a4c1b582e514e20cac2c787cd12ee1b6444a956105bd0b96ab68015153e02640ee82912ab50056aae92af002a0dac04d927914ae0d1c538809907660e6c1d8829115fe2a1c4e081dd0eca0f4c9538b0305ca224c45592a506b2276414d81550f9a27a42c792ce85cb2bfc38e89c108f611ac16f82e50662493457d858b0cce487a00ac09b24f2295c04c9249150e0a4c5388099004a005451a821104aa0dd489391511fa54abe04c92af146a07e4148557b81fa052aabbc0fd034555b6aae95772ada2a7aabbc099004a0054abb820f07560a4aabcd01b203a0d54808557781320a42abac0b302aa4042ab9c26d1f794d3e33a81d3269e1a32ab8c52f29871c5ca61556f8e4a1d5a7c9c09d0132026c80b8f9302e6403aab6c2c5141d54de04c82929fff0274a9b4fd19fbe3ffc1368fd0aad71d944ec556987de1f6aab3c7e52acb1d8c3e4556387ce0da2ab0c70f0e2e4aa457d555f81360af41558a56a55f0adc16182c114ae4abc54f555d946a556c54f82b70582295c957d2af141d556e1618a34aab300f49ef4827807e209a7e3c26d1f8d555e1e88895117e0fe212dd1ef237a096c12b845f001e057aaaac8ff12ad271632089c4aa730264a9c8fb4aaa709ac139913ea0c71c44831555187de50d2aa7c7670f91553639b9228aa970d0439a81ff05f555263b385950f91550e3959542aa8f0f8c2005545868a0be2aa1c3450eb955061a2872b246922e645c883caa7f074c0f3553d813207e4146525f8e6e041c92f553ba14605ec87e55398136030c8104af1a14605cc8384ad195a22bc42af8ac4aa6f0f9c910553589820222a99d021036643faa98c2732a5f122c0514ad1aa5e156c2ae8ad0aa5f26dc2ac89caaa5b19d48dd49e38b2216544f1548b8812102ca5b52fb87da021c044948b25f6051410f8326aa571ca430a5529a3fa481404648618366253443080b4a64f14ec1aa94eb264e515aa93c2230499549619082a8aa470d3419355218b6247f4042551f8762100aa8ec1a12a19546e0e98920aa331ecc38655158a821294a8a551780ce00baa8ac5d70b815436026950caa27013414280aaaa230134a4654d58a760d54a75800f29a9543e23b86ccaa1b0a14057439787ee0e5aa2bc67728ad51f6028947caa1706b4977550986860bd2a83c0610111541602a91f0a4cf025433b9266aa07138429a55018cba101aa7fc477005d4c060099300a9fb007c30784308847126c21151d38936474c21154fb8d5e53e64458946a9ef128c22694f580c210c2a79c05b236d53c602291b8872f1e241cb54ef90ce53b6444825ca9d70d540be815ea7cb12549f254e986820bd2256c0670959539e0c892caa9cb08fc0ea8208a9c7033c0a18110a9c31824301870ca9bf128c22954dd859a0f5445446238432177c31152eb87661ef21afc09d0aa20d7c97554db888a4ba28f1c6752585476e106820b03ae0bbc38648a7812a19d4138835508c2229c432888902be003ca3643c58086478c46788890b8617f424181d304da19d48ed946d0d220b6c1a9877d0789536624b828b0159535e02d92fb24e953568de91ef02ba095c0d69418924f121401e84128ce7177c2fa8673124e24eaa69c49308f21a5c2c5442380a6108aa68c5d70985533e20989070ac153361f082a8a997233c2e18688a99304b428254c78ca247d2a3cc49128f124de2268087085e049449b54c588ce130aa47c0d709a9374ea4780a2923b097c0554301865e374a0a0c11d123904ee0a083010275530e1988750a98312449c9539780d24e5aa5fc1bf02dd52f64b08752a64b013c9928210a97750ac171445d8bbe1172a5cc067095e10baa5bc125260952d618e830d029d4bae975816ca737004c9cd54b395360b8aa58c3e906c552be0278111295b00a410754aba73602129f4c04727d20212a54c669049d529e27d84371b79529625480baa11717e484554a38a521c543a854a18aee1cbc3db549f8b5e52761f887daa53712540d080ae89574c1425585049743) (ReplayFast.packedGroup 6 0x99c8e254e585361ac2a16c67128594b7613e878725ba1a3aa3ec04d27cd090613c867528f9084e1208212a57b213444193f1001e074495e80eaa8fb51f49d154d38a8e162a9d7c29b04ce4ebaa3ed2df268151be2e18690904322b441054078336044a9e0c0d103222d82181c095060518ae25684af00ce10c43159398a75f239496f93caa74f1534ad153a38bfa09e4346539992ea47049b7538f852e4dba9bfc29b0d5d4d560ca80a6a52f06540e551e7831e3f4a8e7c547275d3d1e04d805b00924ae2785c05b00ce114a42dc85b1e1606048524f0b90b64182767c207274d3b2616982d704213ace0d595a303513ab6242803d02f63a848f380a29d4f018ca034ea18a7605ec2b34201837e080400e816e9d371d143a3806708653a3e24994d30d513a0e7418185030241b2741d0e302fe41ca740c17f09c639e694b80a29c3f121401e817906aa56340514e178a7614e47a3485fa6ce217c9a64cc7998e139426e8e80998f3a0c2718f0a99874d9c94a92c89663074c924496ba216060483b48e583a64e8a45cc49326fd0c0e29e88a485a314e433b93c0859f014cac742c9824e04845b042a3a18205ec84d425781863974151825f013e0c0c24980c711723a54146803d090a024416782cd05a225ac051817105923a6c70b8e1f2b1205fc02d927529e601247428e79052e0fb497d854701a2095c21a816d23de239245cc6dd117125ae41f88371112206ca3e82568607031c7568e1f29e61b7414b88b92b5e0c0a45cc2a3050e1b4c76446eb896606fc05d42a381860a8c72e46e7814622e41ca42ff803a02ea151c2a305a20b34242803d018e3a6c70f827b24ea06b417f8e852b12330c0ac42ff818e387ca79829724ea016c1518e9b04f612a417f809b037606fc1818eb30a8e0fb474d8e1709260b240b8817f1cf2011c06892fb089a3a9c2848ea109f628bc9d542ff8546031c7568e1f2b5e53cc14b830285470a8c3da84930aaa1a14242803d018e387cab0805b24ea53cc14b8ecf1d0a0bfc181c96b1d290bfe1f680c71c3e385c1b5830305fe1bac37382c9059e0b2c2428171014205cc73c804725f610d48e78e8f05da0f1ca728cc70f2625b442c813916620d249cc4ecfa4ea016c25481990a8e06fcaaf85891d66135c2e385db1d9e3a9c3a5844308262334476853309ee13ec750844d085d25ae16682cf090a00f44b542a38592121401e95b10be2031c70b8ead1c3e016c93a94f305463a149c7957f008e218c97d88cb26a90a8e0638e1f29e60a5c93a83ed0dba0b341678485007a06ecad9805b1c2e026c16482cb02e202840c08e7901a2011ca37876d064e287c15182ed1d9156c61648485007a031c70b8ead1c3e016c93a94f32b623a149c7957f008e218c97d88cb086a104c26e8ea6ab63031c70f94f3052e49d41f686dd059a0b3c242803d037656c4ad9ce9512d709944b58256ab63016c70b809b059205c40c08e7901a2011ca37876d064e00b410f82a3041a3b22ad7c1851d354dce2a89372ab5b119cad5c4790d5156a600d802d0411569e98285c4ab4b0b9c10555a381a205baad0c46308e21aa2acfc7352469564e37887010c213b267648eb91d2a564c74753b180a24ec2acec747025a0c9aacdc3bf02c60f1aac9c2cf059600f413585f92b36564a8e4c49f2391373621c841492d722246e648e591ca25aaacdc88510ea07aaaccc143261d555e090814aa493010c92454918fc6555a0f6c03f03d94d0e0209342a66b121c99a496992ea25a2993c263264d33162459490870f0e1c6625265867a4992a1bc711286d4dee04b937aa6a7010c9a949658e8e2592972c48125c92a6e1988a9aa9d714eca754ad182e22b42210c49d0841536e01b94daa3c7099c8f154998a1a5262a37c04728dd375e38a8dd6a6d3010c9b453cb89064f2a94fc041253d256e165895aab0317b4ac0555d892e557257dc50d15f5538e02394e28b3b0cc42ce54e580925392ab3c3d12acd163624e858caa9f0f5caa75479894651e2311c63d0c45565e24880ac990f202c64353ff89064ffaa29c33128a551461eb9450a59312249645423892a508aa8ec4952a39497e1d6925e900f201c9564dc986863722a1cc7312871565609292988c4b19fc31252b18e8e4ac2940c7272501564e16682cf0cee0972ac8c40908fd563e21c91f0ab1b20fc33b94ecab1704840e7558982f23a6aac3c3e1055d56163da955eab07092404645a18a721682ab0c6dd1d714e3e01e8e791d0a06049af938f2ac156063bb8682aaff05ec9af557d89ba10dc493556d8e6a182a9afc2d1059a4d7a008c8510021558616882cb09ca03aa968c19325a14f2e13c93caaabf151c0cc858aaabb0a2c055555b9196249aaa4c5c7290d54f693a91c129e5528e22891bf809246faa05c3510eb54e0630e92c0a6e3128c217531f92b222ba49bc04500c2128c49b52e790ea2212972c4dd26794b8e078802e8adb15b423f52cf88fe4abe20592e2a527065c2a38491013212a4a46928f802e006c3e081bd27554a363948756a4e714e424c88a4a49b16bc3ec5249a8161052913c04b015d48062658502a2a314e49e04861853e2182893c05b24ea4beca79503d874e4dc254dc59d15364f8a7ffc497015d3f4e068816680d7102403592e49f2712649c046cb824a052a363c6c70d96)))) (q (q (ReplayFast.packedGroup 6 0x17a431756c1acd658f400095b7125d5afe28b895aad7b09a49a056bb88de162ab5cc36302d95606016958108fd597eb2f8412ace306fcb385647a73e1712accd5991075505e2a681bf282d108e2499646847310ec2fc861d0472108aadec54d037e05a29d3c1bf274d4f2606895bca51f4f2449c464d892a026c9f38547032e4a3a211c64d0845209e2438097104d5ade0c196b58f1a15aab59c0011f255ac6352858884b319dc41f88371112234c12c56af810a0c3caab5387887a4e1aa7dc67729f6239212cc259001a47c2b56c5f71a315aae50f81e3146d5aa638187b8ad4f04942844dc59b9e094c6e254ef8a7a05d41aa81d30cee09a4a7791f883d70b740f556a584da07a22abc557082159be49e893f1192235c20a800123e1465e2fc91969d4f12cc7534feb808609b4b374fe7ad4a3fac2218fe6ad4b10e421b8fee9c8f391c7228326a70317e49c056a38df6076aaccc8cb0831346668c8c4b0c82346a794c79d0f5e1a749674f279e4e3ca419347bb8dea1eea9e3d599278d59267618ec7064d5816b029648ad4304840e556478f6a591ab4fc5ad0a0954663d696468f431e84a8c569d873e05b291dc6f924755a6e3dc96998de61a0ab46c5f925290976b46902282bb05640ae800f08be0972a09d41302d95a5e27184dd2125487690e8d1a96b701c45ad569589ca138c8bf537180c211349b8569386420c3c0a556918eda08a41935687ad0e4daaac8c13509c62d4aa6fc17f203911661aa845888b7537cac8845288b3116422d968f82be003c12e568d830a4072b45c4fb1bf717343e28dfaad1311e42c55687a6b2108297ec5d725f95a16886817b21551bf637e84eca5134a247a95485894214f40d994849d1f1ed4747539d808e02249ce808cad070d440a55681822a1d6c393820ea35706448d5567f894a1712b3ec2d305ae0822a83c44d2a0d59ee2719020acf308e40f456778bb24422b3ad10709f64462a14d2d1239e50a4a69567384e6406ab18c2d32c6159c625992ee95371f8454d566f8bfa56d4b36d2e703d159ae33893deacd3154c23f5667abb256caaf9c7872be559962fe9612ac9b5934222843b22d145ce18d8634a28f23249b54f7d8bfa17d48a34f77a2e63df421b8f76a2e711148b95295890a4b2494a929eacc70b444974f759eea110c21c91689eeb45f421b91749ee359847ba844308723dc27bad6611ef610dc7ba5661888e111421d916c9ec33d8c21b8f60acbf233442880ecacbb4ab4689446188c2596e8f28568a67f4cfc9b34e2f9c5e38b419356598a521d4aaefd5df08291a263388688acaf00a400c81129d0300f42428e809b331f943f08d98acab1df48dd56538ce24b0ab28c4fb0b41113e22795069bef00f4242957d030a37daa3ac35502f2096ca3a564f8c0e1804386564d9ef210dc7b9564b807a160c2c484d702e239e2b24d07109ba41cab23c54703321622b22c047224d590e74d80670812026c02392b9224d4f0617693c0a9a7064ca694efd9d363bf29d4c48d0bae4ea2b14c1732c5251d2b20c35504b508062a68200ac7f17e489f4fcd833e3f32b1ec67123d558ee2fa963a9b9b121401e85f51b9958ee242803d08724e02a3fc4e50a7251faaffc0cf2bfd58e60c0878523750c0e24c8302ac6f0eac201563580b646fa0ebc40d03ae00bab19c22b0c6558c619f8326a25b09dc132912ca68714ec9a1562f80ce12bc218962da6de08ac9cc562b89ba51eca6d5629893e0c0ab12d4db0a7658929b5c04126d5589e09a817701cd589645288c6ac470d54a2b490b8ce24d9c90695888ac7158c485934c91fb04d447e45638a7613940bb8562ac4314eca16561f853619dc0e99332966317e41308b30ac3b237c49e53fd812e4ff2486c90d0bfd586e3fd82acac334ac42195617843e0932b0ac3e107fd584e24184152c234834348560f80a63e4a8a8c67122a12296338849b11495836338849b11bd536e24094daac17205c201560984fa1e34a1654d582fa5352b03c77706cd581627284e321f9580e13e90ccac0343f43c690e0abff03440e555fda41a57ee33a82670d1d0b4604b82d0abf313747a852dd87ee4b72afbd2091e7157d602093deabe719c434755f1892a06742c553ad831e4eb2af7c92912b920b64168954914f14f4453528589364a12af6d58d119d5056a0a95b4abd717f4ac655e9837e25d2175c14505d5579e463800727b94a1630e9284abcb0edc10752858bea19c42418415103e4b0446782b32509578e33895ceabc30b64169870b0dee13b40885525863a5492aefc8cf0b861a2aaeec3e307620ff2aedc2c1258157662fe85f52189575e30e90ceabab17f440f55d3870a2a6aae8c5fd2b65520ea418158ab9f010c2fe8279103d573616982d7041d572e0fc8341076e0bd247ec04109c623f2ae4c1a1051d571e30e937eab8b119405555c385a60b5c37b87090c16083aae0c31b039556fe122823f064d56f60c8816cab77227c43d823cab73048419342eb85d62d82adbc8d323e156d633a826d26814b7e2fa867504ce4b7c003881eab6719c440f55b18a7605f445355af86aa439a96fd3c325be4fc2ad1c3e705514c0e024805b03864c0a9bfc67726fd4c0e98183269d3712bc74d558d8b865582ac4c27d26210bfe25981bf05fe05baabfc03704ce08d42fe81e8aac3) (ReplayFast.packedGroup 6 0x20c1a6866904a1087610e802e916f4f14958850309a205ba1cac1d306aa5b1c1ca82bb2d9622daba5c7710fa95d260cf8e8eae8f13ec2e68532a68717f49a142d189020b42b1ec73704214a3e01e848b251e58f28eec09b096a4772a12c46928495d164ba80bb00c61422a99d53321455d0e92083f10392073c989812702d959d6b3a90faae831bc4381921109e15cfe2be83b50f794f4638b93e327a2255a7b6d73f1eda3d92b9fc237046a3dfab9ec5e50c161bc4341573b88424d648f057398812114ab9bc5ad278959e601a9678ae6b596c49a530ba1d24c2c85548a7914e406ab32d5d92e66446a96ac48323c25994466845f25a95996021966488571bc42155669805a076c38387010bda59a26d6c1210b5e072a6d5cdad1b4614346d552f989524be48db56e788125b9ab99c5f50bf2431ab98d0ab03664452b73c4a308fd10ae3808612825f4ac4017842b025e1422b52c6492c57078c86252278336489aab0c31b061a092a967d2cf24124442967d2cf1eba012c24095612372483c12f90cb21ba074c43b86dd223d558689192cf1eba124402593f901525bf4857817121da14ec3c6910728431204b1552cf8922530490493f92dfa05c488890af21da441c240853b09ba5084891878d0ad224242e192cea8431b74907911f21ba432ca07c44316614b3e240878d2bf643728e9c67723a521e644589388f5f5a9443c956083831534a1093ad03825baca07479d8f3a1a5c3d792ce81cf032c0ba80e6a8bf10dc210534385065662941c5fd2685489e24b828b244d490e3b2878f292a27627bec34105c935ee7be919c9a1343741aa90ae984f1954a2f4af585a60d041934ae38656490ca224ad7871e0df46bd49f3985234942cd8d0c93cb1c5c94193e293c7278c57a8ad70b3627924f1c9e315c6164c4f94c25984a3424613859b1a2d3096b738c250b2230b2b73c5930b2a343a6bec36f07120e046be56c1861e0c840a74f5f9ebe4c6611a8f6d847643127afcf6d046e3d7a2b1c4810ac509ee13d93189b631fa46d85599890a5662933c37924cd5ae619a943eac8710e4b605517889a590a360d5170d814d0e2409342a16f128485b551b84c2546a9eac34b2d712f2606893d48e471c8c5e4563587ae5b9aa68c48d29a14ece2289634a53f120494f4689825a1a22094c12927654d3e04b934e8ce717ec33953ab813a4eaa999c0972665476eae691daa813013ca0453d988f24f62b97c77108fd5cb6a4f956925dd5cae9b780d52dc5583e21f960eae5307f4a835727a9ee011432c950685d703449ea82eaa9031264a404dc7887a371aa81c5c92a055c962ec90e4ae4709242275403890e19c4a019394966308dc2408b30a3a7187414d91d2998b19c466254c784be59aa06ac6bf298d01a603480d5085e04b43e05389891a1024251876b0dc21b743dc48df83e24e22344c5ad26c1155e2fa8671090624c446488df0aae1a22896c27f22595c8627184dd21095c7e6768cf70a2233ba756c7851d595c7608a810a9bef09ec6fb571ba5be3f5ab8cd50523625c5e30e867109361abab8ad21b0e661c1c2765713a07e10e482355e5abca08326f2c6c307de1f5a6f0c32d278114566f085151b7a14ac6f245158a2a145c6e05711886e573ab87cbdb058a2e32b86c27704fe450a6f0cde11b7e146c6f4570badd20aa2b84c4e309ba3e72894d55304ee44a28c0c707234136c63f087e71b61423e8c084e5211d566601e959896cb5c1c5b25599ab32028ab83c5f50bf23f3ab82ce71018639529bad4b900ce12a42188975236e04b49ba945eae07151c0c985848d8b1b1411596c2aa9310d4aa4548189f61724abe94810b415c06145929aadff065446256fd83364842b7dc6eb037e0bfc03296f9ab464bbab7bc6712b13121cac454d1894a5342b7ac7290eb95bce0df85c0ade30114aae56ef92ea521c2d694b88a0f175c2a08ea7013653cc36186bb0b76141ca1956ed8bae15043da819f0b113a862448ea0add70654a8656c786aa096c45a8394ac3f0984b0f54bd823214c4a6e94bcad73204c32d8758aba7089c01755bf8fde574aa15c3490d954f0616f942b04792f2619780e305c518be32a87570ebe1bcc187862e96d3196c8f942eb89de0344175809d0dfa5b1c901804900ba2da40828143064e56fc0ea820f005e1ccc9574b6989de0344901938b278213b426696b88dfb1bbc37e438796d20e1c5e48bc306de2f125e4c38106ea2f2265cc04f05da0842091c121024602ea267c4cf18920adc62e44cf85760b0465c40f7824e058407b84ceadd347dc1f680ba92d725ac7dd56e78ece0d62b72c4d302520362b47c7290eb5222e434888b2d1d5b8e03384af08615b8611b8b30adbf0b5c169804d05120822b6ec2651dd9545e04d82d705b21024a8b56db8cf2124ca1956d984ce391ab6bce5704ca3bbab6ac71d2923524416f56d1ada20a6c14f8e66ada708dc7764f019e0208dc76c56d19cea0a647785321850e181499056cf808a1c2437b82d705a60a1410882090492182a773c27504c23b9ab66c45f0ad15b2e43a81e6ad930264b6441eb83a600fc0f556c9808a4cee16b82d908124cea17fc54d05fd5b1e37b870b09d92f765ee83791791499e38e8b0288b346f4243827108b2499aa0dc70328354fbe073800f27dd5b169b0858aad87)) (q (ReplayFast.packedGroup 6 0x75a4d0c9c7138a26824dec46d2a1d10a639a82d3248a178c9b184090852109435b8ecf08f613524b9c735035e18dcabd8be72aee37fc5c5924b0da64d8a0d7c1af07b72034201437b80b602e21aec80f080506beabd8be72aee37fcbb883e32ede30345fc8ae706860dec9ab960b06ba3f8c4b98bfb16e606bc5f98bd51822304c5ff85592ef20f6c4b38b02835f2b9c5fc8c0d2ee20f8c6ff957b17ce55dc1a1837b26ae582c7f1897316e62fecbb783c906ba26f45f78bcf1802300c3f083db12aa18a4a3081af0a4a020c5f049bd95ce37fcabd8be72aee3f8c5fc8c0d2ee20f8c1a1837b26ae582c4b98bfb07922dd45e68b7717b226f4a09859517712dd65738bf9181a5dc41f18dff2af62f9cabb834306f64d5cb058fe312e62dcc5fd976f06ba161c5ba87650fda18a45be83db17ee1564290916296fb1fb44aa896728c22a1c8d9852b171a020c5ef497397a22df46058bf1180e2ff42ca975b12e530565f787ed17e52fee389871f17e52ee63a6897312aa2f5c952956496ff07e432c824c96e73f8c5fc8c0d2ee237fcabd8be706f6582c314975d16e60a545bdc6df080506be5bd8bff171e06bc6014b75982a2fd45bf8c0112e630425b9cae7063e07d4abb89b703ae0184201957715ce161c1f1859316e616fc5ba86db05252dd68bc9191230637dc7fc4b7387c652dcb5384d1094a17022c9c58f2d4e164a1aecbb716ea2ecc5e08bbb17721c7c2ca8973177a204c08a41af8eca0b3439c821706762a1c4aa88ab254a227cab2944d035e0a6c1ae49a580de053a1bdcbf92ede37fcabd8be72aee30345fd977d056e0dea4b9c5210fce38321bdc37b15ce2fe46ff957b17ce55dc606976f17f656bc38f977107c60f245b989a5173225ccb058ba692e72ebc5d887e10b2a14844b94bfb95ce3f8c5fd8baf174a2ec45cf8b9b175a1d943f090ed07b6259c8d9978097f74c5c5fd960b27a94c5e98b90e897f71b6c5fd53d5a1da0adc5e08bbd0fce2ee27f1c3430e56204c3ad49a5aa820d0c39582f9134a269c5cd82bb170607c4110807b0cce09421bdd57b17ce55dc6ff976f181a2fe41bd8fe30e564f545e88bbb17520954159914f0cce2e427f1cae706863f8c5dd82b717513f8eacf81ff170e4c5c874860517f73f8c132914e970f2ebc5d28bb1173e2e6c5d68b830e361f841ed8955150d0deeabd8be72aee37fc5fc8bfb0686567c39a82f903fe07dc201881306f5272e330954286f7100c5738bf91bfe55ec5f395772b5e0decbb883e307920c7cbb78c0d06865d6c5c3814f03ae2e6403e852513952e665ea8c1106fa2eb25c3c7df2efa2e645c38b9705662eba5c3cb8716e62ec42ca9781902e2e9a5c3c37d05662e1abbecbb3177e0df45cd4b9992e62e645d9837d177d5d6e38a871b18212e664b98b9917aa0df46084b998e9a0acc4aa8b8717324a94aa74973975e2ec45d6956512e61d325f3d75b17cd49869308c378676085c11e4c2f985e103c61b4be797ce1254904977caeff0cec6eb57798fda1f8c6094b7f98022dfc2ca8c1497cf0d0cbbc814e97172e2c5f35779aaf65de4a605379aefe19249bc577f980e192c5c8577daa125dee02680a8aef303f40d356bba1d2098c7ee557b868655ecb5d57778c6e18c4642576d8a8e160a706c74d12e6553a5f1ce0d17c55aee5fc977107c60d0c7e9814aa8e32ffc5fe8647171d37feb058dfe88c7118cb5d4dff82e25dc41f18bf915ce100cbae8fd328e25db457f4de7a21a43a40be90aa85e70bcc2ad855d1bdd0bce6f3855f1bfd075e17980f102020b4c11081d708ea11dca4584d4a8e305c4a38975caeeb32442af8c9eaee7118c23385c0aee30d0c1fe576f86860f841fe576d901a161aa3ac26f28e95dae1f181ca84530f84114963099530d0c0788ca8936f271c4db9538aed31f9c60a576797fe30043f08c02937b2f345ea8521179d26de4db852113795d96059825520655d8e0ea820caec3119423a8584aebf03c40a5568988d25a22ad7cba5179a0df45fa41418b3605025f4c75b02ae20542c34be597be2fa42ac8be0951f56bc86b49cb97d22f2c1be8ba282cf0f8c0b349ad8b7e164c872437b935a28fc547837b13952e2e5c5863f0c962e4a5c5cb8b0c822f9226ac4d50ef61c328cfc69f0c1530363a183e52c61071e03e842900da467c319416782ce071a5f3cbe7172a190c606575d8686052abadc0fd23515d663f08ca09fe73fcc5c38b9706fa2e0a7f9c5bf1fe630941c9837b18e138365c5864717cd32166518c8499530be437a80d89947328c31d86490c8a32a2651cca30c7e190c6524ca39946192c7065757ae66346c625864b19e55d565d6863917555d4e606863d1729504e5e78bd50fce2f620b3d41302cd2fee6048bd106fa2ea2113c22717f558d62af855d158d2fee116822097f30d0c1ef83fc970338fc75881851d3d2de61ef83628b272de42c98bf90b36300a2c9c5950b262fea5bccb7b16f216445c054a580ca5292971cba7175e15645d24ecf9d9e567a110c10125c50876110821c87b71d9c45592a52c6a0a6c1ed4905886e4b944828f92ac4f00cc2709626aea31b0c154574f8bb21b8a750c5cf0f0a3a827f2c06709463f949b7574d8dbe43a2b65c4850829548e25a805b017a021c04496e90246548a7bec1f91ef9270628f89c0ad8f) (q (ReplayFast.packedGroup 6 0x1eebae810101020eac1d680a705da11f40b5807b1f7a17f47d6407b81020ebc1d6807b05e65d7408083ab014e02e4078847d07320d0c169814f0bd6059c7e98fb51f4a13745f88c3502aa363203dd75d0202020423e807b07560eb40538fb68e9b3f4c9e48167265a11bc23a8b928e3f494c7ca45d584f22e3a295c045014d11f61a1847d02950dee1f183e106f511f629580b908fa040431482d30686020407882ed0bd6205c1cc83ad02ce3f4c2e3816b018617522f5c817080a0c7c89345d5a03240a4816901105063ab223ec52b00f60d0c2f5847d00b612a4b7489c48a5702041d683ab075e29c4267880301720e642958cf31a3a34046698d1b1a222ea43f6871b0a4a071c2ea891b12dd14ae04083ad07560ebc53884cf100602e41cc836b06860b4c2958cf1174633346768cf919ee1d9438f87ed0a421e444b6896712b222ac3a6977f06b618e46228c2119ea0f8c8d7452b81020eb41d583af14e2200c1cc8b91081e14aa5cbc1af28c114ae2678cff1a0a333c681852b0fda1c64a308959174a25b40e34b918c8a2e1e2078d0294e3200c05c8081075a0e641d78b8705e602845f2840f17de2fd45e68bf30a5630543228a712aaa51825c3c07b02d609fc8864b738eca0d6ca4a81c69367133c5d38baf17621f8c8ca48038172090e395874101020d0c16995430eb60fec0a5814f2c62090c9ce40b9868602e4aa18451029d1a1e7db85eb818e3d4a179c2f31365133e97184cf0bd63452267c55f0aba33fa213c2c1084e2dcc2ae85591719109e64b8c9f0ab62e5a05cc42700f602041d583ad07320ebc1b583430296053c2028101010601f41e483e307ca0f8405380b90d0e133a231d70d08c51a1e15b82c118ce316c60c8b8518ca317c62b8c630e3e1f843438b90899f2e1c26092e31006133a5c3cfb708fb030c811442780f605ac04083430296053c08080f1010601f440b842688c73fdc13c8fc8884f0eac1d680a705da0fec1d7842708c62e1c896847c970f11f45c38fcf171f099c7e14b8788fa09e47de4b73aeea2e3a23ed2e315a211f4401c55d0bd7156c682447d899e28cc3b64463814e3edc05384272c62443486082770186408c25b8b730bfa28da213c42708a23afa213c745084e118c1798ec70bee3a4a231c7451ca23c5c76f82772d590f1623e94fe83b311ec23a802e80f72e1c40b8343170e26d4314975d01020eb41788be905da07642a385412ed6151490b8543234201ec1d583c5075e05ac2289275080a0f84231912d056e3f442f588031776355c3f08d549007200c7ea4bbb8a4a146c6ac45eb8bd6354c6b28d5f0a1e54ca231cbbb08c62f448839533179d2f46292851b19f92f3e61687e118552eee610971f2a652df602d80c107c21db2401d5531f8e3fc22f5cc2f18791356ab98fac88d731cc12a8c6688c7340c67b840f1a35076604083af136a0eb4246858a80f70d0cbaf8b8701020eb41d7807b0bae12348d084d12d8901ee5c3834300f60c7c2ed840480f72e1c4da8081075a0ebc03d83e51006175c24693130b1501ee040834303b201ea1e2c04525350766178814a80f702041d783ad136a11ac31484632d1205ac1d5839906860b4c26a840d00f60bec080942317d225140ec83e307c20fec2f5927500fa01841e29757225a5c1c7f382b71a9d17ae206802f0bd61b3437143c5a18a2e547fe8fdb1fce0f120ecc40d05a658c402e81d9005d251610e824c88d711ac4a2407b8e021034383804923b62df403d894588f6162a26ac94509a92ee6ab08404847f08fcbb14b8781020eb41d789b50b0d2df6232846b00f7012403d938c96ef45741328b86938f271c85449b5868604140a5416b868602041d783ab136a27141f183e1075a0e64ad6816b102e04545bb8c0d0c521b4c24786dd09821aa433d96c329ee2df45ccc2ed02952e56061902696fb53641b583431b9209347479777218a42a44e38b991fb609845c349c7972a442a4dac081075a0d0c1d7839907562ddc60686292b5a2df45ba95a1136a0f8c0b589c72eba04141769749091e130cb34807d04412eae15492ee973309dc5c34b9582f63eea5c9c06516e52e460aa924296fb11ac23e86a896e70c6c1918b7296ef0d0c18d89b496eb119423b86a896e7026c3b691f696e3019405d49c7ab425dccad585c0938b205c20249b58dbe101228ac9b50aba156c6c78c391a0a358428a9764936b26d46c58cff1ab61454bb28c32936b157c7038d91187634546b58df90a225d924d9cc0917e215645fe40818686020418d83fc935b054ca28435b87aa0d6a4d0c06f029925ce2ca83dd2ac9071e1bf8b02835f257c48d85d4810306bc31b95431bfe55ec6548be72aee06bc0e386370686093490a808100f6020c0ff81f103ae10a432289c9138e00ba214c9c3002a00ba0ebc9b3136a00ba0e3c3db035e18dcabd8be72aee37fcbb883e32ede2b9cb05858703ae4de4a388be3084e071c05c842912e62e145cb8b71171a1564059902292e7191c15d8bba88532ef415d8b94884f109cba98c06884f109c5c886391725109e32086471809075eabd8be72aee0f6c573960b0b0e06bc31b8ca91bfe5dc41f1831f2ede30345fc834326ae25cc21489a103ae01f425b92ef00da109c4d68b991fe619045e98c0f06fa2eaa0ebc3430e6a0be4acf81f715ce) (ReplayFast.packedGroup 6 0x556223eceed06161bdc36c87590e123bcc7228ed50186399c7a3860b1dd611ce2fa874b15f9109e72080c31cc90fee36b86f70da608bc38481dd0c1a120c14881dd2bb20c2c18b824d07f65b4c62543fb8cea0fec3468297125e47bcada43fb86160c5c0ee824d18960aec65d422f8da608bc1e2c30b062e0c5418c9648845f059c36b86d9078a53041fd819b045d0fee38586f709da1c2430594f129820c5c185822f2d9e0ec41268cc72bb2324c1628da0845f1bdc384822e878b530438486f7034208be3058ed11d3a3aec2fa822e86b318fc57e42a38cea4cd2117c7050dee0c5418582d505a60dac3c383ff0f7236d46c2836d1b25059e36c86d70dee0c5c185875904a2059c369822f1c32030c70e8e311c4e19d4185831706321b5c18a8e2f0e121bdc30585f5007a207c21a8ca32eee1afc9b7422f86160c5c18a8319018e395472b91e31c8d059e0b3830b062e0c5418c86d32c91059e36b830b062e09440b3810104861bdc3ac831506320a8c71a8e2f1c4a17dc1178ca48547040436b82a30dae0c2c37b875906b2478c77943598bea32943a58ea88547431401a8eed090657643d74243a6320c5c18a830b063238bc11b8e24845f1d2c715416786160c5c128816703b31c2437b96df0c21059e37b87090c15040602695cc81e33994737951d1cd102062dc83f1025a1f64381850a80fb0f6408c889e80bb0174314407ba63e1d4a02ec08106862e640ec808100fa0fec0b3824300f61cd41d583ad075e0d0c16992391b923f3411782a301e2017437d8100854726dca9c8ad10bd628ac5188521147508be20681018c221b6c30940f1868601ec91c80f102021cd401785e7045e022432f8610845f114430841d981020eac1d6852a8317030c812407d868602045cc807b0e6a062c308808107320eac03d83430452062c1d692390ca603c40808dc90546059c12183af06d61bec383840d0e02178c2f3927b03b20f94117807d00b60184a5b85bf06b22e2c2c98b771ff10d662c383c50a2a17aa117c081075a0ebc0b38587048600bc4db8ad124d246844f1910883b30b4cb18805d045d062e03d82a30cba471c1a1807b247203c40808167080a0f8c9538735031616fc934948b005e0184a5b87070dba184a0c5c2d3068602041cc83ad00f648e40788101075e0eac0b382a31b921974202831f0e9a0f8c95386510b0e1cd41ac81d900c2029cb53818b099e3094884418b875a0ebc2c386dd03150f162c384cf08fa44220ecc1d9078a1dec957802f08e6026456884310bd64424b53847c86b337241ac44258ef64aba1acc587014e113c2c989b3084e17aa151c07b06860a8a0b3c07b0686205c0b382a383fe197c202831b0499059e38f8166844f114420341678686059c0a7418b88c60a8c26a8fae82cf1304bae810101020eac1d68343075e205c11480a705da03c40c58359044e0e64044805f00b630340b38fd3014210943e3882118e631c43f08fc09043055412a8c1d183e1f847ef47c798ae055460c44259f4e09847d4418b8686052c38f824301020ebc656822706d626d464a839918de0d642af842518c648cc458886b102e0d0c06d80a10316055493d8c1a8e3f0b041134653a44e101a212c343102e08a21acc817068608a41138081075a10945c2835909822ed21acc081075e0eb45df839917661d941218bbd0e2226d45db881706d60d0c5b9895512ae22ac47f840507920f941ac8bc104ce1f843c74425856e089e04083ad0756089c5c18817068608a415d8b9a84530f842024227902e0d0c113927b01020ebc1d5839919b230ac0aa8081075e0eac6158a41147e0eb41cc83430296053c25c810101e23f4c7458b7d045240440598cc0844f205c121808107560eb41cc834305a6089c51d8a3d084a34343a3942b097204040788229197e335c3a6927b18524bbcaba4425848602041d58343102e0e6466b8765254e0dac93d84f71a4a0f5c4f98c2902aa0d6c08e81b7916221bc0db4227904202041d583990e3e31041138a7119b5089e19d808107320eac5108a230e3601ec1b583430fc21d8ca27896d12b22dcc5438751199a19040a5851119aa334411384250ca51c7e410871b0abe02041d5839906d60d0c3b287c7254e314c3f0896f289e259c45592a50e3d1f1e3b282cd0e721c6c2af808107560dac19d89cb07aa0d6c45788b312b225c40e387930fc21a145b98b8f181a1f1c10a88a1023a13046774b8f80f602041d5834319f6052c176950096e70cec292864b0ea5272e40b808107560ebc1b5834314e249ec3b28bcf185a513ca4a89ca94e3205c1a183e50809272e3b2871b0fc2513c4b6896712b24a94543871f0c9613046104821902e26d4121808107560e641b58343188e340c667833b0eca208468387e114e215544e588ad12ee553c2c785dc904326d404083990756333c16682431a061ce440b836b068630343e3927b042a33f461183d506b604744104a71936a02041cc83ab199e1d941218d030e22205c1b58343038e259c45589cb86b649ec611496f98822dcc60b480382f638fa38fd4512a9e054c2c7976a848701ec4e582428bd717ac7e482611fad17ae13b826522550a8e151817b04d6427223ec58f184a0bce1f287d884530f84114876c847f216c38f8fb682d712cc5b8407b936a01ea05cc049047d))))) (q (q (q (ReplayFast.packedGroup 6 0x76408094f701e25b4431b8317062a0abc34286e302ce3a8c30e971918c2192c1628d75102635020b3c6850c6e0c5c18a82af02ce18a402295c282cf1a1431b87090dee183477182370bee317a078c427020253dc0ec807f062e0c5400a82af1cd65b4400a8e750c3a0b541698c611a7234c465e82371cca178c2f886a11ce65c5c49e8931272a1a2c245848706f203c471b4101884e076431b807f062e0c5400a82af0e0a1bdc185810102ce39cc70e86df04761f5c3ac8e772da2319c4378c6309821f9c62e4167818a040421381d90c6e01fc18a80150e0a38cc71886df0fae38d4713874d2dbe090c1fd8e2482031d3421381d90c6e0054342807f062e0c5415787090dee059c305810082cf18dc00a8593099e03140b344cf802a164c34286370dee1c243068243099e317a2c9ce752ca63872213c07f002a1bfc32886dd084e39d473985931c3a1c7c08085e68b27178c2f34427802a0c5c38486350dfe1b74328861700fe109cb6485e30b2617ae0618e568b270054314829f094219c4357893d1262030c9e58e40884f005437f86dd0ca2185c03f80c51c6638c414f84a10ce21abc061893d1c3224c408093cb1c49076618b831506160c640ec84270dc2164a213c1d9002a109c7388e1d0dba1c7c7398e75062e0c5415796d11cce17ac3e393af1cc917ae7398e770e0a1bdc18a830b07fe1ee43298e68884f00540ec84cf03b20c5c18a8015055e03147198e2d0dba38c421380c31c32389c3e393af1c49164e73880c51c5d133e14f80c51c65109e7188e350e0a1bdc18a830b1c520ffc3dc865283b3109c267859303b1179e73293af1ccd164e03f86dd0dc21c2437b861308a21bdc185875b0cd9076603f8317062a0054157870505a63c8c73890c5053e164c36f87d71e4a3bb41fd9705058a076469f81e31a51164e14f90c50e121bdc3068f210bfa317c1628d3e899f0c541858ebb0dc21012213d4f700fe005402485e32cfa1a8421395c3062a1c1437b830b0dc2196c3eb83ff0f72077418b8315055e5b4416a82d3099e164c6a38d291a66350c1bc8a9a8b270b1462a95bf18c5133e63282c51a89109e03f85e3009259f435085f1002a0a1426a8427018638ea213ce731c6e164c01e86fb103d01fe18b830b084e093412884cf00fe5c1414294f080ff133c00a85e706160c5c213825129ee09340248315055e208425e807f2a265b442f54821899e0c5c2138015062a0abcb68830b062e093400a85e70dee2084371888d12de32d46a98d5103fa24e24b7c96f136618fc65f81fd1add26ce65e81fd1ad925be31d86451ae922361b581dd05aa0b4c40988050ffa20441df81fd12de223431d8d311a8235e46bb8d6906561c84a48488d9a7e35c46b38d73111a34ba4b7cd2b1a7a355c6aa8d4d111b0cacb6a48218dbe4a8443744cf802a179c18b8427062a0abc37b84cf0dbe4a844108ebb2da221be437888d196a354c35089398c72353a446c63b0c7e32fc3508d6e90df354465e8d750d4219146b648218616133c2138015062e09342f3825129ee012403f920f062a0c5c15796d12e0a17ae2f586290c3a13522f5ca5b14ba4ae2267c0150bce0c2c18b842704a253dc1268049062a0abc38486f70e160c6416c84cf098201fc305875d260a3b24a9b81fb2da2297c52c8a5d14aa294c31c85171e21133e21380150dc60c2c18b8251049a0c541578ebb0bd607f4a7881fd002a179cb688cb5197a18fc65f8813100a133a2f5c015084e0c2c18b82510bce53dc75d8317062a0abc18583190bd63c9c78285f508725b446a745eb878a590c7514427802a179c31b865f0cce1b8436e8427049217ac71980c51ce917ae00a85e70c6e197c33386e10dba109c12485eb0e9a1f1e24895128e9b1c7c70e80c31c311c7e06380c51c6d17ae38f8317062a0abc38286f706160ffc3dc85ea8e3f38c40628e728bd717ac70e8e351c520a7c329c3f70f0e35122f5c0c51cee39a41fb87872da23512213c3170616092ca7b831704620c5415785eb084e0c5438287d709aa18a43298e730ce2573c37dc4371cd9194e14f80c31cb6395c9e585fd127235cc6b788910fd20b1a314ce59018639d22f5cecb1d220c5c18a87050fae08c415785eb2da20f1416a82d3090619c49d185fd127235cc69b8d6f1a5e224419882c706da1fa44f245eb862e0c2c12594f12982572418a87050fae0c5c15786f70f6e17ac78c8f151cde17f414f8d731ade1f846b845eb8dee036c38584f30e0a1edc18a87d7062e0abc18582d505a6101427285eb05ba5b446ae8d351ac2357c6b185fd0eca1f849e845eb9a5a0af46bf45e78cb21bfa2f1c0492b99164e33a86711de1161ea8d852ba5b60b1a23ec1dd051d11ce2ae879087f7005418b83150536546c1548c3f18ce47bc352888d18ca1f94163422f87ee3a720b3c317062a0c2c18c85f51c5d00563698ec30da608bc0b386d707f611f475d8473084e012400a44cf85aa0b4c1df949b1c92030c73440158e121bdc30584cf267617d400a45158bea10e440f44cf89aa10e426744d59c96030c73544cf8cea4b7c9ef8299007a38da239c6d702ce08bc36c83fb0da611f475d867506161bdc3ac8709062e53cc35f860b08e609347208ca32ab111ce7a394f7099e396c2398e4e899f135423984cf1e0d135677c84cf8872) (ReplayFast.packedGroup 6 0x171c26e96b482672e2c4f9909b241e42ac24186d7215a19c4347862b2142126c51f893d26fe187c14d8835111e01bc31b8e851d1228c4852849524125dec8308171214610dc9b588cf1112515c271804107ae0dcc1bc82c72cbe04dc09995ba947f2e2c4f9909b241e1b5c856829b215619c42418249009224c444193950d1e515c49085f1147d2e3e5c589f32136483c85586d7215a19c42418249009221144988883272a1a3c2f8909d0536515c4908a3f800e07441068285213e28c41bf90a52412418451f92bc971727cc84d8fa501864ecc808462b93e6426c3158b8580925c8a5bed4f9124118ae2258b7d0c5640425bec0c51e892dde30b94f69537031c7d249f393e61b748554a71ae562dda4f9c9f31e8a2a6c22290a293e72a6c5388fa52e4e27ca54dc5fd09062a6a5bbc0c5202129c65388ad1818e3d12538ca71091617f454dd1e1119e563484e4a71886a29c4856945513e529c67458e87279624cc46593ff01864044b228a5ba0c228fe27190a294771a4c0a54a318cea09c49884a2ba41e426a510c443214527ce85084372145278e24293529397536c85149b7a5f602ea4d9c03d02f614eca39496face640a249cd6ef26e915ee16583cf238620822b6c57b0ad923be19b943e82831c54288814111e21d42474c0e10a521fbc831830524c91d661a58758911b1c54262890090df0fb4adc48218e3a0e1416f47af8e52502a3c8c723248e0c02372c0730dc91d361e887eb027a1f2495288548e3f011c043470b87564b8237fc07702711bee19a889b112a20a445f91b502711ba639595448ca7058c55246298e2614c43a945eb8cd6550a2f1c7292451139e39081e3297608f21d4c3a92619135638d82e1113620ac477897109ce1ba43c844cf84c6515a235c0c51ea1109e0d094d8878b005c0b443198aee13b218bc0970cee126c47442d78ce212844744243a6b2517a0ecc2d505b21534a5f407f862e0c2c12895c2802b01fc00a824303b2098436e8eec83b3090c0ec807f0dba4312121c1d9002a0f1413c82671da907660ec86dd00fe3aea0ecc22f002a076413f85e283b308bc0ec801504be0c5c18a830b05ae0c6416984270cbe090c1084427802a097c18b831506160b5c18c82d30412090e02696d91cad076600a825f062e0c2c12881d8845f005412f80492cfa092403f801504be5b74a788e5480ff005418b831500fe08bc13286d30552090ca7980c31ccd090e00a807f04ca1352117c07f013e005413f96d680ff18dc18b831506160c6403f822f084e11ac723801504fa097c38486f7062e0c2c385849129e209440ec82431dae183405696fd034257642798e7d1dba1394649446b884e099c00a4427802a097c18b830b1dc2395c0ec94f104a108be03f822f1daa483c722422f862a0c5c31b807f0da60aa437f822f1cb2109ca7b94f31c9638dc24d861d00aa563c8d8937e884f18dc03f86d3045e396414d8e410dbe396c18586f70eb20c5438287d7002a097c18b82a905aa0b4c1288e19041608ec34f846b18c61f84632422f8c6e0c2c37b86df0eb20c54369801504be0c5c15494f104a2483c7718ee504860a6c631874b1db501fe03f8ee7002901fe31b830b045e1b7c18a87050da61f5c00a825f062e0aa437f848f03ba093416a82d3080a0efc34f807f2da246dc00980ab1c7501fe169807f03c2079462a422f802a08bc1308eee845f09e400a41d98e121bdc169860b0415059e0b281ca820310ecad940f18c7a58aa03fc30b0dee1d6462f8d3f1ade35cc6b687e90c823c9200ac015062a01fc18b81d902ce00540788f0502021b7479186df1e5a0c2c37b8759062a1c143eb86ff062e38cc128823b088208bc2608f130e96313c6578c9d0d4a1f8c96c422f990a1a84622416780fe17ac9b740f1862a005403f84a9062e059c18a801500fe0c5c0ec830b062a040436f84050dba1c1400a87d70dfe123c18b825101e2090c3298435099e02acaae82a90c521a9411784268ca7040436e830b062e09440788243062a1b7c20286f70eb2005437f82d505a6194c350869f189a313c62283bf293618fc77a46538e120c5cbbb8eba81e303c4ae646299de63c9478391d31c6917ae18b8315002a0aa22f3cc7b25b21f943f787f11c11178e0638e308b2700f4b3544d5818e389a080c01500fe040418a8317055253cc267ce3b018e38820adc5f70f5d040603f84a9013600543848705062e0c5418c849105521a0c8db92ef25f2004ca468165078a040403f84a9062a005418b82a925de46dc009948d02ca05c429b81ad27323a5c7658eaf1d463a1c243849b02b5109e16a82d318b231ac63c8c6918fe31f435683791ded0fee3f08aac83b30aa4a79416780260aa48fb41018a82072a078c6a12cf901fe03f8317062a005415786f706160c6421381d90c6e5b440b380f11e4e1b7c3ac8f2d1e2618a43a596df18c608dc77140f182ce005403f842703b20404a7b80f12da20c5c18a82af07f6135431b86f7061618746308cbd0bd61b7c35087591ada191c6ba43fb82ce005403f842703b20404b688317062a0abc18582d505a65304a7883fb0c3a318469c8d31058a35041d883ff0dbe203487483791aed0fee0b38427020253dc0ec863700fe0c5400a87051e061b7cb6f87d71e0e3ba476c8f0107f5059e00a807f084e)) (q (ReplayFast.packedGroup 6 0x1ccc39a811295a30e3c1c99029081a006c0158ad1203217f455086130e661cd45c5940720052e2e1c9902915a240642fe8aa1081a184c39a8a670e662a5c1c780e509ca26c40d0902295a32a6c1c78465005a006c205951d2a1a0a14811819b2006139454b84f30c0e58f254dc38f072640a4232840d204e17d4550921b080e2a5c54d8f8b2a3a5434811819b09ca400a54dc3932052409c204901f087200f4538c9e320351e5e0638f3287f710241fd901e871f102480f838f07f710dc810438f8726103454a83fb15421974813860b071e1cb436c817e87f70e4c81485f5204e1b5c1fd43938726289c3cb901d04c6406a3cbc393144e02e47c5801b0816398c72f87b1244e5c045ba9003204613949a48a96871f18dc204901f081a0e3c815439387261e5c1fd439394e20e4a1c7c62d071d29c623a84650816009c2368e631cbe3ca48118a3f152e296e39784ec947f1374810479784be102480f828b050e3e2c80c901b090a074c9f086cf204d1b9e3cb87a3255d0fee80d902b05560a6c525439382fe102480f840d0da21b6c815862d204e0e3e30e8aa282ff40748168a3f0f0e1e24814902308060fdc1c7817f072226c41c98289033a406416e90028727407481683f708060de453e839105b6097c3c390290812407c016801b1f1600f424280a3107e20ec44488cb0726406480d939f28ae2ab481587e10d9e2a9c81386a10872083c2d88a9487273e2c242901d07ee0de453e839113621e248118409203e006c01080c726d20b7479990272006064c8d68aad0fc24a8c553417fa05a407451f878720521e24811838f07ee100c0bf8a7d06fe26c41fd8e5f1cc6299c1c9847500560a34abc820503f2473c0b78aa1140a1ba455387ed0c8e2a7481386cf293d0fee0cb9578872711dc23a877b155a4abc3f0872b154d05fe80e902d07ee100c533838f04be28fc3c490230f0e40a423a8465081a102c1a983931f1600f424286e702e205fc2c5900309d6045491b83fa87270a24aa0939f07f50e3e80e902d07ee100c51f87892046289c05c8393071e0df47c589b114ce29f40cb94230dd246b41fdc3fb154d28fe816901d08060fdc55547b18f3e1ec49574a2b8e620be21abc26106ad2886065853b09ca4d9c46388cd237a21448f291fe93e70c6c186825093c719d413393de939716cca6446598cb24692475c21b0d5a24ea45dc0fd2a1106de1ea81b713b1229606596268f83065c2a3849527ce005c3e0948902da162c1f4974106c5223e3b2835a906b087c125468f8172097c7de861f21d209d490990c68c571cdc9a8461f81723ef412f90d904c2431c026861f26aa04ca30fc0b91f7a097c30f9029092212a48dc80ad2dfa004c0d09079017644340d6885f2a92158a30fc0c529e23d622fdc199283d02e613f80b904ca436213bc0d304ed16667318e9b1d4909de027819f05da13a408941e9894a152423f40b9817217c413282772172181486b86d321b600f424282651d3209dc85c8e970582031c0618f4b203601248938435089a575c96040b984ca09dc12f90b90da6031c0618f4b203602e40f4805b09525c2a29fc44326d507a606194f3203504ce84e813304ca099c1308fa5145642aa099c13321522884347862b03d2404429f90a1093a17ec09990a92a0a187446d89170b3114fe36981e9202203147a2844d026642a40f49011018a3d1485184a30dbe42bc3a594f50c5e07a480890ad053e17ec1558d5283d304cc8548a2103d10966b7481ca83d304cc854909d04b2483c84d8237008617e40f4887123de546c3154259a13a14fc09990a91f4a1214b70909b04b21b4c0638f4529e649d405c91c084b33e9456881332152427424296e121360a1c84f8e8b1d0e53cc93a8049224e113485090a31bee429436983ed052e121401e909d091e04cc85490ad2a4a09640e580a30bae15040b896b08a7f42744478f450c3e3e9441a920f2136010c29f84350be204cc85496791662475c85288cf2412296c20b488f8c3e3e9441a86a129e120d629f84350d1f42ac84e81332152478c96f8f45052e0a64a7990108c3f14fc21a81332152031c0618f45202253cc14b861f21564b7c84e461f8c3e18ae36990ac8c3f121401e85f10a7e10d420a80c71e8a113485088cf122e04cc854861d093616669bf909c8a7f17c409990a90a7e426c20382370b323e9424285fb0186031c92490111e8a003436994f3215a47d44f194f7214117ee0998a212151166609990a9144204cc29f84072152426c11b86a129e2093c622453f826642a429f92550b323d140638fa5241e42ac8f1909c8b3304cc8548e8b1d0e0124893901101863e9490790ab213a165e14c92de8a7f29c47a28e8b1d0e012489390110a7e030c7d2453f80925ca4a7844c78c3a0d5e14d94fa826f14e499e838b0ac104ce0998f45153618ac85081331e8a10ec01b89f321363a1474481372156484c2418285213e427404b86750dae42b424d829b0b32207c49789330be617ec8f788d311d6229446584cf28d620d41ab84c70b2e22ec4e5853e8b3357cc37090ae826f27cc51541338c5642844f9909b1716483c85586d7090642b424d8b8f29e20a1484f93b320224274049829f147e04cc49e892f126a20d445291e5090602d42cc8451298212448538171094a534426190a3214a) (q (ReplayFast.packedGroup 6 0x4e840604bb580ee2ea25d9c32f0f292ebe07280e1130d2ea639081e327811886af7862097470464a6e4b938a5e1d4a5c8c33f07560ffa115c74504560c9a5c7c095090658925c5c053026a01e25bdd66d2a352dd6a79821f2a792d8686093af221d17562ea912d1fba09847e74ad18082278a2ead12d0ba92a6e338867522ad2186065886084d70fec1354a7188de531251fc21f10dd25be21a9486924317d422195de905b0bb4b2b8ad0904b24f48e44797886e4daa36ac43709f617343e28dc48da308dc9c046338e965d1a116c633247e08b48db46918f6a1eb437146319c12382c3f78db28be70c4418681ce89b70394170441590161a7c396876b0f6e15b42f2860a87f70fec67487e119cd0fee3f487e51a4509ae6938ceb0fde34920bfc19b2a1902be0bf902909060fec13585f1015e3e2c01e80b9082a233c2e1939520561b5c5389026815f136c13585f107f605fc8148483015e0a143689018815f136c135817f2052119400d840b015e4a6c0cd90232006139480d8267269228b226dd01d02fe40a413e8173080611dc23a840d08da00ac204901b0be60ff418d83df07c60f840b784db2af240ac14d8a468be7406c13583fb02fe40a40b98409203e11dc206846d061e0c3415384db2056590c14d90270cba293a26dc6d50c622004366426b82fe40a41fd84db20324784467826b090617ca26dc3fb02fe40a40b9869109b60eac1428f8b203600f45c989e3204d1a4600d802d02e61e0434883fc8f030cfc1a3820e8d2309ac0b9847500560f7c1f18a8902de55e2135c17f205205cc23a802d003600ac2fe85f52032409c1358781041a083c1d5833f07fa0f7c1f183e102de55e480d8a4705361a423c0c17f205217d481383fb02e611d401583470f020ff41ef83e302de55e43348a7e8f0305fc81485fd203217d481384db050a2e447c544db82fe40a40b98465005a006c10883ad015e406c7c5826712dd09ae0bf90290bea409c2fe901902e609ac2018b911f160a141fa426b82e600b400d820d2c6e083a0bfc17f04d63e2c204901f081a1b743699027205618b405c861d14721a8457c417f8be21e0436f86dd16ea05fc813828709b51e060b98e631cbe1ec4373840289b717e480c426b87ea05cc1458b7a82e7406c3c081732032006c26d826904d64074aae8f8a89b71e0423a84650036009c2368e631cbe136c24284811f16408cb8086df0f3a05fa26dc78109b619dc369902a89b7136c1fd81732032010c20a88cf1112074c924838f05724d023c0c4db07f605cc80c902909061b468f088cf0b86406c33a826d0d1917ceac6901a89b705cc80c85fd0bf240a436e902685df0b147f54173871e102480f801b004205cc17781fd09b63e2c2f984350876022479945f3890a00f42f8840d0036008406384151e66233c41282c501120214228948b0d421304813921b2042326432744db84be17c4144901b205219d41fd881f04be0a1480e901b051240a41fb902d09b6398c72f86d1255e181c2f990268da3010480180072052120c2f88475081a1bc430590210da22214465841109ae1374af890228da32484348c6d52055136e24186750be211d4206840b1cc6397c3be872d2c261a443868005008224bc3b78799200646f49d6902329d604ca177c3f51f161e5c0b983f51f160fec17785f1090a00f420a88d1108200ac0ff80b91452287c051808302e2260c5b080df20050bbe1c783f51f1602e416289f882e70e3c0b98f8b09b60a2417744db871e05cc7c5902907ea0a1480e83f7205a136c15e82c513fa284415585f50daa409a26dc1731f160fd4142901d07ee40b480d8409203e136c7998249204e10e42f9c2bd25bd136e8f186e1204d0fd6232801b01550bbe00d81732b8a3e2a0b9c0b9005a006c72e8e6102e61c3c36890291536409c51f8b912006083c17787310e6e1cac80e83f707ea0b145088a17141228542f9878109b620b43a74a9b807a102454d901e8da31b4472f8e6317162e3c80e4173881a102c7318e5f0e1a05cc5c5901d0da22e3e1fb86db20591b4672f8e631716407436883f720592e2e3d8828716e91b468138409203e1034368901b205618b4155829b0c3a2972568c287197105ce01e8409203e40a40b99003147e409c54dc5f508723734b358ab5119e40ac16284c1104a1b643278ae90fe640b251fc02d00362e4410782ed203a0fdc370902c82e740a44b7809f02e60a4a4b7c02d003628dc10685f51722409a0b9d01b007a102480f81731726409c1c9c43913c505ce23b847508ca11b41db83a1077207e41af877b026605cc4d182b924c626a21c7c47708ca1034205846d1cc6397c1c9838f15362b447c58a3f20062e2c5c78b9305de1c344b78a27076e26c41af8b9b82e604ca5c7ca3f200659ec5c74b8b947e400c1c99029081a40642fe8aa10c261cccb3d8a96947f2b447c58a9b0c6e0e3c1b583932052103406d8b8b033e408c51f90190bfa0a0c5508a270c260edc1de872714ce2aac553878517330cc44f24a3f871e2e2c0cf902315a23e2c54d82ed172628fc5c74b93805a006c5c94b8b95a23e2c54d838f005a006c0158b8b05da044c26b8b8f1727083c5c8c2490f2d2e3e5688f8b007a0e4c81484830be2106446785c3203625bc8e24b8b872640a4206801b005640642fe8aa10c26) (ReplayFast.packedGroup 6 0x7e407e810716ba370c294810881ab03e40798ddd1b3a061c6ef80d51b061fbc3888beb066e06d43a78751040a2d74474851f1b86372c3448c3111de22f4455888f1b120e840e38341179d071e0e393571ba9081631b87110686071c6ea8735040a1a84153959f0c1a37244b383a10e0e370c4558d89040e2fa461841c7953e18e46468dd904462dfa0dac7ef0e222fac19b895712c223fc461943f186206d45ae8121136a370c2af944f038e1d846c483a1296106d63f7833712c2230ca1f8c3112be20a447483f91b860f2c3448d891b960e844e080db17c606d2153c20506863724acf8dc30742157c0e38d8881ab37746ce81871bbe1fbc3888beb01f20cdc06a874f13ca2584461943f18620b940dac2c5191903566ee80f917d6061c6ef80151b3a1fbc38883370c6e0a9c61882fd1baa06d406a8c8d03fa0b941b8931d16ba01bc37d4371869a585c60541b585be07740da42fd9bba36743f7871101e60cdc1628639191a37643a282fd2986255c44a82e505c10bf617e8b5d11d2147c6008dc285fb0d3451f8c0a85cb036c06f8b5d069a555a153c6371bba03e45f581871bbe36743f78711066e23bc460889705be0b840ee80df16ba06d46ea82c50c7232346ec834d2a4d06d631b86a1080d061e079880b0d4a2fc46ee8d9d01e603e40928d830e2e2fac19b84db112a255c0da83a7054e061c3a942a78d4a202c5608abf0c6e0af43718d57097212fc35f84151bb218e46ea41879b1204946c1871717d60cdc26d889b10d6039435282a71862055426e8186854f14446e58abf040e16b4b9b87030e0e134c268816d097e5b9c0e486830d764dba103c5290a222d746e585ad234106d66ee8d9d01e603e40928d830e2e0cdc26d889b10d6039435281b50aaa063404f8292824b1a944058ac1157e1cc41dc812481f303cc6ce8ddd06d603e46ef820717d60dc41c18d891b061dbc398880b24b5081e6ee8d9d01e603e46ef836b03ef15f40dac80b20fd0536353933081f30dac19b87ef07160e141b98beb1b06362407c8b5d029a32341a08be303f2041c91a8dc30de2295c6e8895f186220a40da414d86d60cdc0a68dd50e6a081417e81071b86295c4af88290572355c1038c31036b0464601414d86d62a7c4aa886d029a0c3c18682b91aae081c6189221079e04640a981b501620a9a0a6ca9f12be20a45f0836b066e081c1f38c3106c6046437881f681f30b4c5608abf068603f445d935717c6077410181f51baa32343498a9f0c8e051c4ae806f10fa519c61b8dd91aae0f9c11540f39b3a03cc6c1814d05ca33ec07c836b0aba377c1c5837317d6362407e8b0d2b961bc464682b92776355a2aed43917f22fac646837117a903e61728cfb01e6360c0a683431bba36746e787f301f250e45fc83b917d6323457393571b863754290855b0c8e2e5a07cc2e519f637740798d8301f2255c47f8d9d1b9e1fcc6ef88190e2243b41d083b71b122fac2ae8b0285cb0b0c6ce414d829a32341628d9c840f40f45f28ddf07162faa0a6cd9d01e6360c0a681f9182507de60182f8829b03cc6c183411b9e36745ae8ddd0a5e03e44b088c312be20a43f9833702120dac1728819220d04261fc91b5079a04fc6ab806f106903e66ce8dcf0fe60cdc5608abf1bae370c0a68b5d0a5e1d443aa87130c6e37540fb8c8d2a960d040ff80f9021225120fbc3370ea21c4c6ea875501ab19046ec80d517c105366ce83371b9e1fcc6eb8dc315822afc1a18dc9020a1b2c6468a9f180a375467d81f7040e1a4c0a68a9f1baa0cdc3aa86411bb2035415a8d568d97367419b87f31bae370c082954b1baa1c4c3a8851707930b546e540f39bba36746e787f3066e2f440798dd71b850b561a686ca81e737746ce8dcf181e2d743f98bd12986145c6e593e3181a1c5c19b82d5112a22fc07942d58c6e2b0416f82e103ba08dc06d8c8d069a549c4b240f39b3a30343f9833707f236741e58d8905aa0f246078b5d0fe60b14079834d19192f466ee8d9d1b9e303c5ae8c0d0fe60cdc4b088c3287e0fe461883c9079a0f2c0908d571b120b5416282c3191a33ec5e8821f069a2064769832698270b0c67d4c0f981a1c5c3f983370a5e55c44ab895f12c2225441488c305be0b84a1f83f9236a077406f8c31079604fc5f58d8900de08d45f28c8d19f6093c8d1865f1ba930361c0838506da33ec6ef8d89207a302e15e8d56981315fc8fd4c079b3a0ccc6ef882103c63754393865b0c292ffe3ef87f117fd30166eb8a9f1b8637541028dc8829b145c0a68dcb01120184aca4c0381b6041c09e85291b8530063448dca8753204451a416382c60fa41d44bffa3a2377a5e8c2bd17ce2f425fec51729852fee2778dc297f30ee47be4bf19b8615dc90194a097d30dac1db83b917d6223c6ef4be787960fe41b5836d06e6360c7be8dde97cb0e943294be383f253a25e7cc8d16ba02340388f4c824b1ee464384b90ed5040e08b8121179e227a079c33115822afca618dd70a5e145c6e18b5d1b961b2caca8747024a132c08180f3272e0c9cae984aa97c30ae46ab4bd9867e0eac1fe486f842a085c4378d5697ab0ae45e8cd89207a355a5e7c3d918612f3610c864304792f062a08588977f55ac0c3886b11612ef639f830911f214025ddd72f287906260c38b9b031106de0aa81b6976f)))) (q (q (ReplayFast.packedGroup 6 0x47bc40d8833119e0a5cb5e807908ae0374209437d8a2a0a8c1be86072246119400d802108da02ac054951321da1bfc05d8be514fa20245559309032e34248764809a1da1ef40cb8d088dff40b40628f5c8c0f11dc23a8465005a006c201950d050a0eb41ce83b52b5208441a38405063e0c541f289f30ef6181c95745f7868e2ee228ad123081243ec1518f5d087600dc4168483058a441c3cb883117150df6151837d08123dda1bed0cb2246120c2fe91e1119e563486e42a388ca006ca6094f104be0df4876955d03420a14b7e85150546101c2fb95d90dfd17de27785f715910a8e8af919d1af6466c15190988a2b14541be90ed08ca5bf4a6081a10036008422886d701122dd415584ef0bee0af4528451586fa43b43c784652dfa53040d0886e86fb53c428a82890dba5304865882d223e1a841be4515a9e2097c0108409101243ec89190dd105a19d402085152946447a437c4ef0bee2a5a404c809105920d62bc80ff09dd20b6967907c8e5757643954809a98253c4404911f2982432c16e836b003600842288087011222ec32f8a730bfa448a404c637080e432c1bec0db046e17e41be95cb14210df616e85f914e50dbe1be836f06e629021beca2706fa2aaa3fac36f06da287a3c7c465003602ac1d880a88e5735ec37fc5f922910e5639b84f084b70d540e98395058a0af40f3825b10e11bee232846d0d975ce4261465382ea194a353cac70c462b3a329c48100822882324c01b00425482311c40b081214bc28b898f296e2b0a306c72d0c1517de84784e309ba42522dbc47508ca15ee242964a8abb1b4c14944e7936229f41bf8aaa89b70c4494e44d5a79e14d2269cbdd06da0e145eb44cd833e20b2239c6f52d5110c62c181070b11105624094ce87db1204a3d929e879320243ac43b98a9653821b8cf430876421a1a7c7f524fe0c341564307aa86487c08843058d4a20143de4301893647b217ec34d147d0b963b487250fea1ee2171c591254a48bcab2830529310b56388876308e50abe1a392a683ef3a0c0fb8f9503063eda153c76f0f7d08ce1338fae840f29843f78a5e840b1fbc3f48cb083fb1fdc15641f79d063ec20e3c54d09665bca0a7c4cd09d904f6197872103c6192417184e711360c1c41486fe824b0f8c1f092ee82131c54b2c41038e221fb43a840d58e1e1cac3938d831baa0b2c06a83510212367409e8c8d065a078c09291fd0c6e19546ec873d043208a46ab814f01b6052c0a4810300de21eca33414f83c60cb416582e309ce224c0378103029d061e063818c827b28d4092c10910263672084c7271baa1cac6c187251bbe0cac084882103c6061c646410981aa04248fe813d112624940928c3101aa04248fe87251bbe1cac6c1832b0e4e375437a81e30caa376439e86230432106c2bd94b7023a372a0c3c0d50212199c8fe412581aa04248fe86370e56360c19583510e4e375437b87410242555c0a780db00de049409ec6671919049643784e6821303541a8810901b60494aab8c30824b042406d87df0e4a377c3958d83070a0cac1f980d50e52370c1e788111b9e0fe4460889711ea301c57d83c9191904263ef87251bbe1cac6c1838506561c3c1708895117e061c38787251bbe1cac6c1838506560b8441589710fbe03541a887291b861bdc37a87410242042426a92671b120fa44088dcf0a1a372c8d094b70b6e4e5c21891af04562f8464641098e52370c3928ddf0ab220446e740d58e56360c3948dc30e4a377c37a8b5d01aa1f7c09281091b39049640980d482130cbc07183852896226c44a8829117e06d4b5c91b51b9630c409e81250a46373a06acb5d01aa3674084834f191a0c443958d830e52370c3928ddf2896226c4148893124a1c9c6ea86f5036a372c982841b0c46376437982b9184e355a084c0d51b3a2d743af81c7021230c20e3c72b1b061ca46e187251bbe512c44d88290dea06d46e581251b9e148c5ff9106836b144c08d8300824b04b4b4f41098e56360c3948dc30e4a377ca25889b10520cbc07187271baa046409c8a350caa32346ec81e304661cf42bd40d58e56360c5ae832f0e52370c07187271baa1c946ef86f1240e03545d9889910fa28d432a8c8d1bb2078c038946681ab0dac1bc8b791b11029607980d5014a377c07cc3bd03ed029605281091b06035407c8ddd1b3a0cdc3f793e312c2230c0928d89074a194c0c3d43f186104963f793e312c2230c19b83cb07f102966ee81091b06035407c80f31b3a02941628d9d077a377c3f783a51b120cdc6468125112a22fc5f34125874a36241de8ddf191a04946ce8717066e0b8406d8bfb0e2e367419b82e101b632349488b5d069a367416a95571b9630c42889436824b36743f78717066e15540cf857924ce370c4b6889712b24a44a618b5d0a220f22052cddd0212360c06a80f901e636740fb8ddf0fde43b41628c8d0bb636746058d9d03ee377c3f790ed0c6e1c5c19b821f014a375431c8dd9247e1afcad18d8907961d94092956b02a60aa415583ed13e612bc96681a8824b22bc459889712e20b7c2fb878e814b087c35081fd263a0a5412680a5061a472c02d86d9055d04266ce81090c6e0af41628d57191a0d040fc9616821303541db80f901e637746ce8337024a377c38887ef0e9e257c4b0882911860b14646834117c6) (ReplayFast.packedGroup 6 0x4144cd8335177e05544f789450d121b0c56f82070236086c184882910d6061c09c43eb81b60e2c0b8801b005629dc085832b0f2a224c455888f13de0f361f88dac872b1cf403c896511d20fcc3f7840b09da480c39b94431bca29dc56f820705960cac3ca83cd0436224c44f811d13de06d61f8924c831b0fac0da858b00f21fbc277818d072a29da0c6c07912ca0fcc1c587ef081a102c20482cb06561e54449818d1176565456f84f10e7e1bc46f28207079a0ae41fa928b069a0df45d7821b113d06361c5832b0f2a226c435882900f21fbc47484ef0aaa2594205818d09e2510c56f811b018e04e22c5c17100f223a44b287ef08ea11942c58acf0abe2de47ce80c317ae40320dac3eb104206d431b811502e2301c277838b00f21954333865b0c921e143c1855f14d62b2c5048ac906561e542ef81e3121a2262324c465003602a47ce4371958e196c2078ae8836b20841f5811502e2301c27784090c9206d44b38fa129820dc24b3c439088e3e64a608f3c90430fac08a8171180e13bc204882112ce42148488439036a19263249738836b0e2c03c87f1156629a45578ac123fa0cac3ca8be11316226c55888290369259e0b884092c6a157c0bd8ad50982300c55790650872419a410c3eb02e2301c2778409104258d42af817b15aa19543328c0317c22b2c5579065083a2b0a410c171180e031c7a0801b00424a8a1f5c3eb022a01e43f783f311d20e544108acf01c222ec4b3873515fa29d62078c0492cf0d0c4b2817107e610342059237277e0bec1e181f9058a0fd2410c40b0f271cdc279439582e211d4232840b07290fae1c5817100f21fbc1f9847508ca1034205840914ea15542c58c0712ca29dc165832b0e3a037c45d959515be13c439f86f10e66379457e8207079a0ae41fa928b069a0df410d8baf113e22a44498967125620842fe85f90f2624ec3b286ab07d62a325d7c117029529d61c5817100f21fc4016801b0812303460784ef175e0d446098c0317c21304a0591fd14ea1c9c51a96810caa157c0bb8ac3159229ac5578a091596078c20e90b0982729bc0728ac694eb2ebc20484c1281647f43878727146a18dc32a8c1309c6039453a9168982710245648a6b155e2824565832b2c9a078c10c806f2781303e3f78a7701ca13bc5674baf975e29ac06f898e981b13bc5f84c0b936a2ab455587e31539301e23a84650816162c39484f0980b13041414be797ce4c52178c40d081646b41789236980711d4015816d15ce05a24b2c9650fde1fa45894395872a162a600c7430ed22ffe00a92ae97f71cbc20584ec97e32b540728a7a97d71cc43b783a30f712fa6206956c97a310345e84be797ce2bdc3f48aee97cf1fcc3f58b1097c700b400d865b0cce5792335c66b041d2f862058409106529d6205840914de29ec53a8a69083a20cc5364bdd87de1b0c97a4bd7804211b405d91f70d86527a5eac72909d92f46393865b0c1505ce0598172979f01e423a84650036102c01589cd0b161fbc4e487af022a1ca45dcc10b09e1079e016801b0e5a079a5cbc3af23d12dfe0c7819103261004aa383df1d652de6232801b01512d760548292960701e4232802d003611b451083e507fe130c32e8781051d2bee4e689c90fda26fa573c5af248122ce20684091165295e50b8abd16025a9453c4a3f94aa0acc5194a21944228fc57b87e115e528fe3f387ed162528865878b110fc62bba4f2c40d08121afc8d349c183c629120f0d6ab03be078453949b5936a2c4c3f58af2936b1fc43f28af691d323a458787f315e526ce2888ad892e328343f59447143125b619e862886331cbc18c496596221f9458742ad87e20ab24a2c07911d21fbc3f2949f162123d603c8aab154e1f843f68aad293e2a72477c6a5015523a63f787f115dd22ee4cd87ef131122ce35e862c90f70c3c9054871881a10245519287140921be206840915f24a1c50848338b56140a418c7430ed24aba416caa70c722a82410c32b1041206e580863b157916de23b846d055e0d1c11486cc86b316dc1ac8ab48b6f18ec2db48098c82190c55d46ff95762af43f08ac0840f081c52543f587ea285a303c40d005a006ca3287270c2116de31c8aba86fb0df45844515947a28e432089f887eb28143f78a1486fb2c1c3f78aa285072a5455d87ef157901e603c8fc10506031c7ae4283881243ec141910682bb0d540ae42a3868e08a2141c4370506102c20482a30bae59d428183f48547145424284370506171c88885dd09ba26cc857949306f90a0e14184370a2a119423684c308a2447c05c803d090a3b44769847508ca009c23685b70efa1e74490912285071454151847708ca00b400d840b08da444426e84c308a2447c32486a709da1cdc39787330d52084489190cb2e660a0c51b451580f23f021fac4c115610a8e03c8fc1090a0a8c00d802108da3b4c768837d23ee0a5c0638f5d224e10d4228911f07ea448c14390cb2dc243721fad2df21b90df606180ae854701e47e08015054643b412f80790036031c0618ed31eba40b4893855d086a130422891070dc637dc35285b722210a8e20490fa83cf1cc410740dd88ca006c055951f015101e61be82a3004210241fa825f05120a2c87690fb1eba20b486590dd00a600dc21d823505ba025c0e980c503ce40b443891d7236e)) (q (ReplayFast.packedGroup 6 0x181c2608a170cda2794323c2bb14c1181e2938ad3022e2c3c0408aab00f21f0c51084770036102c236802b0812194432e873316121bfc27884ed0af2042c1a4959504522b8453086cd0a36107435691708a4f045c58780790f862884206801b00421024293928b0c0e130432886ff0c5302247b84607881a10249458a1714f200b400d8b01041e103c32381e3157a195c862452780f2045c3e18a211612149c3038b01081e130455e4607822e2c3c03c87c31442006c01084090982197c37f8f710a4a18fc1b880868a4f2c2453c8079022e1f0c5108a1709821bfc03a8117161e1c5c5b98957112a257443e833101022aac5e681df1482149c31482e08a4f020455580e52a3e273208bc6072556162c08b8b010c0e0d2c55e840f2d1e2b4a08bc58b0c0e0d2c3e1807908ee11b420487e3022e2ba414e84c1022a2b2455a852723fa08a4a45865514b21b3456d8af90d5a143c20e91708a4f162c53984c1156a0a74564801b004200ac4cb81110a4e038c90386670116284403b8f3e822f181c95580790fc6181c1a581170c921a24b478ac68d13181c1a587c3005a006c204829d022a29ac34491fd045228d4a4596810caa26f45288a0915862b2c35681e3083a44ea344c29d069629ac4c7802d003600842048a352d02282404581e300ee3d82324cab3053a2aba08bc0790fc6181c1a5873b081610242078ab3240e18dc32a8667156e281c10c811514d20b2c19681e30c922ac4982948b2e6e045c4c589df0e460f748e1464983c60cb403c87e3081e2acc38c8763098a192441582df06d6582a324c5df0e7624ac37688eb05960b345278a6914fe0e64b0a462986d6100a303c7c3010201e460583cf853a2a5c2c5810589822a84078c40f1529020603c83f301021f0c3f28c0b12ca130414e858b157a2b4c2078b0081030414589807901e223a41f98b0f066e02045808c05161e01e420584090c8a103c569834512aa2584492922f079e527c4f893d71522181c4198ae08c0f1ce428d811d29ba085603c840d0812085431a837d0436107410385010b1e55a21e7c6ab0d861af4103837d043624ea1a2c6450e2610243148753133a146caca8ae08103181c03c83f301e2041458983eb06fa23a45878337068a02041fa836f05060fbc3618de50fb6527c3ba858f0b5627c45488ae1079e0b3428d841d023a2ef2303c07907e603c40828b1311d22c3c19b834501020fd415c820687d71944459436f8432085c1be89e5040d020603c840d08124a2c1be808104362f741034081961e01e4141840d08124a2c1be863f0cbe02041f58ad32b2a0dbc22ec51b15c10fae31f852506e31024a45837081032c3c03c8283081a1024945837d0c7e197c39c899d0a620dbc569810912c202041b8d13315c1020620485ab010249044f88ba315210dbe32f840d08161ccc90d92370c221a8454881dd03fe0dbc4ad8a78868b03c403c84c111d103c62c580f0853b006c205802b0f5e1ca4b4783eb068a2ee2078c10516260ccc5848b01081a102c07886670cca285c55e840f15a61ca491b829d152103c60828b1306662c244a58371157a16c453c8b01005a006c50b820f01e10dc64a58b01005a006c21a840f15a61ca4954820f14ad0cce32a88b285f31994946429d8f5e267419a8077053a045453c429d8c7a08641b68ba882731ca417c894a820b01e420684090fe2041409c829d08ba26fc4da86c91bca162c57586f10eea2ba49548a85141a181c1b98333043218f43328ab306e21ebc4ca8077175229bc17cc345020e0be45f182fa88bb0a7408281390c92162c26089e50cb62f841f786c31bca527c3ed86f10ec21dd42c7940b2552117417883cf0e362824565898f15862a04199821902361474344471b881e284457c899715b62a2419982190236144c344c41d059a2ef222eca07155e2ad44c58ab114fe2adc19982190e36046c39f84c5059a0f2c22e465b95822c142078ad48c0f196c574858b8b16181a32dc5f1141a00b400d894b1166083c53780f115d51926205872907d62f3c2764607a502196c303458b8d422f421f5c40b0af22f521caca59081e2942178c9eb081e278214ec139057a28d40e4c2c513f906e62068409156e4a2c5034139827201e43f78079039206e4010846d01760aaa0dcc9ef07e6008423681b8839327bc4b283f3004211b436181b9840e03040b9418d831a1af4361837d0436081a0c6c21500f21034204863506fa086c10c820707ea0fbc97a413980f2259447483f30fde10241f8894515ce16bc04094410d862a3456f837d1bfa081c69d82cd06e6086c09c899b066a046c45088af2ad6054c0c3cbd7039104e603c88e912ca16bc1f8812117ae073a082c0790fde0fcc00d802b02e20e2c0c680db030e23a44b28c03020a042c9c5810d05e22a341e581b913de0fc42d79441027106e62058155177e1554276410582e201e40c388e912ca300c1f980db07161fbc20483cd13de0e541e781052b2a29dc1f58adf05960cac3ca8a8d0e7e047444987752482227c4368de50b1e06e414e8206872b036c1c58171003600ac0898acf05e2157c54683cb02aa2efa0c3c171003600ac0c387af022a044a0c3c171003600acb8e413986fa0e5439e817100f223a44b28c0307e6036c1c587ef081a102c2aa84eb246e2a3416683cb07d6) (q (ReplayFast.packedGroup 6 0x2c4432d8b050dfe28640a3822914c6061c53d87370313109420241878c8a10240f18187133e565441a8ae5139e146c1c8895a830f19144b6807724c1051e5828b110c8a2864016801b06920cfc3c0899f14f625b403b96a503c62574336887d13ca30dc531408b80f604e4201836b00360084953834901161034204830f2eee00b43c0833f028e285450889ff140e26044b6807312ae3d2444a81e5176627e406f83b11345051e2018187028e29dc4c38a690a623d420c3c07100ea262a0a3c02d003600840158f4903c2078c1d88997021610a406f8f38827301ec050834b02720a742c584c1254e196a09ec1e1142227fc0f289f8827306dc03d40fd842e086452e407b81420204206840b155a03f4533807b0b160ccc1668aa1154626241978139081e18ec54b8729246e4aa453e8a0506f208645da4139810201ec09c8a9d059a03f423a8465152a0be42c1813c827301ec04083ce80f702042058409028e01ec2818a9880f701e404080a1155a03f4533871d154e0cc43f68a9d028e490453e837909820a0c3b2851b030e04e447a83cd0d861af40a9820706fa0f4c31f807b13b104e60c38081154e01e40508aad01fa299c38e83310fda2a740a3924114fa1304141851b13ba04e441a8a97081e2a841f5837d083a18fc4a788f10ea5061e03c808101422ab407e8aa70fda2a742608283030e062454b41ff836604ca0c4c08101422ab40a3924114fa01e455387ed153a17742bc8bd72e8604e20c3c989154e146c533801b0056102426b80e3081e04448418aa1083a0fac5514147810201e455387ed153a03f453383310e3a0b2c0508aad0b1e16ac2d78a9913ba061c53e8765028e26246028081154e147c1658331030e29f408e873900f2062447d88f929ba257c1b794530c6e18fc438418981022a9c28f811d0e7202845568501083a10e455194bd0d7a08520c3c11d01022a9c39c807901422ab4206840b0eea48dc9eb8de50d561af4103837d07b2086c4518309125223e4a2d943b15421ccc54b4147810202845568079154e1fb454e85ab153216bc4ee811d0b1e03f453383310e720b2c09c8835152e50ec4a988f311f618dc44694dd1166186c1be413986a602040c48aa681fb02840408aad00f210342058115154e1c443f68a9d01fa04e491b81470b5e06220a3c08101422ab408a8aa70e2201e43f68a9d01fa300c0a3818713b9051e205840d014202045568139246e0454553871100f21fb454e80fd035a062209cc081022a2a9c03c87ed153a1cdc39a8a9714ea2a8207ec079180a020409c8a97081a10d420780fd15421cd430881ff0c5104e620581070af21e4a07ec081154e01e416980a1155a1d0c206840b081e2a841f587350cbe0df4957923707ea29f419d8b7312ba21f409c898901fa2c341a183b705f6289c0ee82b3179a292c03786c32a4a051a09cc0790cbe0fd41b78081154e0cec31b873900ee52f411e89dd03ba23d4367842a81e3252c2c5866502722a840788a96859b162c55083510f5e2a5c2078a950cca1d7a09eca67003600ac4c4813d152e04442ac852301c6422209ec58b1542102c39482f909e64aa454a80db140a01dc09e41b788ca11b495584c2831b24a4a2d4189805611d40b7808113ba29f43b289b109ce0d6c0aa88af1162225c43581890aaa157c54b818d13120dc453384ef0662036c3ca418d87aa0b340508081155a01e40c68ba0823305540598f891736400208bc2bb14bd028604080790f86045c51080a10fc22a9c08c80790fc206dc1ef8a77005a006c0158403080a0e6c1ce8347069228f44e48a150412266c08581df01be41a20dbc0790fc229dc3b1873b08ea1034010846d0056102454683d7080606dc1d889c902da0dfc50a8347251616dc1148405160e297c1f186ad13de03040aa90b3053240521bfc4db06f20cb41cc8a5f042e0dfc20283e313de0554099437f85960c341a4899b01be1e54449807d06fe227a1ccc32d06f20b2c1f089e504522c1c1a482191336037c3ca88931156227c1ad837f823627bc56f83458b5a072a0dbc0790fc22a3426d8a7706f20f5c38e82cb0ec61cec2058409147a0d1452f83e113ca08a4583830f06520d1c1a481b7055228544cd88930d56086495287cd113e163c08d850b15bd0d1603c87e1147a2a34206840904aa0d1494585b7160e1ab486d4345947a0acc50a41b786520d1c16f81df1429046608b808100f202843f08aa702320eb42014119867e0d1403c87e1151a272420284db07c601744f7899b023206da1a2c33f07be0e6420041b78ec6102c204837f036e163c2cd850315bd028603c81170f86288426080a115a602045558345067e01e408b87c3002a288437f840f16021cd421289c481431f0c03c8117002a020455583450e6e109451084c10dfe0dc44ce925f139a0cfc23b847508ca006c01083ff17220e6452080ab010e1dec05080731c364aba212c47708ea0c7c1ef842486e3102c4a44345822e2c3c0408aab00f21f0c206840914f20cc42938ad30c0e0d1c9458b0906e218dc32f866916021bfc1a28955124a23ac1148a6086e301e408b87c3081a1024303928b1612149c5698b0f1442006c01084c10dfe18fc7b880872b2a11741b84607822e01e43e18a210c0e130437f86298036008420486288c0f045c03c87c31442) (ReplayFast.packedGroup 6 0x1c445438955254a0e444f684ab2a9e2a2c1cd8be516b912ae2c785910a162b72214caf30a2e19cc57044258b1e16542c889f10a162b8220ec41d058a1024370842909823dc454a441d902e10a216ac36b07620b544d543ad875628cc51e8a43153e25544ab92a511fe0e444e9842506d60eb416a89a687570eac147432d8dbe1a140508077010210ac50b83e505820aec5208a6117221a844f28a7916022c2419681e30e4218f42ef82190bfe248c415887f05be08f41b58071083a0d244ce44698c72284222ed7390812103431b86d90c5a119423684c31022202455b864b160d10a637086fa884b0f8c19f83fc883b49c421543cd807a4e121b8c7170c510d662128a16860f297c0b989ee85631034308920f0c1506e6393801b0042022404286610c2904fe010846d08b904261f0846881430ac40dc840b081213040508ae10a064c1409686731d4e27c493b8a61016602ba050c1b90562028420484c115e65ce4041899d00de10349458b09023614641838b0f067a04fc42a885710ba48bc4b0810906e20d64877437195e611d4232840b079a514c3878a7909e210c42764359881a187431c8b0124361b4c8824109961e0cf4579851902361cf423a84650b062b4c38a84c51bae50ec08484ff0fbe28842c785cb0c3202041f287d91e121d844804307ae72020c4ce801b005622742f58663060e2b4c53c8b010f22038c84542b183720284206840925162af4158835915c2147428d850f133a2c3ca958ad286b3006c205802106b10ac60dc8abd081a10249458b090142006c2058021056210745708359a91612ac043842885632af4204916d103618fc3318b0e837302842068409251608c420580770dbe1b6415884c11022205c2ed85d90a0606e41ac864906e218ec54a46498c762a8a1b8c63f22010d6631d8aa6837301dc408840d0812192432a81b9160e2aec56f850f083a2b3c90d835921e906e603b881710221f7c20686c903722a545588511155e0dc490d84ef14d20d6434446c980ee1f7c28d852515322b74561863f06e213bc536868981b60e145cc46558036008420480871ee2262a324c6491576147456f46498a3e14c4558442986220c8412842b180ee1b64232840b08da102426184290c921a243648503260a04b433987d11d4e1ff415886cf0caa25f40b989848d9f29540b989e68d9b1a9c36685290a462bba366c99507aa266a364c59b113a157e36489910abe263a364c6c90abe146456346c995b2148c561468990262004339859b8d12166c56c852f15bd1a264ca899b0a2e2642339c475081611b420485030ccf4c1409685c08cab102c204859b0a5e02bc52f8adf01664c1409689ee8c93119403b86d90dbe0284118801b0812440488290ef220658ecb21891d1f69190e0618f2e8c771024880910521de440c16196428853119423684c3014210a2314c3312966530a285c40b081204b42854623881a1c3c38887190c162bf230dc4091e3a3c7c78d96431dfd181e588859115dd16be15e8a5e8b5701bc229459b8a3e1464577455f8a2614344ca4527857a2952283c5910ab245ea280c9b723ed139e1ac886f156e191458344698f1e4b82050c469068e1b8403b80a1254e2c4a234c6e101011176b8582aa88b35c2c8fb4081810201dc555442b80ee0284589442981065ce2212c9ff070a2812200cfb70f1a3ec21ffd543041d081e0be820687eb11e495a41e1830607821f5c3ef2ea10f663ff8bd687ab148431142e38fc60b8a1e9c2632c450f3619e8b9283d3102c0f443c9890e28c21cec44123a50e261c48ad6873300f4b6543918fc625ca084c33d02110dfe1a49556823f047c654437d8e2a2dca1bcc21f2d8d0dbe24692fc86b7203cb9f43338e4a0f22197c4d113950ca61f2961a80ef1df403b43098952141a17dc1c526050b2e136934e855f120499f429d807258a2141d1bd29a909063388672842f025cb0f42158082597a103d1ef08b107b6240947283cb00e4b1c41e1890e51fa0dbc487121506d6241940c828f11a49ec4139888a564208bc4832745022e241824080fb09bc70f407b84ea07b203bc07b00f204e403b8a21254e0c3c03e82af07ca5d4404587ed022e2852045ca3f141901f603d8079027201dc51083e508ea119400d802b2a3e2e44953840315f6162406e83490736042c0b6823e80ef130409c807b014201e423a840b004211b4015840900ee0d1c157822909b6101458886ff07c60f7c4fa80c102de569c2858ae50a3654ca03bc13900f6022c0a383eb00ee28545038a130c7e1c4439c83e508164a9c26d8403030e0ca41a4833f06d627f44c089ff043614c4165875312aa255c03e889513a22ecc94885af036a036c06f8a0903961bc44d1819909e501de03b81870576293a03bc07703130d24953407787d60624583899b0c860ce403b83eb160e08649538403030e0cfc1b58a5f14ee1c7415993c1147a077435080dd0521062615d864b06761c449538403067e0dac0c38a45130a14c43a9925712ae287444a83b11766037c4d44187a54e0c3c3618bd72b0d051e045813900f6028403c8b110dfe2864388833b0c96051c53d818714c608a4201834906d6267c298875324ae255c521889507622ecc06f89ce830f028415d8a18828f005403d833f0e6a0622045c015027201ec05080790116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c3c783b30f62084437185d50cd228dc2078a28820701dc206840b020628643a187690652042450680150d7a04743868a13124a1cb4392873112aa284450a89ff0c721484a29411d8d561da43a1840d08160054a2386bd0e1a27f4509872d0e4a086c508945b1429042603b810314320f9404087df286a163c19486ab0ed21d0c206840b0ff2247c4e88a0b023a005407e94470d7a1c3450a89fd14261cb4a1d821b1422063447b410380ee02040818a0d0212006c0108409098202242764109810201dc0818a0d098218dc04087df01fa285403b840d140e103c2928a110e5a1a7c1ad86131346077408483e3172e27fcad4895b06ee0d845004109934601dc23a802b13a205a4099815508060e7c50040fd8b16130407e8a1082071f7c3f38a150b160ccc508866501fb103c50340a18bd616544e8408180ee203403c4077830e0204050801b004201dc042808900de522c081818901fa204440981b90cca550c30a870f03be04242868a0b058a2a62084ca0d15d229bc54e82190c7a078c08441df8142006c0108077010a022407e86652a5602044098a09058a2a5a084c3851bc103f60c480fd0142006c01080770112020436f80852916103456f810909821974577921b0a1a2b3a084c0fd0142006c50a802d15fa0424196820e8213028407e8a15020618f40c387190432006c010807701021b7c042806f05820aec162832d147a297c5538a770212078c6f0836b0529062604086e1020603f4050801b004201dc04480810dbe061c21a802d08121b64260818903be08f416a82410be2083c50a832d85820aec1628a3d14be2a9c1f08bd885ab01dc050802d003606e41ff424188ea11942068aef15fa486c2c182d5159d062604080a10036008403b80890db2130407e86df010a522c23a846d031246342fa8241058a143c5538adf1002181c2dd9186848301dc05082408313040c050801b004201dc04480810dbe102407e84350c3a45bc2fa8189048328540dc8a10831310248b782bb25be4552081c0fd0142006c0108077011202040818a13160e204c1628aa28207103420486570db218b207ec189030e028400d802100ee0224040808501fa1b84506948b1416145c36f840d005a006c20584090db218b45098103047a090419689492436083a196ca0d08ea1194504858305ab15648be42418812103436c862d1426283450585170e921b7c3ef847508ca11b431c83591422200490d85bb143228242c18506847b43148a0861d226d040e204840d0c5a284c21a81dd03be540423440fd858a0cec0c481870e2202043ef80a10036008403b8085011201bc08180fd0c6e195c32e8a8712ba21f416082bb047a28cc5758ae90956519c0f183e10e1629ba11ec0810fbe061c38880fd0c6e2a1c4ab88ff12ba21f4050801b004201dc044865d0cae1b6c0c4808502060cec03782bb0482086411e81dd065a042416a8291146d0b560ee808110021d240c387df03c60eb450f829305aa29ea196c1dd143a29641d589c08483061c040839114b903f60c4847508da028400d802100ee0214a458081020620042dd840d08121b7c36c862d01fa19045758b0b15ba0b042c88517230a461cb21916a81fb1024206808100ee1b6431686df02060cec0c481870e221f7c0378a8712ba21f4120823d043203f457582c10721090604080a10036008403b80890db21b7c40081890e92061c3ef8435010a077411381df04822ba416081e3075a29ba120d48b0816145c1ea8adb1292078c53641df83ba46248c5804304f2599a081c33b03121ce43a480a10036008403b80852916061c0408089086a01bc54e881915320b0415d85171496040c4f286c312ba2a8c43e82190c8208f40ee81df23161b7c02196672311077e10c948b15322a7421a847508ca102c36d865d1542078c53389490b062a5c2ac84c522fe3c2412095ce8313028400d80212a6a01da0c3c0a10036008403b80890982061c55580a1058a285a0c3caf30142285c04087df0036008403b80851002204c1a48b13161e1094214818707fa0dac0c4812100ba29e4a61895512ae4a9444a954f0b3a2a440ef839b14810626040880110262c3c2148af31626109423a846d0b8243fa0c3c0a1142e0f8432340818142006c0108077010a02040c4842a80ef028420e8077010210ac50b82bb14c2061c20e832d085601dc0508a170576298436186e30c6e02041f282c114822e4453c8de508ea11942368af30986199432e8b0f1602078c22e836b0762256c2c4920307a911765818080883b107431b845d09fd143e4098bd1154113fe20e86370142119423686cb0812103431b86d90c5a284c40884c1142a18fc5034359940a285c31b8a150c460cdc31c87511422255ca808be9112a07744ff835905bd107627f80a1083a1b64370850f1f0a3cdc14f82ab13f9143e062902689ff028420e8a1709fe171c232802108da02ec36c86e1098610d42ff850b1416444c2c8850f1432200450245ff88da008405d81bf1eae0cb405084650036031c88d8133223a3eec33880a90156573c5f290c51402544c54745eb8b1e16442858a0a8a1f163c2858a0b0b2228643fe9365142a280428b83cb06e6418a27fca0d08121b8426084ed9ee2281a255ca55102e292a1c8c7df08ca006c4f28aa3147220044098b0b160e) (ReplayFast.packedGroup 6 0x1dc911805d005a006c01080f114ce0b345028aa1041e2624042807103c63d22081c0e100f2040c03b80150235040e03c810300ee005440282d524ba28f20aac50b15bd040e05780e100ee039403c801502360b54081925d1465046e0b8877d081a102c3d5879b1c7e3b1c74c80b9007a54b2081c0e1015e039403c801500ee20c408182d50662046c51186df054d046e52183d10356036c0d48153066e01dc23a83530ece3acc0aa88ad28a21fd4a1c8107130628b49328dd70236255451792a50a16163c3e44331a4ba01da0aac33712ee255c6eb815515260f443e4858f0b220cb62858a8282ab22fc4bb807707960fe41b68673065a553c2c8815514d90cb653d810715a9040e03b807900ba040c16a925d144d0c662c7850b030d0b5605c8e3f1f621b9c14ac27d0d1d040e02e8077081a102c1de879b144e02e471f40e58e920b52057c0770e4a1cbc0728103015e095636681df8d4e522c0ef40af80ee1c94072810300ba01e45f3831900f201dc398872d00ba008423687f31542299ca2391f7149602bc05989dd055a1aac35e8aa30c72086ca2995ef28b5040e02e807917ce01dc1998aa681cb01dc39887250e5e038400d802b0f4e06ac088810301ca1a9ca4581df047b2bbc2868ade83bf14844d9410380ee1cc402e8a6702060b0c50f40e580ee1e9c0d5872500ba03945538103058628f2081c7a70f460a4a072c0db00ee1e8c3d387df0e5a1c3c02e94c30c520cc44ab81dd112a0a5417080e5146e0e0455040e58bfa440a070c077003600ac07280e10fbe040c387872f0f4e1cb4392873127161e8c36681f712f626e44e189c91356038c83c85fd0c51040e0ef805d01ca005403b883101c21f7c23a840d081600ac08189b112f6273c10c879b0dce1c34153876102da04cc3398335139e11d423685bb1376146408d85910e9a439437286532211086623a846d0e8e4b1475b85911375040e0ef80e1002a01dc20681030e8e1d1418983230e822e0475888030f561b84099860b0479040e206840b0f36040a0efc0e1002a01dc206840b137e09545c0810383be1c32070c05d00ee01e40708a9d02060b549118189858a2832081c0770e4a0cb2070c07900ba039403b801b005603840c4810d02061c941ac8be682071fac02e8241002a01dc16a88310432273c56a8bf10205086623b8465081a102c23682d30dd220c4386835f047e273a070c05d01ca01dc5fd89891362006c015810d152e156c07090728207156c83940e580ba01dc00d802b0206086439787a70e4a1cc403c8be702260cb41ac89b1152e2a9c533855b0a4203921acc7f30667511c2d7432d80ba2f9c03b8319953a511c2934219820601dc10c831904ab017454e836b00ee103420587df0f5600543cd88310e8e1d143a08af715b22bac57783d1066e0fe4460895904aa2ba430586370cba1d5428d8ab284ab1c4c31c874e8433040c02e807708ea1034205846d0812086412a80150f3620c43a38745258a061c55186e10db23bfc78d861d1e3d095602e807700f209549568076843301dc10c831980f24ab416ac05d00ee09566008be684831d043a18be68433040c03b847508ca1034205846d0f5600543cd883106464b1426186e10db208640419214847b0dac23a802d003600ac0b683a3074e08442ea824d143e28f45178515027a5afa10cc2c50586028430d4103820600ac03b8475291103960729088820701dc232846d0206130cb9c82098dc21b743de4187953216445564155858a0b0c0508bf9145e164452140a181422862081c1550106017457f89b1058a268a02ec23d030e0f8c1ef802108da5ba418a831f08ca006c08180a900ba01dc206840b075e0ecc3d08240830f119400d8103015201dc23a840d081600ac11e839f076605b40c3840506260c2c10c82090f4208fc4d3424194b600ac23a816d003626e44f08113150228b408c8a5124f20b04504423d87b601da114c3230551086600d802b265d08261d983af06260d1c3d895a90ba9077e23a802b0ede1e640b68afe837301dc0c6c40b063106265fd8076830f203403b410981fe1cbc040c40b0afe13ca02ec05d00ee0ebc1ed405d80ba020426b807708ea119400d802b020602a4bb081130312042411f969d03ed042640684e5046200b400d89ab01c625ec1a4822913520424118802d00360e7c1d989af0412061c4d382552255062603b880d0036135c015810302260174bb08465015202040dc8189076606320dcc1b903ed06260c48076837308c423a802d003600ac1cf83b302da08240c38f96831341fc0c44109a0fe08240c389a71f9244c4137912a820701dc406807701bb0ed4201405d89ae01dc23a801b0056203c02e83b50afa042406e81a926522dfa02ec4d700ee006c01581b924d6040c086831d00b906e603b835d0036135c015811308ca02a403b8081046211d4206802d08160e7c1d9816d0412061c0c6823f03722e6c00a8e430f4106e6206840b1cfa39fc3d0418d8102062616089a6830f08c4016801b0412103409e872d023b1a7c309410980ee203c1da857d01ba06aa081c80f172d0206081840d08124a2c04087df0b6e01dc0408103068e1f7c08e8109063e101208ec65f0d3e1b8a084c08102061f7c03b811d075e04220aac46508da130a08ec7df0805042600a8077005a)) (q (ReplayFast.packedGroup 6 0x2a8c0408027079e2a9c03b8231067601d4336811d03ba2f3443f896106fa039209dc05d004e01dc32880f181e22a82083c10702371304013410780ba02bc550802700ee2a54078c40f01cb063454b40af80ee10348cf40a18372009a040c0771016009e02e80770142009c03c8805154e0174050802700f201dc04087990f4a2a7423a840d081611b400a87f70e1a1d1c9628a99030e041a013c02700ba02840408077081a102c3ef8241002a1e840578be7154e1da4418944724b21cbc3988a4b15422a5c12a8a67081e2a545508aa7081a102415d8a05251619a455186e3105a177c10d86ab0c42514a057c0770e4a02bc02e80a101ca2a9c12087df004e020403b840d005a006c20580150f4204549118bd114ce083c5028aa103c642ea057c05d0142039455387df004e020403b846500360084015836b0f721dbc91182cd140a02144c48071015e02a44d8941f1e5e038e0bc8132815f0174050807724462814166898900e2006c0108085004e2f445508081005a00ac2bf80f1152e299c10781111e75009e040805d00ee11dc232840d004e11b43d480790482005498d40a18142017403b82a7057a488c5f3944714aa1fcc52f40a1810201dc206840b00f21eb43d2879901420054418870d015e15fc07141078a2e3c3a071c47508da4b143a38eb71d3e038c08383830432273a083ca7b0b2229b2071ca6f070626fa057c0812ec201e405780a100ee11d42368747064a0c7c3a08743258a038c0838a6f158e2bdc56c8aef0656530c0a0895513ce22ac0b18a8503960db44d6410780f21d0405780a10102155403b8107066e06bc198410788ea11b496287430e821d1c5888adf0b223ada071c7410e8e077c11e86a6815f02bc07187470e82250c75540e380ee02043cc87a517fd02be050808100ee1e9400d840b005615fc5dc40a180ee02043cc87a50f5a103420582d30e1a0c4c51580a10e821d1c2cd8eaa814311d4232943924dd020603b8465003602bc055808105a61cc45fc88310142038c081c2c51431038e050808100ee006c23280af01562fe40c480770036119405780ab0152020439880a128722fe4083810301c604261628a0882070b144c040e380ee006c23280af015602a41de80810e62040c05081c90f7e1d84169883117f20cd408d8dd7058a01dc0408465003602bc05480ab17f20ef41828a148143040c03b808105a61cc44188465003602bc0549439027e01740558bf9020e0ef454e80a113122a5c5028aad14fa0ce4071897912b221646eb813b154e036c374408180ba020400d8465015e02ac03b80a9077a042455681c90fee1ef2084c01b08ca02bc05580770d4a1f0c02e8081014229f45338a9d00ee006c23280af015602a41de87bd0fbe038c4bc89590ce62a640a68bfd154d038e3b383d70f8627a43e4831913b9028602e80770036119405780ab015200842368163207a02ec4ee8a4b01660e3a040c0770036119405780ab01520ef40508a6f0656040c0e4830515de1c5c0408c0904aa1d444ab889501c62a1481e852681c70cac1b6847d05bd0206050810300f201dc53787f715ee0f4400d8465015e02ac05483bd060a2bbc38b832b0de21d843b78a8506da020412a80e312aa255c455889513b20b840a980db034d020603b808101b62b8a081c0770036119405780ab020602a2050c0770036119405780ab01520284081c7df01c1028603b80790fee02bc03b810301421bc43b0876f05aa04fc0a68b410212038c4aa8961254a230c1fc815506da29ec3e489e90b1e16444eb850b14d9055654987c90b1e16542c8832d13b5053603b801b08ca02bc05580a9077a0c1209fc67317f6157a071c75129861d543898637056229ca050c10300f2072403b801b08ca02bc05580a9077a10340158409181205343df81110e4a1b3415e86e10db218b40508a5f148a2964528898514ba038c31c83710bfa425a050c079039201dc00d8465015e02ac05483bd020630243df870f0e4a1b641628b410d9a40f4084875112be246c2e980a1043e04fa084ca7702122a32081c1c902aa040a0e4c0770036119447780ae82ab01dc00d8465015e02ac05483bd060a05540e4810914ed07263b782d50e0a1be419b833112aa258495288c3057a0fe4162835882ab01dc00d8465015e02ac05483bd060a1dbc16a876108162a3453283331526530c4aa92a50f92163c2c891a11505040e03b801b08ca02bc05580a9077a0174010846d0f7e1c940818a7702122a340b1903d01760c1a084c32b16220db4a2288bd254a553c4f4858f0c0e05544f7410380ee1c943878465003602bc0548109066e09543a8895512c24a9446182bd02060b541fc82c503921bdc377835986da27fc53d8a4513d20bf44eb41c988ca11b45238a0106f2130a081c07708ca006c05780a902120af4055840d0812058c81e810325160722199c67317f62a0c2868a80866304240ef94c30ea21c5453542d587a20f2c549411d881a0472083c1070101046e1e88955254a1f2416280a0820711b420584750b82468419b81df0ea22554952811b02060af45314103866e0f442c881030f962b2c3568a5082370af452941038b2205043e589ed0d5a2752070c3bd20fd02be07080af020601dc3ef805d002a20c45f39223023601dc153c2bd058a25c44fe411b8b16) (q (ReplayFast.packedGroup 6 0x13660c087852592079441e845f2cb5134e21c8ad0872f17d41cb44c78082110c9ef44c5887a5c6225ac443095717d41c0400f8cee0a6c007932682071204081447f8002241220ac4dd08290cee221833a839f073c968447da03a12549f29393026605c445341cf8a8e027402781931792073a23bc5fd2bda4ffa010c671004111d624c93fb2c1d090e121879688db120426e945f086e4d6a0f0c1e1120e4d9a234c4372e75119609a907888bb019c25793992c5a58640354431a78a5d12212d2b1084a044a1bdc37b25c110ae3628432885350c49c34425a44a042a20ed3bd0ad10576137815c881b5d2c3ea8773027d0ffe14d83fe8813025c24f867705361022205c67705364dec4124409ac3a47221ffc6772a3653e435843f9876a488404e813e825711bc095433b890e0cea1f6c4872b610f8e13084c6855f0254157420ba3e6082a1e7c485079d0b8625982e087b710fc1ed413b813212440a986d9096a1b0c09d92ee84b7098c12d42fb802a1e72012c0252cd1075e0eb82fa87bf120c49043db80662e2a16bc09305ad070604e81c0857f0ce407a86e88573345c67187e51a290ad62c184312a990ace15982b913ee0ad44fd42b9857e0ae450d42b3944a280c1598a488417252c902820a877315241dc43d997622eb43f38ba686e7134c5e18bc706e62f121ebcac515da14a44c943d5a5b25d6464e43d187e201da1e7c03d1cf10f36bb397792ed230421c4c6311b62381c3f28dae86eb0f34a4d83891b020dd46c343cd87e635f4a4d42eb81a2013c175811280f717e403d43cb888e2cc21dac77906c50eae1d58c76875f012c0c78ffe875b0fc4a1a43ab993e1f94650425984b202ea1d1cb311f5d01ee03d929e873f011c1b8439b861e0ff21cbc4e507d90e56197843287230a641c2c35507090e3e2e5853909ca01040f6438584c605f41cb964111690e0e29d81ec870312141e641f383e609321bec2872b4905ee244853b02f6374a182c09706090c66249854703c50c1601f81d306aa09a418280cb06310de6a6d93592c1d01ee8ec807a86ef126427d85c90b4104de2e4813686e30274068802e86db13740f64367ae123fb42728f9a86c31f3c2ec85c086bf05ec099435da70604fa1adc4932b090d6627593b6867713742fa84108673005ca5642f78cfa0bda19bc67729c90cd626f84d912010cce268850281d7032c0ba80ea8663151409f41cf8436073a196c1970a8e125421185890d3a4adca44432b8c3a047218cc82308be53b2183c045092e55749f6430582ea032c04a81d306aa207443191f885ef152c09f42f18f1a43b2081c17d02050b86a7393a70a9a06fcb2342df808a02649f984b32412016c97882a925ea0c3c11281fb01090b5696692f127ea54940e542d3892a0264166c541096604fa15dc37b26450ac624a87b503422f02153c05b0a01095606882419792058a11ec29b27e108c60229522823b015408e422182ea04ca00dc01b1775087600d856c8437006c9a5421980365a420fdc01b1475070600d81c083e7006c10e41eb80361a4a0f3c01b0441078e00d91dc825f006c09741df803647520eec01b2db5075e00d8f468393006c45c41b980361b1a0d7c01b1739063600d92b88313006c3b54187803650ca0b9c01b0ed9058e00d93aa82ab006ca04415380364aca0a6c01b09e9050600d81f2827f006c23f40fb803603ea09ec01b03f500be00d802e82770fc4095c5b500ed047615086770601046e134932a801f14ec007933282330d54065948282131de41b3410780861b42082c1bf05fe12cc5b896f8820719dc29d835511160c5a07ec26903d503c61f287fb286903b69da8bb681d3099cb0140e584ce1a3a059c1ad037e4d3409940afa7f204ca050c01b01a2012c9d681691792073c2f9812102564e2c17b810a800b03b400280e88103124ca1487b529a501e600d83ef2d2101de00d93132e5e1f6202ec0391736028a016c09b055500aeb4a96972119009e82b80c31ff100869ff920d022d006e03b80270102039400d9223020a0b1407e401b814203940408079023602bc00d865b0fd2040c567401b8142046c0408465003601dc01380b30afa02a400a840d005a102c010802b0e861fe4a2383d91062300c3d08731235a044c02e89df149e075c08c8a7e80bb009c1ec8077288e1fe4050805d015f039400a808100f201dc39680af0cbe20c41628a150fd22862059c0a102360394040807701662b3c0819251058a2852059c0a10236039404080790fd202cc078865a8167039419b80a102360054040802700ee1da43fc944707b220c4a21927d016618dc083858f023a028402ec05d05e205cc0508394820f1b5c93640b3820e08c4084811b010201dc3b4927d002a20c4013944307b2511c3fc84e70bba028407283370b1e02cc08ecaaf1562525c4ef40b38142017417880b302e62942059c409081e1494b8980b314b1041e084808100ee1da493e80151062046c0f3866d190a041c862410980ee103420486bd22e607f2083c08100ee1da493e80151062079c00d8731004e119409e80f90d4a02a414841058142042407241039576103c57e40f180ee1cb4057865f002a20c408180e5804e017403b80e50e5e2a5c396810481cb009c260810700ba009c03b8a9501ca281432f80f081cb01740838a950276) (ReplayFast.packedGroup 6 0x1b8436e8252878b43bc838886121fd094e1e2843721ee43cc12990fa878b0f1412491bf2b06471c09881fb06864e6c2f8841720f241d483e82538906094a20bc04109c6032c9158416878b0f14837907920ea11a483443c58942024c02080cb078a140429e90f7036a42f21e2d1152ba2430a075c0c52412110490784271e9e3ce47aa8f4d1e9201042718421053e0b7446a88dd109a211c07580b5026606b41e24441818a3d3c79c8f5508823d62224c451086a1b8436e846b241211240628f388893010427186072a3a03147ac8f5d1e9a3d2c3c384488c0f138c06285bd9e9200847ac430583fe3d4421d90ee83ff10dc2228f4e822f0154065850121ca0c1486a405f8b1a017c7c581ff0ce20a7c25094f70c2e1abc49e8931022e16f202fc05f1f6a10dc7d9405f8b1a3e2c02f81ff0ce2573c2decb851f59017e2db86712b9e3eb41248f8b053e3ecc2de8fb50d5653448df95831f72017cb5384fb1a96320cac382c51b2d16f622885b78b6e3cba2c6c6dd1f79145624194688893120cafe93dc86af0d5c2de444189065a1a150c08729fa03ea111c44708863d42097c441087a3d4208ecf4f089243ba013c6ab004e047409790231f6e02640258491015203147a9806129ee113430780fb0e3d04be013811d0d5648247c58fbb1f6a110c111804f0542031479794f7089a4dc430794d1025e0aac5264223a4120314797804700c253dc22682232a0d094e25085cd0a290476013811d04a624dc2c680c5209e41140a88037088e181c9079213298e4142303d04f205e008422b90510e961b7c82a458d9e823dfc7bc804109c6110c2c6920f2426531c7c0458d9efe110c7b2802108ae3e043a586df1f05094e0138fb7023b094c49b811d018a409c8109003089200dc271858d2052483c80c84570dbe1d2c816458dacd6008412f92132031047679c8f571ea2010427184430b1a3d64907842702391636b35802104be484c7a44253891a128c3558f951f163eec7da8041018a138c2218f2f29ee11349b886170c1e534426185ff1f72176c7d68fc104a601243e28abf025d13b644483d288af08dc2fc864f257e105a0ffc0c51e5d04767998f391e9a3d2407e8f4a804f009c0ff9023221643c487e861d087a047486941ffa4123e2c7d98fbb1f6a128414f80550c3a10f48f888db11ba245c42386b3016a1f0c0d692d12a2a07fc7dc4357855a16ea15bc4a50b75096e3039643056e5c5a013c02704b6115c878920f0936442c860861d06ad115e013825b1f1a3fd47ce8fed1fd2015414f861d087a163418088d508ae23243cb425b89da109c907860b203e41bc85e90df018a00fc16e8f4f29824f940b8813304b6433a305d20f0c16409c81090032032187421c804109c617fa305d20f084e031419c90c520ee3d5c873804305ba53049f281710266096c86b4339a41e187421c811d067242e2276c4ed1f6517fe2fc8237125a105a276cf8b1f760a7c02a8fe70c3a563c08e830111aa115c4648f951fce4dac7ea4027804e13b47ba85ff22ea41048bb9085018a19c4020860b1ee517fe30985ff2215184e8069051209e010494245ff853e1874b8c85fe89db3e347fa8ff71fda13b47f44027804e184c87a861321de407c87b906f0886031433880411e9e182e30593de8c27184c88d9077204e44043388483018a0a7c21b95cf26d63d5c86288c729824f94a78951d02e204cc12f90d72c82439a309c61d0872184c80186152051184e21c861d09360a7ca82971911b6237448b88470d6602d43e181ad078a5454b9840279f663f9c3098ffd1f1e3e847f78483053e4dac46788c7122e210c46990b7016a10843e181ad2a2a009a309c61d0c263e1c7c886158082590c24185f52bb5184e30e8055053e5414180971911aa115c7d191471fe1182e12f94f08c0f17d4241966e8bff04748ad45f388a653422f5d20f2031175674d8e4c8b3753f41cf42a185423eba1abc35721a503f62fc80fc8a2b14f42cd447daa3a11f2140c28109ca060c28a45d38a9a0baa111c2232399170627096b68a6b137429a42eb83220baa08dc05b280212cc0e291f725ea5abc15440fd82364b9c07e406badca01aa2dbc0c51f1516769f3859c8b5f153409f400f84c6003a2d0d52504b1102629c8408878b065c2a383c527cd167680e813307a6406a2cdc0930ce24ddca4245958a8e064c12a458b892e026425982f7037e5bfc17f93bb25dd15fe0258099031e4fe40538467014108562718135042915b60e9887680f31d0c03c420b841609aa2afc72f2451135609a960f09f613522adc3212b8115260df82ff2dfe4bbc1f383f88a4f001ca97452582fa04ca28cc1811e710dee3bb837a88cb119488143f986c61ddc1fc42418a9a0902178c78505e10dee3bc813e85d70bb417542bb80b60aec1bd80848a2b1e3424085fd27fe1454467845f28dd1456240947b27fd143e21b92e88a1712cc02d809b092e4f4c9f992f127260c1c15492f5261e089407d45078196140621093cd129913fe3c6883f107a170c8f296cd2b1113d6265858286730a7c08380550c3a115c180411f823e0ce213dc53b1f55053e4b1827b2d7504369c5814f02190ffe3e283fe82b708dc0ad44f38b8e0e0a083c439020d13b614f84c489d747f408a920523e652aa273c6ef0f6d137e24194cb253d)))) (q (q (ReplayFast.packedGroup 6 0x169c35b96e680bf129c02f84c283671b5c2f941b18886165a0b4c1530b750436246836f0abe108207ec5d70a824bcca8a40eb84ee1e82066c78d0f0a188205ac4b1048102860c386b729ed017e36c85dc801f12342ca400781621864003800f00be028402289372aba483c05a80cd01d60ce486290d70086546c440850e81d7433c86f90bd01fa43d2066d06f20ee159483440b58dba017a050c00f00be483c00380c51e72138402f86dd1e923d5c11184570e961b7c7ae405f801e001c2aa86ab01620aac02f8937053e13bc05090d920f243dc01584810f2e10dc4678d49122e11442ff911a8143001c2aa80b10d56003c02f80b509de0a7c2489513126e0aac05084c501d6033421a8451036e439a066c4e1019903ae2aa84ef20ee114426e80cd886e3522050c55520de433cb9090df0082028205ac05f001e53c4a608007126e12841478195026602d486c907921ee19dc21b82ae816b001c02f800f126e5304a78828f032a04cc14f853b04be05c42aa84a1012619c424380eb2c1a500c16b942d11c25044422893d0bbe21a43bf87850f161cf405a90b726be06cc0d8956512ee0cd448080cd09f21322075c3c5217902862c685c10a5a06da02fc6ab01620aac00780070aaa03147ac8f4b1e72017c14f867104ce13842778cb7098e0a147ab8f4d04121e346b0405f800e03aa007c0070aaa1aac05882ab001e017c14f80c31f2a3ebc2779709090202847d98797086e233c6a4891708a217fc7dd40a1889a352422186dd1f75017e0628642801f1aac05882ab00be001c2aa80c50c86012414f80c31f2a3ef47d784e10ce2099c27784c71f7609242288d49086e541c7d940078942001c0869227014253040c7920f026614ec2408169001e085c85d4169800e043405086ab00c2433c19c86dd21ad0286003810d244e031425080b11e963d340508481001e04ca086c007053e1284355810d298253c40308171031e066c12f81330a76120426e816921d2433486f867127fa4ccc21b95e682d314ec00783b121b104360038491018a3d647a580af09420fb4b7e8f4c80c3530402580992e4e128c22680610541001e14f80c50942024c058805f000e030c7978faf0cee120408681330a76003c7d882ed26423eec195941116ee3eca086c0c51e5e1aac36e8fbb011e0cac7d9408f89461134030859a800f1aac05882ab00be013c14f8555018a12840618fbd1e5e3ebc1198671090e137408682ed000e04cc29d9405266617c42fa81d127d63eea003c555053e1aac05882ab018a030c7de848709ba043433882331f5e3cbc02f84a105d614dc2a693331f72023c003846d1f6504367de82330526100465b920323f63302050c3af031e48249138497298202842528628814303440c7804b01420434a5a958b02d118a69138241831e034412045af833a53021dac4a50b5d05a60c780d102d20ed48f34577894a15da036c09d00da0dc2311c4c117bd1886b9290ec8b83170495d83c88c37536c16888c6811f01245c2808e8c33030c013461588a2560a047c44d00c24dc4a7b9507011e021a1d8c4872dee1e34b9a42bb87620aea22bc04308ad13fe24384fe885310f421440a1831e0282309c0432ba1183e21c92848b83121c2e04215888a0852305c4651eb113ae02484ea8c0f1264b28415d82f20572184c48d06110f868fe83e08a1f1204287412b88f604aa2ffc49b2b8d17ae2a7948e83c7123c0f141df891e077a2dbc4872c11028604e80a081db12cc07642fb8d460bea0f5c1890f6d01b60f5806c8b3b173c1c4432b887a0caa16bc48705ad16361e4818304e224bc49991ef109e4fba02fc0c31f5a009c26e805f0042163202fc0c300bd15deba784c280bf009c7d68fbb0902137422180430826231c469805f1f6616dc7dd804329ee185c2ff456b9102536a2b2c0550a2b12049a9450189f62364476950288fb15ac22a856487c3252c946810e87370f841cd427d8ce209f496143e389360f8a0e7c09d0a8e073cac091ce88d30dd487644498bb65462220c4372bc510862eb8bc0882f011c9b894f700c21134a83871f29a2023e8c091a480bf10f4a824027804e017c047902321fa105c811829f09221aac9079513221a0aac21080c51ea51086871972708a243c421b86e104124c246aa4417a1fa43040628f532e4e43c421b95e307b71b7488643c5ae420082047cfb700bf009c02f808f24121b84b9383db20423ccc816900309c61b7481485150906008446790190b8654741e2901c87b7112c25186e12e4e125404c86ab29a210341ed951d0dba100c0628f511eba3ce47ac8f551e9a138c3e285cd07ee1e1c6d48db30aee36ea1edc6dd01d50f1614a95f281d703147a88f3909c616f2047c05f01d6407c810808f24125344801902509f60f147998149087e04d45aa920102710f1680f9021086e4824801901f2042023ca68902527ca04cca6081a1203a0f6c814849b07890f6e907901929de406a1e2c6712b9e120c23e9018811f1144799920920060f14812960f11aa2374464808f0a2a0f6c81482350bd50f16904900308a23ccc21a849501321504252813f0dba19bc81495cf0a2a4064467804d2a3a22242ce425386de2f04397922906ad03ae22494d104a611ac0ff80ea84a71124a6892090132530402294f127ca05c412f8133078a) (ReplayFast.packedGroup 6 0x53cc3558229002a096c3558b7504b61aac06283db054e442c16a805b010a012488490c107c617e411b842922b10b5602d84a92dd253cc93a812305fa072c16a969305510b5602d84a92dd253cc1cf8225278d02c6247805b09525ba4a79804516ea0aa416a80b101090a9e06283db22163ac475790fd04b612a41f6848f01360bdc355850b29e603141ed841b2c66016cb74861d1f6e02e424281072182012415386df098244443eb84eb0e9638447008d210fc61a9470743ed818a443212dc005204506d61328b7d0bfd031600280c5204611449d98eaf1d624304b2296050041031635580c529e211e412f910b2c8643c2062c005018a3e34827827f208a04c62218592818b031488590f10872096a06bc27f0b25031624186852a2e113436080310092118c33895d90d1a24cc4659605083102c69fc969280c3018409f4005885e02c400286188187114426140af92821692049c1eb03125a62030c3f5000e16ea02ac7030a96001c33385ba800f152c3b8813e800b001c02a910108ea001c21784a100aa44040618061217e11ac026848709221554a60845104921854a898171238e04c486890e12c020fb4afd813312664fe442788cb000a41c2030c42f0942030c2488555012606d4010853b015e581202ac093018a018424e8055085e01b621c80d72b1d0186061800721de018449b846a80c301b4061800700c211aa062c42f000e031488180550186001c28a920f217d031635580c3000e03148778f5108f3018449b435d8f8a314a061c00701863ed216cc6712391035e2ab88d4814f177487e9107014e43fa011c2d90046035c9b9835c885f001c036910484ab11c423c8254800b139494f93f7000910b6216842e88eb1b748814039807206049b643c589ca4a7c483847c874b12342c143a190f653321c8c53d08e90a6609a843f0a02583a0edc3a505fe06920e8c56b2a3507060c2843c82db025429d85b6814f172c1c4406d818601b405340b5a6323dec11b8f62814f001c235406d80da001c7da83c503a101b606184b1000e01b4053849124125bf436c90fd02664384883839121a1029e053800709c101b605382990962001c05881df00da3fc2053c2990962001c05884c50922482403696fd21de43f409990e1093a0fb4868406d8922012c04c84a7031e03442a681c1076a02d4a6080a702da19fc1d0810b2d82076c0364299800e0a6436991028533131427c849d0962482400380b10afe54cc241800721fe43f48688539053113e600390ee89c31b4c7f844d989225bf214cc67504ce0a6499b9333108a2aa2258c6d3018a12c2264c6d71ee112c6258800720e2001c02086d72202440c877839321a1028624680a0898b001c7da44b1818612c40038f508963001c49b8fb480bb122c02e44958e0611b6383868303d10f5e3fb85ba86730f5c19c8acd0a5e263219cc3390a42266221ec4dd079d10762fc823719250ebe08a866a8213581c084813e8563138420e88a4836314ec0be9420830f12340c341178f0a4bb2070c27f09b1001e0708117000e0ac488780c31f7e436c90790c9281e1b7488e40e1800e0ac423680070562030c7df8491036244748908117221e5304a7884512e4e05c412f90f900aa10dc4829117094a1b8426191252a3e03842e387851b364b5416290c90492322a0d8c0070562448400382b10362436a195c5cf03d90ac619582b1075e031422b43af822e1b5ca6081d12216435c0b890f500aa241488986d9223e0ebcb7881df21ce0e4409943af8dae442c88f85cf09ba53c412f94c102e2446ca24867508fa24242e1933885631b4c15883af036203147ac43af818a3d2a196cf5d026a41f2158c6d3065653c412f82b1065a436419d85f5119e170c36c934721b90cb608b94c129e2110c31b8491166206c4863951321d21b6489184eb0f7a547c3a583f70f1236da0e8c49103a2113402f42b1822e434c0d8910c84871b5c7dd4117875e48241d784950132001c21e8117094a150409f85d70162090c890832d0562436c1559607026643ac14c835504c61a646594243887a001c83d8041022e0ebc2368495013212942a0813f0cde53c4a68825f086a11449ef911c822f0ebc904843d000e11b4003843d222e41ec1219121075e4f9402294c1126e04ccb808171241e43e48648437022d090e003843d075e120c12190f9078a11b60628f5a887b0ebc90480c5075e10f436b8099092a061c33781dd08da3d647a58f391eae0394263446d8bae02640ee854109621254a6089370342112636c815301fa16ec23984cb275110f606283af241210f41d78449086e115c36b893721e911261d792090892115e36b8f5688930ebc9f286d7298224dc099911320ee05c428390f4887b03141d7843d088611247aa8f4f0db2517c7ae88d90e9623b4ba384e32bed11261d794c1033a05c49f281330da610f4224907521aa2b4488a4449889243dc28390788893120c2cb906b0486433a21ec3c504461b4c1e28f590b2e3d2a1e2d4c1033a24da1d7c0070656030c7df4357887a18ca19cc13109ae148c1eb4335813a151c09f432b8da61b5c0618fbd1f76110c2cb8fae85af123cb764253894a123c2a086df0bae094a157c5410bae12941ab80fd26fa4a62150c48d08910a7e26e84768483120c23b41d189220264a3c94f726e2)) (q (ReplayFast.packedGroup 6 0x122c33885950172079479c839525964e9ca73817106a64b747a64395817219c499c893523ca04cc7508f5085a74ddc2cf42bd818e18ca11cc3550791057e59f82bd1695039e065804101ce212c42891bd119a057c22a8412840b01bc0a441dd861e11620b0d525016e096422c8161044a00ba03bc3ef00ed07260a884970d0a02640ee86f10e0219f40e481e905a64394254920f031204fc3b982392e9a1b4c36e90ed076a093c7af8411072a0f543e28ca7040a0e8443d875926de18d4657863919550f561ea9164840b31fc1028757195d0e567b58f6f00b23d9a11cc23903b90b4e33e849705161e7c3548239a41e1b74ac941e989660bda0e4c1dd0e021bc438287030df2054404c84a903910306ab1836907d203020eec15103d2109c949920903ba011402d86d3023609520eec6dd0da6054490781e9084e0774949825500ce08e212ac4a90b4246da11cc39521bd07760a884272412483c25484970132077416985d70a82534436f86dd0d2e52a42c1806121da100c7af85e312d216e42f341e983d208e436e83e3241e09521f1c69929e10f568a98447166244d212acf4d21ce111c12a4395a1d642ec87383e321990d0ea1787dd05130fbc977423982a207a433c847129b255740ca8013236e16840f4847102a2557400980bb236e5ba4b78920f0cf619e424b82390dba5bbca2e8435086616b42dc939925ea1b7c34b830f24f602d63af80b50bce432c88f91111662437205ac0b51eda4c642ce8f5c847307a40a8955d002619e423880bb29b20654b7892270dba3dc414441e982a2125c04c84a9027e08e40f4854f072a0f541a142ab80ce0aaa1ead0e509a21c1c37a8151241e12a436f86d30dba1eec87683b50faa093c7af86110b9610441ea84c1085a08b43ab8c8487ab0f543ac83aa882343148a783ed22cd0f2e22c806303962eaa1cac151095255740098259064212a436984588687125c04c823903d2483c8729131229a1b7c36990ed07da459211cc49701320544254813f0da608e41a190e284731b7424b809902a212a409f86d3076a08e40a8920f06860ed425483cb00ce25d4b16839487973da489791610796452a1dac15109524b34a60805b25e2142c0b285a08473125c04c8151095204fc3698343241e43ac85d8f4d0472439a1a1c1510952125cb7894d92aba06540098553017616a42d994870dba0b742294289835a483c09982891ea64304885910f047243c216ec15109520aaeb1684328513483c240885f20ee41a4b70906a84ab42ec86690e31662439a0a8c1510da6157a0bfc44506d90546144817f093a095414486ab05560544a788523046a098461f86dd049d0a260a8921284d331fc3f18c7c84ab0544a78859482a30544355847905121274291851507c6081e36e84a082a30a2424e828b0a4e054411b82350dba13120a8c15102ff0a6c29141518b2a124401a85232a36221443a826905ba17cc90493f904b604cc1c286df0b19009e1a181510be6081c0c78027090e124404c817f0a4e148c12a96f7012e0ed449791510a4105460a88595040e009c2488411093a5bac29381b7088a15fa208c02709ca00821d8d1e30a45081e1038343893a4ebc29142078f8e149c01381512dee24bc49988cb0686081c2dd94db0c610d0e28094db09f1009e04f8026850b145429185ff094105b609980950b6d0546a78825f0d5611e40378671083e03140b68343050a4cd424385a70bbe15ac21b878d02a258442084285a9e2097c3558479050a0ec42d3856b0882165a1d8c67126690d0e1a1816d80de107c06294c102e21aac23c819b031e05b426e8527026614ec1d8416d8b3614a4318849b02d90d0e2f88045013217d42fe849d0686128220fc09f0aaa009a1a1c451049218548df91c703f60d0c9cd4409833653021eece070982376a19ec72f03d50166240840880af140c28486f506221d72005d28d2ade4ea2004c4fb093210dc26e85c90a72120446388cd11a6239c47691e51f26107c303859f0a6614d42b080090016015c02c83dd0ec61c4419e927311c622a42f086ec83db14e423f81ec84d309a4a9f463f83aa116231ec3232d450e6e1cd94cc859b026c1664599886a0f3a1e4c675079214ec43c4005800a166212ec00504b918ee00294de82a300140a84633800a3e2a318c005202518b600290168c5300148144619800a403a2f9c0052005177e00290068b83001481d45bb800a3cc22d3c0052011166e002903e8b2f001480240c9800a03222cac0051e651636002902c8aff0014810456b800a402a2b2c00520bd157e002902a8aaf0014825452f800a414a294c0052071149e002901c8a47001480d4521800a409228ac005203d144e00290428a0f001481b4501800a3cd227cc005206513ae002904689c3001482d44c5800a3cda258c00520b912860029026893b001480c447d800a40c223ac005209111ae002903488c7001482c442f800a4132214c0051cc110660028e5c87ff00f424280b901450fb624f83fe87cf0f9c59c8d0d0a5233f21f3c3e7166e147c68143e78a26144459d43db8ef2558a076c32506420c74188952501d90a7e243829e873f0f9c97742d5803a004c08542a790ce2194444883d0a4e51b2062cf53018a096c35590f1089a58ba058c50b016108a62608dca818b096c02d84a92dd2) (q (ReplayFast.packedGroup 6 0x2c410ec0c7007502c68778555011e02c4a4984431f660d7c26e80b9079d023e2bf81510c6600f40ff84890c6e1374221841311a2210405c83ff00761454661835f011e17ca0ffc1510579079626e832a8367099423540398a5a213c01c419d8a760ac20abc48d094a15040ab806083331234252854100c2112c0abc05508da055c0cc9304828f150425292c506de132c0a34199863a1f5a0abc4a529a21b8c22580fc82a711cc27a414d806e10ec9ae412b8ab2164417189190ba103c607884c1164d03c60788157165d03c6078812b165a199459587f3163e1b5c194412b8fda199459540f18fbe03c459687ed0fe22cac9038b1e81e31f7c4bf956f03322cac25387f3097a511c369814d163e054c58d8b2501e20f942a6812b0a82145c5078b1725de4bac58e9765163106661a7832916561fcc58f41578fc61f9c3f58b2d1656055c58f416d80de0cb488340818b920db203ec04d01361172006c485007a144c21784b102da0e64493936926d617c426b847d0c32133428390ed04de0204316817900fa028c00695b7106d05b628984b1119e245c2ff850682d709a43f887eb19610576033897529725ba4096834482b312a404d82fb074904be04d81870d764dbc0d940d784fe20e4498952f198a05c4a0e40af8642018c22c40a985fe4f5c0e3403b815e02a47aa803b1eb61b7c36e8f5d1eae1f147a885cd01ad038e0cc83f881af3d4406b80af091e00ec7ad80a91eaa127c2ca84a9013618dc0718f4f00ce4dbc4ba8297035a056448a8917025e185c219832f08b619bc35841598b46169429b84f70856116a097c59526de0a5c01d8f5b01523d5424f86b50cee3d2a071c49f09f618749c388db11b2245c489859f0b4a117c0d694190d69035e057848f01523d5401d8f5b0b2a12a404d80d71e9e038c7ae840d0f8a1b747ab822d0c3a04bc6ec40e38dbe02ba06bc595007658ba057c03b1eb602a47aa849f0b2a3d647a880d701c64dbc4ba94b92dc60a5c0d684f7025a1414383945d0dc23d743e285cd015e0b62071c1590dc2038a0accf4f1ea210dc0548f5509f600ec7ad8595095210c406b8f5d0f8a17346e2972d1b95038e7a880a91eaa3d3c27d803b1eb61654254843101ae3d5c1168dc681af3d440548f551eb2038c79780d71e9e13ec01d8f5b0b2a12a421881e51ea6123404d84530dc23d7420684c11bf5035e21a803b1eb6112c06b8f5681c710d47ac859501c64dbc22582971eae4b7c7a540e3886a3d3c7ac84831ea202a47aa84fb00763d6c24f816d1e72138c020879726ba233c7a5800d111208f2054c03b1eb602a479783531ea6534421a8595091a0b3433785d70a823d2c0718171007a05647ac82732caa15ea0acc03b1eb602a479783531ea6534421a85d70a82165424682cd0d2e02e42bd40e380763d6c0548f2f06a63d4ca6884350b2a1234166836f0842135c3be86971eb248c4aad8932815300ec7ad85950952124401f813301c602b490880a92ef6097c79c80131e9202ec8fb81ad052e3d2c472888710ca4d347a982cd06de1a6426b85bc81c705c42ca803f026600ec7ad8f4b01c606b40ae8f4d06aa05ac0ce8f39019605644338889099d05ae0998f4d06aa05c401d8f5b1ea64b4c276886682bb124401d8f5b0b2a0dac3e396fd034207247a48f391ea63d64136934d0a76121c433886911120c5c1da88e481c73d2c2ca803f0266124401d8f5b09524bbc05d897502d6004c0288f4f2372126c12f82a907de54547a980e30f8e0a2cb7e8f491eb2209c79c40e380763d6c0818f4c807f12442548548807700fc01d859509224fe479c86d31eb23d2c36b8f5701c63f942698f4e81c71b5c7ab803f007612449fc8f390da63d647a582670cea10d4afa405d895215340df8360807f3cbc22b86d31eb23d2c1338675007a088c9ef403b8da63d6401f8f2f09163d2c02e8f490076056c22b403f80ba3d2409986d31eb23d2c2ca84a928ee3ce4065803f090617f404593b1059501760998f4b00ba3d341aa86d31eb219d424180e31e5e1244bbd817125ba1b647ae40e38da63d6424181331e960d5413885950952038c01e9475054e028c14b883f111203aea85815c80bb1b4c7ac8f4b0b2a1f1c797848b04e601747a99289007a028c41d88cb1ea20e8426e8f5701d64f7202ec7c71e5e00f402e845681d710d425681fe80bb12340758f4b0da63d643e38f2f04e601742108171044612aa02ec133043a3d2c3698f590f8e3cbc139848b0cea3d541818f4f00ba20fc2e191ea80bb16540338f4b0da63d643e38f2f04e612a4a98805d02e23ce44ba825905da0b2210ecf4b0da63d643e38f2f04e619d449791ea81d716543e38f2f072a0f243d9848d0efa3d2c3698f5904e619d4254809b1c4638841ea8f3904ee03ac3408625027e08747ab8a710bea10d4b0943d59e961b4c7ac82730cea2e6c8dd43c98f8e00f479743959ea61df40999289007a3d2c3698f5904e614ec24380a3107a4794afc856886030024abe41b5836a00341804353817216541a983951eae0e867a8822308790e5636e81e59eb20e547ae81e507410a263eb81c505110ed69c78f4e82db3d5424f849124220674b7e818f1ea63d3470b816c87433d5405c8539093e122c048878528590e5605c8f5102621b847ab435382e20d7c965851883cb) (ReplayFast.packedGroup 6 0x1a421b8ab90e961282010c0270dbe1b4c00a80690836123c010808f094a0b5c2a0800b08064b14a688435001a00b427482af06b2073409f402d804e1b7c369808f29a212942a092c500420b5c201800b013a4ea435282fb0afe0ce4041802c811f027404880f3004e1b7c24780210186130c07082f9011d03ce034841b004e123c01085090666480415a94e281c3009c24780c30122008407080f30b1203fc2c140f380d2106c01386df0da615fc21b800d0abe123c23d840d2d161482070c069004e1b4c2bf843702a218cc4a184d7124e231c46984a10abe4e1c0c540c38122027401386df00d2106c247802108de12dc2c485832a5203fc9008b570afd024601386df00d2106cab780c30e8e0cccb53920101c212dc04840e1804e15fc19c82fa8187009c36f86d324da01a420d81510c66024421a800d0afe157cb45818a8123009c36f87b5080655bc369926d00d2106c0a88633172a157c21c800d01e61f140c5408f8b62550c8fe93e880d301a4103802680d3009c36980690122009c061808f0a5d030e36980268123024412d86ab011e009a04ec1ff004d024635580698c6e009c0a886330042087420b8514804f15fc0708027012201a436b8b948123030c04e80e10122009a0b4c0fb035e1612048c06901221b845ca40918042011c371809129ee189c32c844e8123121404881690b8e12e424680210abe18a42c685150a42126c22086710f8a13ec24e82d3039e14f409941698dc611442af858d0a2a1b5429040c3813a009c24684a50bae030c0b4402d805a0aca0b4c0e1004e2e54034409d813a009e013825a81c3009c12d809d0c52110c0708633007a0c82070c5af00410276010803b018e0b2204cc44d0075009e0b48027013a00ea013c62901c218cca78825f013205a42bf802703221e3417886d90b8106462fa82290d1505a631480e10c66128401386d70abd038631480e10afe127414f852281c318a413f85550afe1374070825d0a4e13fc1ff40e18afe031c01d80d726e21554070835f096a2e1425040e180420bb4027819105d6153421240d78afe1374063803b0aaa008428a8329086e37dc1e785270ba60d7a04cc409004101a6164802180d2008412d406981320b64369803b00d2128404ec3b10c510266034809902a21b4c31985f30942157c04780b908364b2441f8917050902662f9809901ae1b6403480e108ea155c013809d0c65038606b86d900d2038423184e1004e2e5431940e18902026429f88d1108218a42af83ff004e18ca06bc0d70c5201a42f980e1013216342e783c50bea128206bc5f300d2035c23a8785085d038631487850b19035e04c84a10c520e5c2fa845f09bd01a603486dd0c5101a62f980d70c661394034834481af054436b82ca813305c40c094c10c6501a624480e10be500860348169013206cc31482dd0be6157c01084a1026215fa010c4850a42157c338829d026608742af8521090a035c2ed857f0b1a138c010849d066e24f44648797170a145206bc55f0a42151c01e848d01ae24f419b83458dc2163219bc49f0f8a0cdc29142dd80d206cc31486d7007a12842bf8443064106ce03486330c5201a40b485f30afe009c2af85230cea131c1a7416982d218cc314829504f2149ca8e849c82d309fc0d9406983fe1b742f981510c66026424684a1017205a428a84a3089a4dc42bf84e308863a041e7852702e22e6c3da80690a8e5b120b4c4a10be6026429081510c6612142bf84e30a7e233447686df06ae163204ec55708ea13ac13f928e813317cc04c863305ba027436b86dd0abe0d14314409d813218cc2f980b90afe138c2eb8541094a123425084430af60f3c0b8863b17360434348809d02d10d16338857f0172131c19684a085bb0b7404cc541094a123404c8151027e18a433780270abe148c072834500764b0c1a7c6d709410d1604c89372982068419dc5d70a8212942468448865b1144a68432b8b9a1352194c4190852145429083010afd041e250849d020e157a190c9e30a450c7627d8b5e86071c943ae42ff8e0e1bcc27842e3818a14ba02bc00b240e4a3402b91fd2ade518c902862f05fe36ac17187f10fd6384a17fc4c1011a0872171cdab1c061f94702400d82a218cc006856483ff07fc01d42d985b20b7610e863285b30544165c55f004e18a208ec48702390b269048632857b5ba40b991b68453483419d40818a720202036c2292d15000e37896988003126c3078001000601b215cc44b2c5d0ac62eb86e102ad0a9e004833a84ef344cab782b884e70dec1b442718cfa08f20dac677053618740da4269865e0aaa132c18923bd08f604d84a9027d077e0ef96fa84470fe40de839e81d700f424280a328ea20fc41b8297111246f407541e586aa4b72035d39900d60aaa08ec4e508ed02c604780b12bd202d6247811d044602d208ec44d2ddd02d62aa80b50076026c24781e909664dbc4ba811d0b5a0aaa08ec037026614ec31b85550dbe379411d811d02e20d7c11f83e11f6a3f042e7874b082a32743be82a3071104760638fb51f8200dc29d81e4816b019c04d848f0c6e142c90781c905ba088cb17936f12ea093c1b593990b5a16cc2dc839b061e116c36f8697016902c6247808f0c6e43bc058803b023a08f47d981c90b16114c2928133290e00dc26e84f2847b))))) (q (q (q (ReplayFast.packedGroup 6 0x1244008806f24ea53cc18394c129e2011415d81a7077a13bca6b811b0f8e114411396052cca37bc6d080c910924a94ab38df10b6a06e2008c00d00ba03ac01d80fd12ea12cc97782970176004c8dc948d034e04143e3828b02e201440998095006a00cc0658107221a431c86c88a503a60042083c107218242e485e853b114a121c429819d062e1e1486486d92195041e0198107219e434c21f88a5046a4bda083c0cb006602540e993912b6900d6837906b20f241a421f8235006a20bcada4105826a041c83940fd801a00ec075849100ba03f409a8105290e13bcb02811906d61f1c0e4906929521194a8085fd00e2324a08cd60509de41cc01d81a720da5dec29294a900e22e32083c1350f8e0a2c834906b053e1192082c03b01fa04d4839805d01d6003401d85d902da171c0998135096613040ae906f087e14ec01d803706da10540be87850392182a07ec00d038a052401d80eb092212cc083948d09de004c8fb80fd0b5208f426086bb25ea5814591807516a503f600680eb0966041c248977b015a521c082811908a603f434c86d304d208f208cc6dd051d041e0a484ef020e16b4b02803b16be046426083a916a6146c5b14119964601d42608b52820f01740d38105801a03ac248948709de0dac0e487c702923a9c082894301fa112c36b80a32609041600680eb0922521c1b581c90f8e199407e40ff84e60efa07ed501029200eca54931901e7599459440eb80725c2400680f31d4e01740d2823f007213bc075814b23520d34b8740f3801a03cc02e81a5047e00e4074803b24ea16b4277970917da147431140f3801a3a9c02e81a5047e00e407e80f301d200ec93a81ad09de5c245f7852d02663e5442f8fb681fb052c8d4834d09de5c24b8740f380ba069411f803901d503b611d8fba81d713bcb848b1481d304d47ca40b3807e003201cc00d018e00eca49885b24ea00f4b02813301d200e405c83cf02f6110c2e790770dc241f201cc00d035a02cc2b1885f019600e443140e98b1e0314013910e80bb0174048c10500190176048800d29260c1402e40e19d4e4c1202ec05d001a524c10e405d801a008407480e1292600ec2a681bf09660174a0b85c505c206e40a484ef092212ec7da81391f29017600680e1292600ec02e854d037e13dc09495bd01d646ac0ca8f951f823edc7da84810b9e23f2075c00d01d206fc2a6816f054a12cc1fc939f097e071a074d6710019038e30f80b904650386010800d0a9a07640df84b3091a175ca8a8187282e25440dc867f0402038c0a340d78dd60032048d5e9001900b6013802d0122436c7d790d921a202e409890d7065a0872061c0b91f69028600685d7091a12cc2a081a3084204341eb409d801a008475394d10bae1234259854108961b84030815326090246006802105be00ec904848d059a436c00180a321b2024413e84f106d6435c9d49389013500b6013802d001a008424682cd0bae12cc04880a10186067c04e8420818700348758fb121d243849d7827f0262031c85d90e7276600ea050c00d091a028c166800309e24ea41b780a10345028e010849481430034010848d059a175c259809d83121eb434181570bd25b8c0cc86e28123003401085d7091a12cc2a0920901220684210810d0f5a0182048c00d05be00ec904848d059a19bc874809b01d20ae404e402d8042003424682cd0cde04cc259802706d60d540848295012200b406d8221013625d49b781ad052e046204dc021001a123416685d7096601540ab868308da0bfc07e93a90fa207f2048c00d007653cc5ba839b05be0a4c62082c5199500b600682950bae12344b78021001a0d541b5848d059a000c33784b301361df40c487b9005a05e4370809081370034010848d059a19bc2eb85410af6024415c82b08123026c9048fbf1f7a09f47dd402d80420034037848d059a19bc25985410bae4b14016809b24120a4c5cf8cd903121a0c38485e50bda03b46699665009e0554108820d00ca27cc57a402d8042175ca6886e10331009e01380910059027687492c321cd026e83b92c320f10246006812f001a008405083088107440488191e321a101a6034946920f255fc8344069a20655fc85f402da1aa00340418eb71d6a00f43699115012201a45cd90c320ea013c01684351fca548c264402d81061b4c88a803d13c600b2048c03d090a02e4051883f0b864f0c016408f801a09bc07540838da63ee486a86d922324824246911520ea120c33a804100d2430c3e3977b21ca05c492792dc80d3120c0ad802d8dae444a013d10921fa04cc0138fb70db2434c888802d0076111402b86d32219015e33a84830922573c86087c72ef6438c0b881e4805b00348698eaf1d6253cc36982310dae0a5c886843525be442a013c00d013e1b4c8868027007602f413f90d30cea00b4839885b034a581427784c7174a442c9d98290805b0034a79829724ea3abc758964503ae10d4a0a90c0804f027c03786868043026c006c0270dba027401386d3001a01bc171802d00d2106c0a880210c6500b601386d300d205443198485020d008605c80d6801b01a420d802702a218cc36986df0afe10dc006802100ae157c30e84a08043009c369802109721b7c2eb848f098215fc034841b086e0034016840d02a218cc5ca855f0e9637743e28520805b) (ReplayFast.packedGroup 6 0x884127c08905fa00ea0bbc09902ed01be0378250849701bc125408780de093a01dc08700750226044803a810b021401d408d811a00ea0a1c143007505160a2803a848b091401d4249849200ea13bc45100750116022803a808f011c01d4049809200ea02dc05b0075081e90c8276829316040a441998bae06620abc5d702ad07b636982cc82eb10dc0f6406b840e01aa073c17501cd024e238809283b7076c0d542b38cc20eba144c26116f508be24195ea822f121c08b40cf81a2033a111c2890565038e071814e8317195c0c54061891a01820aec20702b904261118108825714340954055841a015203fc22f00fd0ae634d82d6845b08b415c408780b6021a044c05b0111021602d8084800f0834003426d841a4b12021c26d008619d4aea4305837e04ca17dc067040e10ca17cc25b1df50bde1a3840485db000ca0d84f085570804155429980ce080414c429f82321aec14f42eb80de01d40398b3d16322cec2fb87e916690b8e62487eb18a50a7e08c812900ce080435f8299853210cc25e832f053d0afe22384452201033e00e80cf04b10a26003828882f3550c94691fd16d228d415f8110811f05e404742e1a93a55a410842df8876138c19542dd8d760cd20cfc48d033e1eb4210422d889608b2169c20103c60b2211cc3c307820bb414841df841a077a0e9c13304720b4a07ac201015e083c164828525ea0c8c18781d301ea086211cd11b221608e486b427384e616fa0b5c16b07550b6687d911f2246437401b839285af179430642d3806e439c875974d0c1e437a0aacb5b191502960528d9902a90b2e10082cb0ee2154411e41698a820cca010c02102d10b36010833a801b0f2c006415d82ba00320b0c00d0042058212ac25500190b2e1a1800c85570aac006422384460032054c0a900190a26144800c85730ae400642c988b20032035c02100d600320ccc021033108f611e800c816b02d400640c18182003215ec2cd00190996010826480fb01f400641e9804207a4006415982b200320abc02102ad0ac601082b083bf077c006405580420152003c021000d024e0108092857710c400641eb804207aa0edc1db001904260108108830f00840c342b58baa00320f9c02103e50ace010840c855f58b4006413b8276003212cc25900190ab618c800c80f3008403c401b8042006a092c1250019086e010821a8433008410c41fb804207ea0f3c02103cd078e0f1800c854b008417d429f80425b9a14ed4a50019048e091800c85335b8c0064285add20032141cea7001909f6a73800c84e74ed40064271a9720032137d3b9001909a677e800c84bb58bc006425b9d360032119cf0b001908c6a43800c845b12b40064229850600320d7c021035d0636010818c831300840c44227a84e00320b9c02102e502f605e800c817f02fc0064221a3ee00320dec1bd00190506010814080cb0194006413f804204fa07dc02101f50876152800c816f02dc006413d804204f202dc05b001900be010802e84234bbc00640bb81760032107d1b7001906fe0df800c837706ec00641c383860032106c4b30019081e257800c840312a4006406780ce00320ffcb1f00ea2d2a070c00d01c210c207ec48b01f900fe01f81ff16de1fc45a841ff8fc61fac5a741fd80420cf2085c00d05aa042caff80ba81d7031c07541dd845a00320e7c1cf0019076683690e10532438a07fc0212b3603fa0ebc00d004212a415e41d3801a083c9cd863e839f5d8c980845881ef003425480f72dd218ac9cd40af815e003207bc00d00420c9c03294a5245a03dc0b941cda1d6443c86d82392241071e87b90f121be08e486741c5801a019410f91b683733edc2e48fb483670c3c18d840480ef008400683d100ee4bba074c0e9007106967da9071030243f2074c0c701d1067609a9076832303a47da418b801a48fc8db417d871205f43f687e70fe636ea0bec17d0fd61fc470a417d9b6e1f8c6dc417b9a4a349c3f68d1682ef24e40064061801a008425485d70a8201820adc3791f6d05561ee87e91b35054e04a839082a33f5ca0a8fc88293008400684a9031215d43dc80030479051e18893a4825f00843ee8771066104a64ba800c823719340064119a6de0032083c4810ad9041683d87c520e903f6244910c81d73edc7dc8fb305323e5206acb5516b214445a940cb8f121e14874406d8f8a10fc27d806c8193377406a875680c7003403181bb0175030e006848f0aa209c2028d5d9232e450a01fcb6d16d61f945a64035806a00fc00890fd2c0a014201fc00d019600fc3e381a680a3003483888c5026605dca8880c900a200347da94d701861662064d5110092014601c803a806b00d400680510196162c0e4836b034d014600684b300a2049436f8011019200e4202803b061e53cc36994cc81935364201405180420034247801109660144064858b03920dac08481a7291a004c07583730da6077417a40eb844241c2064c0c9019701740d240c980420034028848f09660bdc36f8011118a08fc27786d3051258145fb8bf517b61f94883405180a20034247858b03920dac0d386a50159014600680110dbe00e401d927529261b4c36e82ad047e0694ab784ef2c0a441c5fb8bdb0fd22fca01cc0c71f6900d60088033a0e243f488190bf023a4342008c00d0042163c01c805d01d6)) (q (ReplayFast.packedGroup 6 0x1b8407891228057041c26c87c70922135c01581a1015a523400b80130242064436b8407040a1194079419186de0952090d55f074e17ea083c4d90f8e071404381070056080409041078f8e071404384d90402041c09084ee820f1f1c0e2824b069a021c11684d90402041c090c1a1291a004c36b82c8820f08048bf8035212645dc8c982bb026a0c72082c7c701c6041c1168104820f13642aa8035220644541bc90f6820b431c083911a81c7038c12f921301cb1a3c13c82672171037e02d814503ad033624682bd0bae01540ab86830f5a067c17f93a8813b0254241862109ba033429d8461048e4372048c311024e048410d808503de07ca036c23d05a61aec3714069898231ea01cc7df058a0b0c26086e302fa1a94171403384021f7c063809105c200cc1f983f7058600e40348faf1f7e3ee47d88fbb07da01648f18fad1f6e3ef414387b5041501a63ef81c90dc500e6048803307ee1f7c10082e1015e08b4284803901be01b488b90d500d24392036c06d013a41ea06fd0df219e01a487c409d81be01b603690e100d2434201cc0c71f2a00e47dc4091818e08043ef80350332123411180910342100c04e800b8a82175c13682010fbe002c37182a502f902462aa80910b1e080401686dd040a064411980ed01e207141644033818e080405787df05c200cc0cb8f951f5e3ee414d86772392016449f89471f6e235c448848d020a3ec401c80ed1f760b1c16780e51f66019c155825926c20d6a01cc0c7045a3ecc16f8038820b0a6c33b91c9127a220c3e280af0fbe0dac13183d3080633ac09981050d320cd20cbc0330fbe080417080af034a0a6c33b80690806065c0f183ed2392041485d89470dba098c4489319058d078e87290c304c6078a0cbc491032e5dea0f1c29b046a161a034c43506d61f1c0e480e500d2445430990c280d319dc14d83ed2392431c49e848310e6232403441a5886a1f7c86a81a508060dac3e381c92172578c86c41a58f8a13046d985cd21a1065e248817100661f7c10082e1086a544c9078403032e433483590d521b21f141c787871b76052486941978fbe1244a898403241e00cc10082e1015e10d414d8677020a439488a907502e2120c0db92dd2212065c92741058fbe1f146a386e3061219a44d081a48067031c10080af086a3efc88b907b006605c41c7910f032e096403390f901bf0b7c8824033818e3efc10087df2a2252348648013046a083c164821f03662e2418495251342031c3ef81b3043e0a5c0b881992ad200cc0d2810503c63efc86d95110922432405682351fd62c7c89080df05160bd463441e38f8a3ee486a9511218608d4a8d82610a5500ce3ef8171018e06641fb80331f2a41d4836906b20f61f1c1f6906880670b1418495251342087c0b880f1026a0b143ef81b3043e0194a928201033255a412c84bd098200cc19a816b284a1a5c176403385860b141fb80c70fbe13040b580330dc607243528fbf06ba3ee2019c6dd041200e43e38032833300d412981990dc5069663f807116a103ae03180bd064d03a61fe836306e9002601a81a5001225ac13b844b01d50026b0281a5006a10d411f81f709de0c3c1008637046602ec07482d3065e153c0f180091f6e0e8c7d64009806a10d449380c704ae02640f6818120ea39ec004906e83db430488490f1046e13ec64740e98c6e07b410280c701da03a459141ed8c6e08cc1008099057607b404280492cca101c6f1841d218613ec85e41ed86a20d242608c9b058a3694320818b1b45078e1858313018653841be41bf8402016c05d81bf050a1b74183848f0a8e0ab436f82d325ea0e6c18482cb0646053c152875f02fa3f020a7d69309820232010c01100423ed40f181ed0a8e123411e8307046209dc35d82b9029d07b62a3848d047a0c1c0f6820d046209dc35d86e3100a053a106c0110042078c7da41ed802200847da822703c7176c20183070a8e123411e829303c619bc26086bb041a07b2113c3070a8e123411e8293046209dc35d820100b60a14183822700920b5a113cb6716ca4872106c201091a06242a3969b0479053e00880210a8e123411e820100b60a141838fb505da0aa4184814f0526000cbb6969307ce176c3ad41ed8dc609240f6950929d202320f6c37521d23f84b888fc483c702641384021891a080402d80bb0376142411681768023017401081a915fe0c5c1068fb50022078c183829703da0c6411386d91f823ebc7db8fb1070a04ca18cc04700b606341288bcb05cb10dc15a4227813209dc7d98fbb03ba2f4c30e8fbe83db083402d8aa50175078e0108fb51f6e3ec409981b10f1210047e0810d8dbe3ef2010c0210a82175c136848d057a15542c78e3b03da00b2010cfb50042175c2468317041a08140d18191178204340c481e3044e0d945a48b470a2e2d120f1c5410bae0adc172848d057a15042eb82b70ee2078c3d483f486070c0cb7a93a883db0d640ac4173a9a207b42d5809d8dba0272010c541041a016c183848d0bae0a0ca688285057a09b404c86bb00aa0c6c0238319028a008401481728637123415e85d70346043405083f486330c1c24682bd0d76016c1068285008e4bd404243179f624c1c0994309861e0c3415442498092092413b8088860f080402d822085af4bd40e742cd8982094602d80470176) (q (ReplayFast.packedGroup 6 0x341168201000e0844a468171004a038c86790f121f2120c9d790bd0f8e071c86f83052dee598c8794003a91a05c4006822d004a1b849f381a10266000c8678a9b21f6437c24181e4800708040038211015e4f9c006822d0562072c18a831f028e1244055948d03420a3c370807708060aec904806b040a0524110801f0876000c159807c80070804003821127ce003411682b1028e12443708077291a0684201920900d608140a480ab0462057c2e3856f02da08f405280030eb5001e24880ab291a0804057800d00d608b4184800700ca568ca6682a907de015411886e10b8e03e403c920927ce06842bc856f134208f4001875b00fe10ec05290ed02da34245a1407fa1de04e48374079892202aca468055046203e42e3800d0dc2001c03295a3016e0074184829702e201ac116802501c6020c03c87c709b2065401b824b006a04cc045807f21e2443c86085fd020101fe243853b0f0a159c03f8903219e43cc16890f88117432c04590dc80ff10ec0aa4079801a01ac11680250922015c09980b327f205bc29b807f00f2435483590cf21ba10ec1c7407fa222434c878910f2212120c2054057801a08b4035802501c607340e3849b00fe4444869843b00ad020e0068309040202bc4d2806a80ff025424382f12c410156003806505520fbc18a831f299a007c184849101565234006822d00aa1b840d082b102920a3c159822d04020aeca4681a10dc202bc03589a500fb130432b865d0cd205f407b8943220d015610080af001a01ac18489a5000e019415483ef299a1244055948d045a0154a3b828f006a13bc1de82bb09821b843328943014d015610080af001a01ac18489a5000e019415483ef062a0c7ca6695a3291a08b401287c709821b8433286570cba19a4104817d01ee43b48838055128602cc45b40558266444488393090361001e1848297291a12440558201015e003411680bb050a0b240c681ad17ca0584aee92f5064608942c780b30146075c06c819b241251dc07a964f0c0209942a5800700aa1dec2ec866f2d0204cc32e85c7291a05c424880ab001a01ac116802501c6071c21d80a522220274883406b8402016c183804504ee0a1436b805fa5ea0222006c49104020034904805f00b60c1c02280bb291a02ac9f380910342096407382bd00d61aec04d405f801a1244100805f2a221f1c909947d00d605cc2d582310b8e176c2be856f08061b8c03b82d9017e051c3af9661014901aea3e804d24120a7c035405f801a482401280872632101c10296651652020c0ce813523c641aa006c00d28ee039c01a80ad2632021c27784072c0a5994649400d89220134a8887c72426041c006805f006a1b6414f85ab046204ec2e381790f7a100c2d582d9057e029202fc49100be0a7c2d5400d820e1f1ca88804d004a124410080e300fe01f42d582bb04621b8c408800d034e13bc06a823b01e20c240b0829d00de0afcb028c8081e308041088165047a19bc96140d589de08142d59101033a111406a400d820e01fc03e85ab0dc61244118881103ba0804057951102e2484c3e3804d01c6063c067825900ca003418689a500de03c464281d281e34d5cb8a811080ff041c026807f2a22124410080350aee08cc2d580bb01ea0abc0784107aa220134100805b060e02ec142811b02c20b2497a81070069046e36c80bd24260134100805b01760244183807f0f8e544424884030f7a046c12c81a7020a09bc3af81210b5201b2090c74302fa3b4a08dc20100b602ec183849102ca01b2073c0e3080e0a3c8dc8121008902b6248820100b6011405d8285291a02ac048929680f3121c17892d72bf5009686c84910402009403c9209023602b4026921301ce016c183824901760a1404881cb057a534435d80990135039e01280790402046c904846521d241e4099930b2206138c22280e6815b009403c8201023648242488109051e46e4056804482434c640439665189502b6071820508ca4c2c599407980f202b401290e90922443488a803702424fe483c8183220611140404121a21a02b401290e90402038c0998229118e536c8814079815a009405980790db2040e874910d0266440c89180cb036101e6059802521d2038c03c8119020501e624880a3015a00d4025828306122694af0812100ce007405b8079032214dc0ab41918612009414b8491014602b4059812100ce0194154831f1bce43a410080e104e6171c2ec910d032205fe01b817e832342d41c2918e82af0804070967e82430c240128491006a51dc0259211050602cc05690e90402038c05d828501ea08ac078822d0207443409990f702064482078c4910aee16ac17d85b32e7a08f2056c02521d21244100805b060e011405d8285291a02ac0c6828f0492024405680b3006a041407882c925ea041e11280fb010903c614b86d901e209ba082c14501e7091404240f19e2e3cac1c28e8c815b080402d80bb092201140558025051e0924048948d015a063c12c40ad89220114012948d060e080402d80bb034e05840b2802b8d7608f2012c49104021f1c26c802b00b6011405d948d0342065401a855b04b2009410d402b820a13643e3802b046a4c64840913f228608b4370913922920b7c8a286d702ad00ae082802b020e13643e3820508ca2c8c17f934522062ca422296651642) (ReplayFast.packedGroup 6 0x2f402c8311002e021400e824c802f003c04d809d00b6080405d8095000e1b8c02c812701160c1c0dd848d017a01b41ed85430a8a136c09681c3064a0c4435d805700d605dc91f8285002a038c0018019008e01242f782910e1a005c3d0817d01fe1cac39b8082802f068c17a838721da439487085cd040d001e04e809b091a05dc02d8201050a0c1c00780030db24bd40428047000e035c06680a0800f003c001809d00b6080414283070db24bd404280490522026c00b808b008e00c418480af012a01ac2468177247e038c00382550a8e0a8419a810907fa058c010866f28360bb440c8171071a1df488091bb2c7e3462035c48d00d6028c36c83092dea0c0cbb682548147003c371875f0622016204ec09b00b6080409180a7013a028c16440a78402048c04d830702960c24051c09500b3123402c8230813b0c1c11283230402048c02d8047035e03ec06f836f019d026e02d8201050a0c1c00a82770dae0b2497a8323011a0944b494097844a0dc4b4940958bb6175c02d8201050a02ec183848d001e130404a82dd0dc5022e02d84070282012404240839a22342c6808d1f02563472040cec71c7e3aac7668ebf04fe04c2033c04901e5003e0078067018e020a030c0470109003e249800f0dba05da007c05b0da60054249800f0f6a080436f8307050a0b2403092f50646108c19a955f06b2053a03ed6930119003e04086df0806077c2a3805b0da6124c100830700fa030c165823d05a60a1400783090d321a5c0e29693029e05f404290ed00920bd4074408180b61b7c030c6d304020182033c6d30926080436f86dd084e1f04033805b02ee018605d825501020182033c4270f82124c10081090dba1b7c90781c9010e4c6420180670b560afc6368c7507ee3422033c4270f820804904920f03921b4c249806704b6046409482ab055e0a1412a8309065e0a640f482f5054a1a640744083805a016c369801509261b7410086df060e05dc05d82850102018404184c1012a151c19a806301160b4c18492f5064602341ac814a812b5a840a3803b011a0124b0b408b840200b41ad800f037d020e3698fb50dba080436f802d092605dc02d80bb01020184142808b012a5c0c0414095ad42051c3af8942811700b424986dd02ee016c10080bb01021b7c36980611f82088c946808b0a8e15c412c84db02f9022e36f802d09261b74369817700b6080405d808100c2005411e82d3015e0c8c1ac8259005a020e21181be810308043a3973702d20384265815880fb1b7403e830680ff10ec22290ee80fb0c243af406f80ca016ca2c9301068201ba03cd1151d823b1418090f680d72014ab7406986a2269200ec48d040208c400e812300b30a7c24682010b5608cc18386bb030e0cd412c401d8402123436c8057053e08c405e801d0b5608cc183804901e6021414280bb00a61aec03682a30ebe016419a85451286072c06085710ae6024410d817d078607c4234401d800600b400e40598a820ada00ec04901e6007202bc0770d720af202ac1250809007600e848d053e08c421a86d9017a000c10085ab046644047da875f060e012404280bb03160fac35d806d0546038c0c3833504b22bc40488381220e5d542ba817c803b123414f8231009e00742d5808480a7005410082852b3a02ea00ec48d04620a7c00e8053009e1b6405e8201009a003402d8307005e050409e83eb00da48140f89107264a15c40be4053809e16ac082401d891a080400e80cf041e1aec15e404d824a0bda021c4dd008601047cf81751f31010e040827b06d900e634280032e363fd2016c0c7004f009c01680391f7a1b74021403980163ee40138fb3007200b47df80271f6610ecaf18fad0ce2120c342800b1f721264029848d1f6a13ec0a9814d0266135c2718f95009e5c0ca6991cf032603442ed8beb022500b60168fae8073056c7da402d8da63ef48f18242804f3ebc1168fbb23c63ef43698faf045a3eec8f18fbd091e03b4033800b1f7208047df825d1f6a186c7db8119050a0b2436f830925ea04bc0d98fc10ebe00e4034400b818e009c01680430252019c20d8fbb04020b241558faf0b72478c7de86df01623f040d9800b1f6d010e7dd8fbf1f660e747d7402d8dba031c0138fbf00ba04cc7da8fbd005a2e3c1168fb2804f031c7da858f00ba009ca6d88cd23ca1374099853b0db23f0408b86d31f7900b62c7802d1f6d00960e48002803f123c34e823c801b071403740078d8604ba001c00d0dae00340358025092208040018013009601341078285052e0c2497a80070446101400f4033a172432486180592181007e10080af1342007c021807302da00cc63a8c8d0fd21f9464491d102a9010e58f8b2f01161f943f48b2d23a22caa00fc235058a01c4865803303fd001e370800c800708040038211035a5234006806b004a000c00f80550f8e13640ca813300ae2d8421d804310be41a202bd0b920d64a0c8694055801a52340b8800300aa1b8402b4055892202ac147801f00060034100800704220884a4680af00d60094071830502664fe40b281bd047a19bc02a81d921c9015621d805521aa41ac0f090d280ab10ec04b807900aa445c0db907480ab126402a4079887600dc24181711d5e41cc7588213103e17c49cd82db042a43f202ac53903c216dc83d401f8006)))) (q (q (ReplayFast.packedGroup 6 0x86004825f0026484c00fc02d0091005e003801704020024071848f03121f7c12f801324fa006e369806f0591005e00486dd01c5004e004800f801e02e47d782611f59003e003800901c6097c8dc81c9009600d436982750065003610080208013001c00687df00260024033907f000e003c01a87df0922006c00b804b003e08043ef805b060e01d405d802b00bd007e003800f006a1f7c248801b002e171c059801f0982057403f80a4803f001c00780350fbe124400d801701660a0c03380690982057403f80070fbe2da451a8155003e1b7408180cb0f0e438a00fc7df022a1d2494680c9295e1f9498c8c74802f124403387df003e08c40be85b10cca01d40b591fd00e200fa007c0070922019c10087df0bba01dc00f823102fa16c4332816b23fa00fc0388045002d0026009800d0fbe0024007801f005a001c3ef85dd007601ac03a817c803f001c83f400f84020174016804d060e011c00780d30aba080402d8285060e0054149828d05524bd424781e906460214a70811e801f1574018400980260034004800f005a005410087df003e1d0c02c401f8fbe01d4100805b01760c1c1418015003e00ac369804700e60a44082826e805705f42d484bf0055007e3ef8075008e007c02f817c80eb011c00a82010e82005c036c27704a1017e100805b050a0c1c260805e803f080402d80bb0fbe01b42d4801f000e0054100807304a212ec049823c80e7001c37786f90f6d01b600a82010fbe1a94371827704a2013e9638230801f002410080cf005a016c142800f060e00c602d8047005e0894164400f800e003c3ef85dd0012005410080bd0da60a44027802d00b6092408280bb002e024491d832709ce05f2007c0070012080406787df00ee0b84920803108ce123c9e4823905220edc027800f0fb2480c08896a10d860842007c3f1043a0842004c00900da003c016803b80760c1a036c06d001208043ef804d00ee490424783c10522080c0fa81f905ce07ec016808480db001c00482010fbe00d4018d551075a0842004c0070fbe01ac1de803100ae001c27787df00da36a46cf8bdb0fce00246d2406d800e13bc3ef806d0fd61fcc6f98bf700134ab48e88a35001101b63ef8ded0fd237a451a82c5192101ae00384ef0fbe01342ee805700d601b46f687e51bd501b63f587f11be901ae6d48da70fc6367a02bc0072c0901360038034806300d42ee4013800e003410087df2a3e100c02a804d07660d2c1a4801300ae17741e6806700620022033c28b00050026003802d0012023202bc007006a1f7c100804d080601541a484d9006300b40304013800e080402a8349024a2e44a8f8013006a001c16a810f041e480c6f24013800e080402a83490696136c2ee82f300ee1c0c901848f09220e341488fb5018e019a006c00704021f7c0068013050a015c016803100aa01341a58349011a0214023803500121774035817b097a01da035d43501ba2ec2018c00700ae00b41008013041e00543ef80310e8600ec01a8059803612f4128403b84021f7c36182e08063001c00687df00b2001c0068ceb00762ec402b802d0402004c05d80150fbe00d406b830500622bfc68b85ad1a1e01ac1628c530982020c67d82510a36200c786406b8fbe09ac08a83c68077001c0068057005a080400980bb002a1f7c035858f006a0a0c06b81a90062345c2d68d0f007609ac3a082cc80770dac016804701b608040098285041e0eec664806d167a00ec04284fd0b62147c692406d808e00544038145106a03bc69282191a0e1444755406b800e00343ef80598062177468b403199d61fc40184057800e080400980bb001a1f7c24892132372565c022804b006a01dc02c8ceb058a015c62982310cd2021a02cc40309b60654bb54057800e12443ef82012372012c01a8077008a484c00682c518a613040e28a35049633ec1a682ea8063349c67587f3058a34949118c52801b001c100800d024a1f7c20184db002602ec01884d9006a4a5cacb4031800e080400980bb041e00343ef8055069201340d984db006204943e1802d011a021413b84c1097a011c0368009006a059c1ec40138026016c8dc802c8063080400687df06960152006c7df0062016451a83fb00d61fa402b8cf700ea020c0068073069a2cea041c4bf000e016c0e2820124a228d468d8cf7010607ac36982c881071cbc5c34075800e12fc9288a351a3633dc10086dd03fa2e1a035c00700621f7c51a83fb24a201643e1820119ba339c3f38ce52432191425f806b0dba07f42078cde80d728d46738cdd002a080488082bf0a62146c02d8307166a338405d874705f901663ef86690982015c67187e70fc6339c91e8ce880af1f943f587e91a2a488c68940318f861f7c01884c100ae1fac3f48d130cca081a02bc0570fbe2cd46218ce300e21f9c3f1827719ce55bc67440578fbe015c67187e70fc6339c9568ce880af1f7c3f287eb0fd2597468a40318062015c3f287eb0fd20b146248c4f100e314202bc00700621f0c3ef8c4319ba01d40448047006a015c67387e70bba486202bc20102465a0a018c08d006201c416281fe80632c640398c44804301dc00dc20104461f4c00d86c30b6a0842007c1db000f001c007801d800600b200cc29f0dae16aa00bd1fd146a0212003c00f0136027404a80070dc6) (q (ReplayFast.packedGroup 6 0xad403b94a68003004c01280171f6a022c036807f00460264042802900c617ac260800106fe4aac1c64029800e01e4021402380120094009801d00da01546df881506fe37040468b53038a0d1c28f80531b79005e00b8013086a023c1728fb4802f00740138021002610d4008808725ea01f2008c6d90011001e0068021004a004c03480230076001c21a808f007201fc02482410061001e006805b002601a40448249000d003636f800980420094009800d00be00240148045000600e421a8016801b004c0088249001a017c05c804b0082330c221802a8023003402f80b90066012c01a9295023a01aa006c0110026017c0148033005600d4006940f008100460108013008e0924082805f005202e4020802b09ba0044221835f079d01ae2fc806b0dba010203ac1ad0049016e14b8020804f007403a4025803a0092010c013060d007602d8013803a031c0098027002e1b7415f401584020082008c01504020042005c201001500e600a824e800f001c01c408f84020054128408b800e06e2044c00702a1018e1008062810f0804164408584020aea041c007018901fe003836680a3001c028407b800e271a03cc007047d01de00386fc80eb08041424073800e5a12038c00704d101be003953a80db001c277400980123f02000c0011b3d01ae004912280d3001c7fb4067800e45fa032c0072219017e004800722210166003919880ab00046ca404b801241f2020c009223d00fe00391588077001c7eb4037800e434a01ac00921b900ce00490ca8063001c7e4402f800e44f2016c007218100ae0049106805300247694025840202ea011c0071ca10086014810b2716237a00fc0470286037a008c05b050a03ac005400d802a0804036400b80b60a1416492f5012e0212000c00b06d600040068025004d0036063800180120054100805b060e02ec00680b900021b7400886d300321b7c769911f049e0944024907d2d1a432a008c0090dba10d404c86d30dbe449488f90fb036a4372000c007001a016c01e8001086a09dc04c8011221a442c4f190d28023001c01e80fd0172002c008801b06be035c00f910113c6434200fc03d058a007c2fa89e325821cf486a8e950602433a00fd1131d7a3ae418090f4803712ac1e784dd220100460038cc3220641e426e807904fa5a141e740018012001c00680b90402016c05d8307002a00048918ec7221a093c1288049003641e2000c009000e003405c820100b602ec18380150022007c0248249049e3afc76980051d62000436c8ecc803f002400380150402432c8608e9304a241a400dd2950dc25992008c00d01720c1c14b85fd05de004200cc007018a443a008c00721a64a5400a82011d320944835400d800e002c006820100b602ec18380151c7e3edc008801b049e09447de80491f2a3eb408e8fae80230024005800d1f820c1c21a82771f760434007c29725be3eba006c491008a019c055400b801e0034008801f005a001c2e38003241e002c010910f00324412010c007006e008486090d321fa08d4a8d8289110a17e446b910b2c1e08b48784021893e120429c801921a2085c85f400b8042002c01185d9218643fc0e890d48047002400396772221008600491250bb2445a00cc4450a72006200fc00d001e004436c800a803300dc0bf838b0829002e0038009006e171c88885dd220e002c05984dd088a14941c181328023003c008802d092200641184011801e00440068007001244948888481220e1374a6d802d119e233424885c323ca08c4b7b81372246446436e80a90b5602d488f4011801e1b7c00e400f800e0fcc006800f0022007c0c2809f00b6080414280bb060e0a54149802105924bd4112802303560b145c1402380b6011c03081e706e203ec5528386804300340078011003e061414a80090db21b5c88f9123096a441a00fc009000e444406286d9221d0046003801100063eda008c01100063ef2008c01f000600541008e3f1c7238f47ca825104ee02640088fb51f763ecc1538fb8803f0a540018fbd0f1a0a047d682491f763ed402083de801f003400780070012016c1008015060e1b7405d86df1da6444488f8251049e41f4024807b2195006e004805b0402005418380bb0dbe3b4c7e08045049d003e006800f002610d402d8201013202ec0d680171f6a00447d9848109ba3ee409b93db06ed005e00486dd241e1b7c86e90cb1662447a009c009000e1b7c888400f800e10d402d80b9001e3abc0628eb104021b748878285221643f42428e8121a641cc04796e1008e04cc860810501d5003e00480b9086a070436f9106801b0024876800d2e9a001c0128fb10402016c05d830721c63a7c74e801321d6003c21a8251049e07dc836804909ca4d0c85d401380121b64876400f804a3ec405c95e30b2642ec12490e6801b009401640098012003c004825f2426007c006800904be080407186d30dba073c0e2801a801b002412f92130026007c00640138012038c3698201038a0b24016805a801b0804004825f01c61b4c302848f0fbe005c16492ff1296003419f8054801b1f7c0068013001205f416082c300b6130415f8c74802f080400480e3091e180c3048065064607540178023053a0c8c24780150402156c1dc8695027d004e004825f0402004c0718017017a0714010869f039d) (ReplayFast.packedGroup 4 0xffc41e91e509ba4b94acc91150bfa430a00bc00d01c900460318006801f0174003c0090dc200940138013002e003400780070022051c2ad96a1049a0234030843500f2038c000800d07020f3c26e8050802300240098011000e1b64026808f086a008c00d84dd0031006e0098001079e0d7c00c40118012005c00686d90101003e003800f004600a475f8017000200840098025001e001c011802900f6012401c84350036020c00880588053000401e8443096a0d7c4f1803680470034071400f801a038c0068ec7004a008400680130002012401c8435000e01cc1e784dd00c9001e0069101000e440c00680e3000200840098025009217d40378381086a10e417c8038800f440400780232bb2001a011c00d001e44fc2fc8006801f00040069128800f0004009806f0702566421a843905f2000e04780568003003400180130002001c023804c800f0034000800f000e3ef2007c0090042004c01285d9009e00e2003c013004210d413b800f1f75000600b800100b6004c0128021001a3fec7298fd9000e00e421a827725be3fe2003c00d0026005c0008fd91ff6001c02480471f9604747cf4017801a000a000c013000e005c00080471f6a008c04c8fb300ea0ddc48789111192235cb59850e804700840098025000e3ed426e80390e8e))) (q (ReplayFast.packedGroup 2 0x90403240158026001c00e804706e218f4008c007002200740098027001e011c1b880d1003e075c03082e90029000e006800107fe20fc41d88cb002e006401680650002004c8f09343086a10dc038800280330034033802f045e00fa00bc001002e0ffc41f8019001a440c85f822f21a10066000800d001e) (q (ReplayFast.packedGroup 1 0x60008075001e000c0b88015001a00440028eab29023ada006c001001a000c00a818100ae41a483c824120d50056006800302e200540168057006e) (ReplayFast.packedGroup 0 0x1c01080130012000402486d90015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35295 : (runProg 6 (evenMask 217) (s35295,get4 s35295 0) p35295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h34 h80 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z3299 120),Z7037,(R u1 Z3 1)⟩,⟨Z925,Z4268,Z925,Z925⟩,⟨(R Z1655 u80 80),Z5176,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2571,Z5844,Z2571,Z2571⟩⟩,⟨⟨Z181,Z3517,Z7212,Z181⟩,⟨Z1113,Z4480,Z1113,Z1113⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5373,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R u101 Z2740 101),(R Z6206 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z499,Z3737,(R (R (R Z7470 u16 16) u80 80) u108 108),Z499⟩,⟨(R u27 Z1365 27),Z4688,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2195,Z5475,Z2195,Z2195⟩,⟨(R u121 Z2939 121),Z6586,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z689,Z4060,(R Z7822 u108 108),Z689⟩,⟨Z1511,Z5072,Z1511,Z1511⟩,⟨Z2375,Z5606,Z2375,Z2375⟩,⟨Z3167,Z6871,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3323,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z4322,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1787 u33 33),Z5212,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2616,(R (R Z5970 u16 16) u80 80),Z2616,Z2616⟩⟩,⟨⟨(R u8 Z261 8),Z3574,(R (R Z7298 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1164,Z4532,Z1164,Z1164⟩,⟨(R u37 Z1974 37),Z5402,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2792 120),(R (R Z6313 u16 16) u80 80),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3780,(R (R Z7486 u16 16) u80 80),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z4942,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2235,Z5500,Z2235,Z2235⟩,⟨(R u57 Z2955 57),Z6690,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z717,Z4126,Z717,Z717⟩,⟨Z1531,Z5091,Z1531,Z1531⟩,⟨Z2404,Z5719,Z2404,Z2404⟩,⟨Z3194,Z6913,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3380,Z7139,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1019,Z4364,Z1019,Z1019⟩,⟨Z1828,Z5315,Z1828,Z1828⟩,⟨Z2656,Z6046,Z2656,Z2656⟩⟩,⟨⟨Z352,Z3616,(R (R Z7405 u16 16) u80 80),Z352⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4588,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5429,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2840 120),(R (R Z6337 u16 16) u80 80),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z591 u16 16),Z3822,(R Z7550 u108 108),(R Z591 u16 16)⟩,⟨(R u91 Z1422 91),Z4988,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2304 101),Z5537,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6758,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z766,Z4166,Z766,Z766⟩,⟨Z1549,Z5114,Z1549,Z1549⟩,⟨Z2432,Z5758,Z2432,Z2432⟩,⟨Z3210,(R (R Z6945 u16 16) u80 80),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3443,(R (R Z7173 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u24 Z1096 24),Z4416,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5335,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨Z2687,(R (R Z6111 u16 16) u80 80),Z2687,Z2687⟩⟩,⟨⟨Z472,Z3663,(R (R (R Z7437 u16 16) u80 80) u108 108),Z472⟩,⟨Z1330,Z4644,Z1330,Z1330⟩,⟨Z2130,Z5456,Z2130,Z2130⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6390,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z645,Z3864,Z7701,Z645⟩,⟨(R Z1494 u85 85),Z5022,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2350,Z5557,Z2350,Z2350⟩,⟨Z3105,Z6797,Z3105,Z3105⟩⟩,⟨⟨Z896,Z4220,Z896,Z896⟩,⟨(R u91 Z1584 91),Z5150,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2499 57),Z5789,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3265,Z6983,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3303,Z7044,(R u1 Z8 1)⟩,⟨Z930,Z4280,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5181,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2585,Z5851,Z2585,Z2585⟩⟩,⟨⟨(R Z190 u72 72),Z3524,(R Z7272 u108 108),(R Z190 u72 72)⟩,⟨Z1140,Z4492,Z1140,Z1140⟩,⟨(R u37 Z1914 37),Z5379,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2774 u56 56),(R (R Z6235 u16 16) u80 80),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z505,Z3747,(R (R Z7474 u16 16) u80 80),Z505⟩,⟨(R u27 Z1377 27),Z4704,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2221 u108 108),Z5481,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),(R Z6629 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4080,(R Z7827 u108 108),(R Z695 u16 16)⟩,⟨Z1515,Z5077,Z1515,Z1515⟩,⟨Z2379,Z5671,Z2379,Z2379⟩,⟨Z3174,Z6885,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R (R Z7079 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z4332,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,Z5219,Z1801,Z1801⟩,⟨Z2626,Z5986,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z3579,(R (R Z7303 u16 16) u80 80),(R Z295 u72 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4546,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5409,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2804,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z554 91),Z3789,(R (R Z7494 u85 85) u108 108),(R u91 Z554 91)⟩,⟨Z1394,Z4946,Z1394,Z1394⟩,⟨Z2239,Z5510,Z2239,Z2239⟩,⟨(R u121 Z2975 121),Z6704,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4136,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1536,Z5096,Z1536,Z1536⟩,⟨Z2412,Z5724,Z2412,Z2412⟩,⟨Z3198,(R Z6919 u85 85),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R Z7155 u108 108),(R u65 Z64 65)⟩,⟨Z1031,Z4378,Z1031,Z1031⟩,⟨Z1838,Z5320,Z1838,Z1838⟩,⟨Z2663,Z6058,Z2663,Z2663⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3633,(R (R Z7409 u16 16) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1254,Z4600,Z1254,Z1254⟩,⟨(R Z2086 u33 33),Z5442,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2850,(R (R Z6341 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3830,Z7565,(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z4999,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2313 101),Z5542,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,(R (R Z6779 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z772 u80 80),Z4180,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨Z2436,Z5765,Z2436,Z2436⟩,⟨Z3234,Z6953,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3449,(R (R Z7188 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1100,Z4432,Z1100,Z1100⟩,⟨(R u101 Z1892 101),Z5341,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2692 120),Z6126,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z482,Z3670,(R (R Z7441 u16 16) u80 80),Z482⟩,⟨Z1345,Z4652,Z1345,Z1345⟩,⟨Z2150,Z5462,Z2150,Z2150⟩,⟨(R u57 Z2924 57),(R Z6414 u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z666,Z3874,(R Z7776 u108 108),Z666⟩,⟨(R Z1499 u85 85),Z5039,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2354,Z5567,Z2354,Z2354⟩,⟨(R u121 Z3132 121),Z6830,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z906,Z4230,Z906,Z906⟩,⟨(R u91 Z1591 91),Z5155,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),Z5799,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3271,Z7003,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u120 Z3307 120),(R (R Z7053 u16 16) u80 80),(R (R u1 Z18 1) u33 33)⟩,⟨Z934,Z4292,Z934,Z934⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5190,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R Z2591 u98 98),Z5867,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3551,Z7279,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4508,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5383,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2778,(R (R Z6294 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z509,Z3753,(R (R Z7478 u16 16) u80 80),Z509⟩,⟨(R u91 Z1381 91),Z4728,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2226,Z5488,Z2226,Z2226⟩,⟨(R u57 Z2947 57),(R Z6638 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z703,Z4092,Z7833,Z703⟩,⟨Z1519,Z5082,Z1519,Z1519⟩,⟨Z2388,Z5691,Z2388,Z2388⟩,⟨Z3181,Z6898,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7094,Z35⟩,⟨Z989,Z4342,Z989,Z989⟩,⟨Z1814,Z5276,Z1814,Z1814⟩,⟨Z2644,Z6018,Z2644,Z2644⟩⟩,⟨⟨Z300,Z3595,Z7311,Z300⟩,⟨(R Z1200 u85 85),Z4560,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1998 101),Z5417,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2830 u56 56),(R (R Z6328 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z565,Z3811,Z7516,Z565⟩,⟨(R u27 Z1398 27),Z4953,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2243,Z5516,Z2243,Z2243⟩,⟨(R u121 Z2979 121),Z6732,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z738,Z4148,Z738,Z738⟩,⟨Z1540,Z5101,Z1540,Z1540⟩,⟨Z2420,Z5736,Z2420,Z2420⟩,⟨Z3202,(R (R Z6935 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z7160,Z88⟩,⟨(R Z1040 u88 88),Z4388,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1863 104),Z5325,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2674 120),Z6080,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3641,(R (R (R (R Z7416 u16 16) u80 80) u85 85) u108 108),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4614,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),Z5446,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2887 120),(R (R Z6346 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3841,(R Z7585 u85 85),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1430 91),Z5011,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2322 101),Z5546,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3075,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z830,Z4192,Z830,Z830⟩,⟨(R u27 Z1560 27),Z5132,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2456 u40 40),Z5774,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3247,Z6958,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3488,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u8 Z158 8)⟩,⟨Z1104,Z4446,Z1104,Z1104⟩,⟨(R u101 Z1896 101),Z5361,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),Z6154,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z488,Z3716,(R (R Z7455 u16 16) u80 80),Z488⟩,⟨Z1352,Z4666,Z1352,Z1352⟩,⟨(R (R Z2167 u98 98) u108 108),Z5466,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R Z6442 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z3879,(R Z7780 u108 108),Z671⟩,⟨Z1503,Z5057,Z1503,Z1503⟩,⟨Z2361,Z5575,Z2361,Z2361⟩,⟨(R u121 Z3142 121),(R Z6849 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z911,Z4248,Z911,Z911⟩,⟨(R u91 Z1598 91),Z5159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,Z5806,Z2541,Z2541⟩,⟨Z3280,(R Z7019 u108 108),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3313,(R (R Z7068 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4312,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5194,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2597,Z5954,Z2597,Z2597⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3568,Z7289,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1151 24),Z4524,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u37 Z1969 37),Z5390,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2783 120),(R (R (R Z6300 u16 16) u80 80) u85 85),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3758,(R (R Z7482 u16 16) u80 80),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z4937,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2230,Z5494,Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z6670,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z707,Z4110,Z7838,Z707⟩,⟨Z1527,Z5087,Z1527,Z1527⟩,⟨Z2398,Z5714,Z2398,Z2398⟩,⟨Z3187,Z6908,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R Z7121 u108 108),(R u1 Z40 1)⟩,⟨Z1005,Z4352,Z1005,Z1005⟩,⟨(R u34 Z1821 34),Z5283,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2649,(R (R Z6041 u16 16) u80 80),Z2649,Z2649⟩⟩,⟨⟨(R Z347 u72 72),Z3602,(R (R (R Z7398 u16 16) u80 80) u85 85),(R Z347 u72 72)⟩,⟨(R u24 Z1206 24),Z4578,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5424,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 Z2834 120),(R (R Z6333 u16 16) u80 80),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z586 u16 16),Z3817,Z7536,(R Z586 u16 16)⟩,⟨(R u27 Z1402 27),Z4958,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2278 37),Z5527,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6749 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4156,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1544,Z5108,Z1544,Z1544⟩,⟨Z2427,Z5751,Z2427,Z2427⟩,⟨Z3206,(R (R Z6941 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7167,(R u1 Z104 1)⟩,⟨Z1065,Z4400,Z1065,Z1065⟩,⟨(R u37 Z1879 37),Z5329,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2680 120),Z6094,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z455,Z3647,(R (R (R Z7420 u16 16) u80 80) u85 85),Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4624,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2118,Z5452,Z2118,Z2118⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6366,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z639,Z3860,(R (R Z7612 u85 85) u108 108),Z639⟩,⟨Z1469,Z5018,Z1469,Z1469⟩,⟨Z2341,Z5551,Z2341,Z2341⟩,⟨Z3100,(R (R Z6790 u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z872 65),Z4206,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1570 27),Z5137,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u104 Z2469 104),Z5782,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3260,(R Z6966 u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z165,Z3496,(R (R Z7199 u16 16) u80 80),Z165⟩,⟨(R u24 Z1108 24),Z4464,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1901 101),Z5368,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),(R (R Z6173 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z495,Z3722,(R (R Z7459 u16 16) u80 80),Z495⟩,⟨Z1356,Z4676,Z1356,Z1356⟩,⟨Z2172,Z5471,Z2172,Z2172⟩,⟨(R u121 Z2935 121),(R Z6574 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z679,Z3883,Z7787,Z679⟩,⟨Z1507,Z5065,Z1507,Z1507⟩,⟨Z2368,Z5580,Z2368,Z2368⟩,⟨(R u121 Z3150 121),(R Z6863 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z920,Z4256,Z920,Z920⟩,⟨(R Z1629 u16 16),Z5165,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u34 Z2557 34),Z5821,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3293,Z7027,Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3300,(R (R Z7038 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z926,Z4270,Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),Z5177,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,Z5845,Z2574,Z2574⟩⟩,⟨⟨Z187,Z3519,(R Z7258 u108 108),Z187⟩,⟨Z1114,Z4484,Z1114,Z1114⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5374,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R Z2748 u85 85),Z6210,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z500,Z3742,(R (R (R Z7471 u16 16) u80 80) u108 108),Z500⟩,⟨(R u27 Z1369 27),Z4690,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2217 u108 108),Z5478,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),Z6590,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z690,Z4064,(R Z7823 u108 108),Z690⟩,⟨Z1512,Z5073,Z1512,Z1512⟩,⟨Z2376,Z5616,Z2376,Z2376⟩,⟨Z3170,Z6873,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,(R (R Z7076 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u91 Z971 91),Z4324,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1788 u33 33),Z5213,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2618,(R (R Z5972 u16 16) u80 80),Z2618,Z2618⟩⟩,⟨⟨Z272,Z3575,(R (R (R Z7300 u16 16) u80 80) u108 108),Z272⟩,⟨Z1193,Z4536,Z1193,Z1193⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5403,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2793 120),(R (R Z6314 u16 16) u80 80),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3783,(R (R Z7487 u16 16) u80 80),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),Z4943,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2236,Z5506,Z2236,Z2236⟩,⟨(R u57 Z2956 57),Z6694,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4128,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1533,Z5092,Z1533,Z1533⟩,⟨Z2406,Z5720,Z2406,Z2406⟩,⟨Z3195,Z6914,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3382,Z7144,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1025,Z4368,Z1025,Z1025⟩,⟨(R u34 Z1832 34),Z5316,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2657,Z6048,Z2657,Z2657⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3619,(R (R Z7406 u16 16) u80 80),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4592,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5431,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u120 Z2841 120),(R (R Z6338 u16 16) u80 80),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z593,Z3823,Z7554,Z593⟩,⟨(R u91 Z1423 91),Z4992,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),Z5539,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6760,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z768,Z4168,Z768,Z768⟩,⟨Z1550,Z5115,Z1550,Z1550⟩,⟨Z2433,Z5760,Z2433,Z2433⟩,⟨Z3211,(R Z6946 u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,Z7174,(R u65 Z125 65)⟩,⟨(R u24 Z1097 24),Z4420,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u101 Z1889 101),Z5337,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2688,(R (R Z6112 u16 16) u80 80),Z2688,Z2688⟩⟩,⟨⟨Z475,Z3665,(R (R Z7438 u16 16) u80 80),Z475⟩,⟨Z1331,Z4646,Z1331,Z1331⟩,⟨(R u34 Z2132 34),Z5457,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6394,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z647,Z3866,(R Z7712 u108 108),Z647⟩,⟨(R Z1495 u85 85),Z5026,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2351,Z5558,Z2351,Z2351⟩,⟨(R u57 Z3106 57),(R Z6799 u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z898,Z4222,Z898,Z898⟩,⟨(R u91 Z1585 91),Z5151,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),Z5790,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,Z6988,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3304 120),(R Z7046 u108 108),(R u1 Z9 1)⟩,⟨Z931,Z4284,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5182,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2588 u98 98),Z5852,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z191,Z3525,(R Z7274 u108 108),Z191⟩,⟨Z1141,Z4496,Z1141,Z1141⟩,⟨(R u37 Z1915 37),Z5380,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2775 u56 56),(R (R Z6236 u16 16) u80 80),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z506,Z3749,(R (R Z7475 u16 16) u80 80),Z506⟩,⟨(R u91 Z1378 91),Z4708,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,Z5482,Z2222,Z2222⟩,⟨(R u121 Z2944 121),(R Z6630 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z696,Z4084,(R Z7828 u108 108),Z696⟩,⟨Z1516,Z5078,Z1516,Z1516⟩,⟨Z2380,Z5673,Z2380,Z2380⟩,⟨Z3175,(R (R Z6886 u16 16) u80 80),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R (R Z7080 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z4334,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z5220,Z1811,Z1811⟩,⟨Z2630,(R Z6002 u108 108),Z2630,Z2630⟩⟩,⟨⟨(R Z296 u72 72),Z3589,(R (R Z7304 u16 16) u80 80),(R Z296 u72 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4548,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z5411,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2806,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3792,(R Z7495 u85 85),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z4949,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2240,Z5511,Z2240,Z2240⟩,⟨(R u121 Z2976 121),Z6708,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4140,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1537,Z5097,Z1537,Z1537⟩,⟨Z2414,Z5727,Z2414,Z2414⟩,⟨Z3199,Z6927,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R Z7156 u108 108),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),Z4380,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1850 104),Z5321,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2667,Z6066,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z411 1),Z3635,(R (R Z7410 u16 16) u80 80),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4604,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),Z5443,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2852,(R (R Z6342 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3833,(R Z7579 u85 85),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z5002,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),Z5543,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3069,(R (R (R Z6780 u16 16) u80 80) u85 85),Z3069,Z3069⟩⟩,⟨⟨(R Z773 u80 80),Z4182,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1554 27),Z5128,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2438,Z5767,Z2438,Z2438⟩,⟨Z3236,Z6954,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R (R (R Z7189 u16 16) u80 80) u85 85),(R u65 Z130 65)⟩,⟨Z1101,Z4436,Z1101,Z1101⟩,⟨(R u101 Z1893 101),Z5352,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2693,Z6134,Z2693,Z2693⟩⟩,⟨⟨Z484,Z3697,(R (R Z7442 u16 16) u80 80),Z484⟩,⟨Z1347,Z4656,Z1347,Z1347⟩,⟨Z2162,Z5463,Z2162,Z2162⟩,⟨(R u57 Z2925 57),(R (R Z6422 u85 85) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z668,Z3875,(R Z7777 u108 108),Z668⟩,⟨Z1500,Z5040,Z1500,Z1500⟩,⟨Z2355,Z5570,Z2355,Z2355⟩,⟨(R u121 Z3136 121),Z6833,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z908,Z4232,Z908,Z908⟩,⟨(R u91 Z1592 91),Z5156,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z5800,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3274,Z7005,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z3308 120),(R Z7061 u108 108),(R u65 Z19 65)⟩,⟨Z935,Z4296,Z935,Z935⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5191,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R Z2592 u98 98),Z5868,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3563,Z7280,(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4512,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1939 101),Z5384,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2779 u56 56),(R (R Z6296 u16 16) u80 80),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z510,Z3754,(R (R Z7479 u16 16) u80 80),Z510⟩,⟨(R u91 Z1382 91),Z4732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2227,Z5491,Z2227,Z2227⟩,⟨(R u57 Z2948 57),(R Z6646 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z704,Z4094,Z7834,Z704⟩,⟨Z1520,Z5083,Z1520,Z1520⟩,⟨Z2389,Z5696,Z2389,Z2389⟩,⟨Z3183,Z6900,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R (R Z7100 u85 85) u108 108),(R u1 Z37 1)⟩,⟨(R u24 Z995 24),Z4344,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1817,Z5278,Z1817,Z1817⟩,⟨Z2645,Z6022,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z308 8),Z3596,(R Z7330 u85 85),(R u8 Z308 8)⟩,⟨(R u24 Z1202 24),Z4564,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1999 101),Z5419,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2831 u56 56),(R (R Z6329 u16 16) u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z569,Z3813,Z7519,Z569⟩,⟨(R u27 Z1399 27),Z4954,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2244,Z5521,Z2244,Z2244⟩,⟨(R u121 Z2980 121),(R (R Z6733 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4150,Z739,Z739⟩,⟨Z1541,Z5103,Z1541,Z1541⟩,⟨Z2421,Z5737,Z2421,Z2421⟩,⟨Z3203,(R (R Z6937 u16 16) u80 80),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3420,Z7161,(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),Z4392,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5326,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2676,Z6084,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z441 65),Z3642,(R (R (R Z7417 u16 16) u80 80) u85 85),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4616,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),Z5448,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6348 u16 16) u80 80),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z618,Z3854,(R Z7586 u85 85),Z618⟩,⟨Z1447,Z5012,Z1447,Z1447⟩,⟨Z2325,Z5548,Z2325,Z2325⟩,⟨Z3076,(R (R Z6787 u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z836 1),Z4196,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1564 27),Z5133,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2460 u16 16) u40 40),Z5776,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3257,(R Z6960 u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3489,(R (R Z7196 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z1105,Z4448,Z1105,Z1105⟩,⟨(R u101 Z1897 101),Z5362,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2708 37),Z6158,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z489,Z3718,(R (R Z7456 u16 16) u80 80),Z489⟩,⟨Z1353,Z4668,Z1353,Z1353⟩,⟨(R Z2168 u98 98),Z5467,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2932 121),(R Z6446 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z676,Z3880,(R Z7781 u108 108),Z676⟩,⟨Z1504,Z5058,Z1504,Z1504⟩,⟨Z2362,Z5576,Z2362,Z2362⟩,⟨(R u121 Z3143 121),Z6850,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z913,Z4250,Z913,Z913⟩,⟨Z1606,Z5162,Z1606,Z1606⟩,⟨(R u34 Z2547 34),Z5815,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3283,Z7022,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R (R Z7069 u16 16) u80 80) u85 85),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4314,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5205,Z1765,Z1765⟩,⟨Z2598,Z5956,Z2598,Z2598⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3569,(R (R Z7293 u16 16) u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1152 24),Z4526,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u37 Z1970 37),Z5394,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,(R (R Z6305 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z522 27),Z3762,(R (R Z7483 u16 16) u80 80),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z4938,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2231,Z5496,Z2231,Z2231⟩,⟨(R u57 Z2952 57),Z6676,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z714,Z4112,Z7839,Z714⟩,⟨Z1528,Z5088,Z1528,Z1528⟩,⟨Z2401,Z5715,Z2401,Z2401⟩,⟨Z3188,(R Z6910 u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,Z7126,(R u1 Z41 1)⟩,⟨(R u24 Z1008 24),Z4358,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u34 Z1822 34),Z5296,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2650,(R (R Z6042 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R Z348 u72 72),Z3613,(R (R Z7400 u16 16) u80 80),(R Z348 u72 72)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4580,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u104 Z2048 104),Z5425,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u120 Z2836 120),(R (R Z6334 u16 16) u80 80),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z587 u16 16),Z3818,Z7537,(R Z587 u16 16)⟩,⟨(R u27 Z1403 27),Z4963,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2285 37),Z5529,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6750,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z761,Z4160,Z761,Z761⟩,⟨Z1545,Z5109,Z1545,Z1545⟩,⟨Z2429,Z5752,Z2429,Z2429⟩,⟨Z3207,(R (R Z6942 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,Z7168,(R u65 Z115 65)⟩,⟨Z1066,Z4402,Z1066,Z1066⟩,⟨(R u37 Z1880 37),Z5331,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2684 120),Z6098,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z459,Z3649,(R (R (R Z7421 u16 16) u80 80) u85 85),Z459⟩,⟨Z1307,Z4628,Z1307,Z1307⟩,⟨(R u34 Z2126 34),Z5453,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u120 Z2896 120),(R Z6374 u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z640,Z3861,(R Z7620 u85 85),Z640⟩,⟨Z1470,Z5019,Z1470,Z1470⟩,⟨Z2342,Z5552,Z2342,Z2342⟩,⟨(R Z3101 u108 108),(R (R Z6791 u16 16) u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z878 u85 85),Z4208,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1571 27),Z5139,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u104 Z2475 104),Z5786,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3262,(R Z6967 u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z175,Z3508,(R (R Z7200 u16 16) u80 80),Z175⟩,⟨(R u24 Z1109 24),Z4468,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1902 101),Z5370,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),(R (R Z6175 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z496,Z3724,(R (R Z7460 u16 16) u80 80),Z496⟩,⟨Z1357,Z4682,Z1357,Z1357⟩,⟨Z2175,Z5472,Z2175,Z2175⟩,⟨(R u121 Z2936 121),(R Z6576 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z680,Z4052,(R Z7818 u108 108),Z680⟩,⟨Z1508,Z5066,Z1508,Z1508⟩,⟨Z2369,Z5587,Z2369,Z2369⟩,⟨Z3155,(R Z6865 u108 108),Z3155,Z3155⟩⟩,⟨⟨Z921,Z4258,Z921,Z921⟩,⟨Z1636,Z5171,Z1636,Z1636⟩,⟨(R u34 Z2558 34),Z5822,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3294,Z7028,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3301 120),Z7039,(R u1 Z5 1)⟩,⟨Z927,Z4272,Z927,Z927⟩,⟨(R (R Z1657 u80 80) u88 88),Z5178,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2580,Z5846,Z2580,Z2580⟩⟩,⟨⟨(R Z188 u72 72),Z3521,Z7259,(R Z188 u72 72)⟩,⟨Z1138,Z4488,Z1138,Z1138⟩,⟨(R u37 (R u34 Z1912 34) 37),Z5376,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨Z2753,(R (R Z6233 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z501,Z3745,(R (R (R Z7472 u16 16) u80 80) u108 108),Z501⟩,⟨(R u27 Z1372 27),Z4692,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2219 u108 108),Z5479,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),Z6594,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z691,Z4068,(R Z7824 u108 108),Z691⟩,⟨Z1513,Z5074,Z1513,Z1513⟩,⟨Z2377,Z5641,Z2377,Z2377⟩,⟨Z3172,Z6879,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,(R (R Z7077 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u91 Z973 91),Z4326,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,Z5214,Z1799,Z1799⟩,⟨Z2621,Z5974,Z2621,Z2621⟩⟩,⟨⟨Z290,Z3577,(R (R Z7301 u16 16) u80 80),Z290⟩,⟨Z1194,Z4542,Z1194,Z1194⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5405,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2794 120),(R (R Z6316 u16 16) u80 80),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3784,(R (R Z7488 u16 16) u80 80),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),Z4944,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2237,Z5507,Z2237,Z2237⟩,⟨(R u121 Z2973 121),Z6698,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4130,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1534,Z5093,Z1534,Z1534⟩,⟨Z2407,Z5722,Z2407,Z2407⟩,⟨Z3196,(R (R Z6917 u16 16) u80 80),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,(R Z7152 u108 108),(R u65 Z62 65)⟩,⟨Z1029,Z4372,Z1029,Z1029⟩,⟨(R u34 Z1833 34),Z5317,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2661,(R Z6050 u85 85),Z2661,Z2661⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3620,(R (R Z7407 u16 16) u80 80),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4594,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u57 Z2067 57),Z5432,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2845,(R (R Z6339 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z605,Z3824,Z7558,Z605⟩,⟨(R u91 Z1424 91),Z4994,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2310 101),Z5540,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6764 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z770,Z4170,Z770,Z770⟩,⟨Z1551,Z5116,Z1551,Z1551⟩,⟨Z2434,Z5761,Z2434,Z2434⟩,⟨Z3219,Z6948,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,Z7179,(R u65 Z126 65)⟩,⟨(R u24 Z1098 24),Z4424,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u101 Z1890 101),Z5338,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2690 120),Z6114,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z478,Z3666,(R (R Z7439 u16 16) u80 80),Z478⟩,⟨Z1332,Z4648,Z1332,Z1332⟩,⟨(R u34 Z2135 34),Z5458,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2917 57),Z6398,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z648,Z3868,Z7721,Z648⟩,⟨Z1496,Z5029,Z1496,Z1496⟩,⟨Z2352,Z5563,Z2352,Z2352⟩,⟨(R u57 Z3112 57),Z6800,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z901,Z4226,Z901,Z901⟩,⟨(R u91 Z1586 91),Z5152,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),Z5793,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3268,Z6989,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3305 120),Z7047,(R u1 Z10 1)⟩,⟨Z932,Z4288,Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5184,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2589,Z5854,Z2589,Z2589⟩⟩,⟨⟨(R Z192 u72 72),Z3545,(R Z7275 u108 108),(R Z192 u72 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4504,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5381,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2776 u56 56),Z6284,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z507,Z3750,(R (R Z7476 u16 16) u80 80),Z507⟩,⟨(R u91 Z1379 91),Z4722,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2224,Z5485,Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z6632 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z697 u16 16),Z4086,(R Z7830 u108 108),(R Z697 u16 16)⟩,⟨Z1517,Z5079,Z1517,Z1517⟩,⟨Z2381,Z5674,Z2381,Z2381⟩,⟨Z3178,Z6895,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R (R Z7081 u16 16) u80 80),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),Z4336,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,Z5221,Z1812,Z1812⟩,⟨Z2641,Z6014,Z2641,Z2641⟩⟩,⟨⟨(R Z297 u72 72),Z3591,(R (R Z7305 u16 16) u80 80),(R Z297 u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4552,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z5415,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R (R Z6325 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3799,(R Z7498 u85 85),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z4950,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2241,Z5512,Z2241,Z2241⟩,⟨(R u121 Z2977 121),Z6710,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,Z4142,Z724,Z724⟩,⟨Z1538,Z5099,Z1538,Z1538⟩,⟨Z2415,Z5733,Z2415,Z2415⟩,⟨Z3200,(R (R Z6932 u16 16) u80 80),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R Z7157 u108 108),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),Z4382,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1851 104),Z5322,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2670 u56 56),Z6068,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3637,(R (R (R Z7412 u16 16) u80 80) u85 85),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4610,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2096 121),Z5444,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,(R (R Z6344 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R Z615 u108 108),Z3835,(R Z7582 u85 85),(R Z615 u108 108)⟩,⟨(R u91 Z1428 91),Z5005,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),Z5544,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3073,(R (R Z6782 u16 16) u80 80),Z3073,Z3073⟩⟩,⟨⟨(R Z774 u80 80),Z4184,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1558 27),Z5129,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2441,Z5771,Z2441,Z2441⟩,⟨Z3237,Z6955,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z139,Z3460,(R (R Z7191 u16 16) u80 80),Z139⟩,⟨Z1102,Z4440,Z1102,Z1102⟩,⟨(R u101 Z1894 101),Z5353,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2697,(R Z6142 u108 108),Z2697,Z2697⟩⟩,⟨⟨Z485,Z3701,(R (R Z7443 u16 16) u80 80),Z485⟩,⟨Z1350,Z4662,Z1350,Z1350⟩,⟨(R (R Z2164 u98 98) u108 108),Z5464,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R Z6434 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z669,Z3876,(R Z7778 u108 108),Z669⟩,⟨Z1501,Z5041,Z1501,Z1501⟩,⟨Z2358,Z5572,Z2358,Z2358⟩,⟨(R u121 Z3137 121),Z6835,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z909,Z4236,Z909,Z909⟩,⟨(R u91 Z1596 91),Z5157,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2532 121),Z5801,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3276,(R Z7016 u108 108),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3309,Z7066,(R u65 Z20 65)⟩,⟨Z936,Z4304,Z936,Z936⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5192,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R Z2593 u98 98),Z5872,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3564,Z7282,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1147 u88 88),Z4516,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1940 101),Z5387,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2780 120),(R (R (R Z6297 u16 16) u80 80) u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z511,Z3755,(R (R Z7480 u16 16) u80 80),Z511⟩,⟨(R u91 Z1383 91),Z4912,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2228,Z5492,Z2228,Z2228⟩,⟨(R u57 Z2949 57),Z6662,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z4096,Z7836,Z705⟩,⟨Z1521,Z5085,Z1521,Z1521⟩,⟨Z2392,Z5708,Z2392,Z2392⟩,⟨Z3184,(R (R Z6902 u16 16) u80 80),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R Z7104 u85 85),(R u1 Z38 1)⟩,⟨(R u24 Z1001 24),Z4346,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1818,Z5279,Z1818,Z1818⟩,⟨Z2646,Z6026,Z2646,Z2646⟩⟩,⟨⟨Z326,Z3598,(R Z7380 u108 108),Z326⟩,⟨(R u24 Z1203 24),Z4568,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2000 101),Z5421,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2832,(R (R Z6330 u16 16) u80 80),Z2832,Z2832⟩⟩,⟨⟨Z580,Z3814,Z7520,Z580⟩,⟨(R u27 Z1400 27),Z4955,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2245,Z5523,Z2245,Z2245⟩,⟨(R u121 Z2981 121),(R Z6735 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z745 u16 16),Z4152,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1542,Z5105,Z1542,Z1542⟩,⟨Z2424,Z5741,Z2424,Z2424⟩,⟨Z3204,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,Z7162,(R u1 Z101 1)⟩,⟨Z1044,Z4396,Z1044,Z1044⟩,⟨(R u37 Z1875 37),Z5327,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2678 120),Z6086,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3644,(R (R (R Z7418 u16 16) u80 80) u85 85),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4620,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,Z5449,Z2112,Z2112⟩,⟨(R u120 Z2890 120),(R Z6350 u85 85),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z621,Z3858,(R (R Z7598 u85 85) u108 108),Z621⟩,⟨Z1455,Z5013,Z1455,Z1455⟩,⟨Z2329,Z5549,Z2329,Z2329⟩,⟨Z3077,(R (R Z6788 u16 16) u80 80),Z3077,Z3077⟩⟩,⟨⟨(R u65 Z859 65),Z4200,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5135,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2461 u16 16) u40 40),Z5778,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3258,(R (R Z6964 u85 85) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3491,(R (R Z7197 u16 16) u80 80),(R u8 Z160 8)⟩,⟨(R u24 Z1106 24),Z4452,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1898 101),Z5363,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2710 37),Z6162,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z491,Z3719,(R (R Z7457 u16 16) u80 80),Z491⟩,⟨Z1354,Z4670,Z1354,Z1354⟩,⟨(R (R Z2169 u98 98) u108 108),Z5468,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z6518,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z677,Z3881,Z7783,Z677⟩,⟨Z1505,Z5059,Z1505,Z1505⟩,⟨Z2365,Z5578,Z2365,Z2365⟩,⟨(R u121 Z3144 121),Z6852,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z914,Z4252,Z914,Z914⟩,⟨(R u24 Z1617 24),Z5163,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u34 Z2553 34),Z5816,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3291,Z7023,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R (R Z7071 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4316,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,Z5206,Z1773,Z1773⟩,⟨Z2600,Z5958,Z2600,Z2600⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3570,(R (R (R Z7294 u16 16) u80 80) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1154 24),Z4528,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1971 37),Z5400,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2788,(R (R Z6306 u16 16) u80 80),Z2788,Z2788⟩⟩,⟨⟨(R u27 Z531 27),Z3763,(R (R Z7484 u16 16) u80 80),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z4940,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2232,Z5497,Z2232,Z2232⟩,⟨(R u57 Z2953 57),Z6680,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z715,Z4116,Z7850,Z715⟩,⟨Z1529,Z5089,Z1529,Z1529⟩,⟨Z2402,Z5716,Z2402,Z2402⟩,⟨Z3192,Z6911,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3376,Z7127,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1013,Z4360,Z1013,Z1013⟩,⟨Z1826,Z5300,Z1826,Z1826⟩,⟨Z2651,(R (R Z6043 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z349 u72 72),Z3614,(R (R Z7402 u16 16) u80 80),(R Z349 u72 72)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4584,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5426,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 Z2837 120),(R (R Z6335 u16 16) u80 80),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z588 u16 16),Z3820,(R Z7546 u108 108),(R Z588 u16 16)⟩,⟨(R u27 Z1404 27),Z4965,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2291 37),Z5532,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6755,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z764,Z4162,Z764,Z764⟩,⟨Z1546,Z5112,Z1546,Z1546⟩,⟨Z2430,Z5753,Z2430,Z2430⟩,⟨Z3208,(R (R Z6943 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,Z7169,(R u65 Z116 65)⟩,⟨Z1067,Z4404,Z1067,Z1067⟩,⟨(R u37 Z1881 37),Z5333,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2685 120),(R (R Z6109 u16 16) u80 80),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z463,Z3651,(R (R (R Z7422 u16 16) u80 80) u85 85),Z463⟩,⟨Z1324,Z4632,Z1324,Z1324⟩,⟨(R u34 Z2128 34),Z5454,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6378,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z642,Z3862,(R Z7623 u85 85),Z642⟩,⟨Z1473,Z5020,Z1473,Z1473⟩,⟨Z2345,Z5553,Z2345,Z2345⟩,⟨(R Z3102 u108 108),(R (R Z6792 u16 16) u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z883,Z4212,Z883,Z883⟩,⟨(R u27 Z1572 27),Z5146,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5787,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3263,(R Z6968 u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z176,Z3512,(R (R Z7201 u16 16) u80 80),Z176⟩,⟨(R u24 Z1110 24),Z4472,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1903 101),Z5371,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z6178,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z3726,(R (R (R Z7468 u16 16) u80 80) u108 108),Z497⟩,⟨Z1358,Z4684,Z1358,Z1358⟩,⟨Z2193,Z5473,Z2193,Z2193⟩,⟨(R u121 Z2937 121),Z6580,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z681,Z4056,(R Z7819 u108 108),Z681⟩,⟨Z1509,Z5067,Z1509,Z1509⟩,⟨Z2371,Z5596,Z2371,Z2371⟩,⟨Z3158,(R Z6868 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z922,Z4260,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),Z5172,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u34 Z2560 34),Z5829,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨(R u120 Z3295 120),Z7031,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3302,Z7042,(R u1 Z6 1)⟩,⟨Z929,Z4276,Z929,Z929⟩,⟨(R (R Z1658 u80 80) u88 88),Z5180,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2582,Z5850,Z2582,Z2582⟩⟩,⟨⟨(R Z189 u72 72),Z3522,Z7261,(R Z189 u72 72)⟩,⟨Z1139,Z4490,Z1139,Z1139⟩,⟨(R u37 Z1913 37),Z5377,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2771,(R (R Z6234 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z504,Z3746,(R (R (R Z7473 u16 16) u80 80) u108 108),Z504⟩,⟨(R u27 Z1374 27),Z4700,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2220 u108 108),Z5480,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z6598,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4072,(R Z7825 u108 108),(R Z694 u16 16)⟩,⟨Z1514,Z5076,Z1514,Z1514⟩,⟨Z2378,Z5661,Z2378,Z2378⟩,⟨Z3173,Z6884,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R (R Z7078 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u91 Z977 91),Z4328,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1800,Z5215,Z1800,Z1800⟩,⟨Z2623,(R Z5978 u85 85),Z2623,Z2623⟩⟩,⟨⟨(R Z294 u72 72),Z3578,(R (R Z7302 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4544,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5407,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2797,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z550 91),Z3786,(R Z7490 u85 85),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),Z4945,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2238,Z5508,Z2238,Z2238⟩,⟨(R u121 Z2974 121),Z6702,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4132,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1535,Z5095,Z1535,Z1535⟩,⟨Z2409,Z5723,Z2409,Z2409⟩,⟨Z3197,Z6918,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,(R Z7154 u108 108),(R u65 Z63 65)⟩,⟨Z1030,Z4376,Z1030,Z1030⟩,⟨(R u34 Z1834 34),Z5318,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2662,(R Z6052 u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3632,(R (R Z7408 u16 16) u80 80),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4596,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u57 Z2076 57),Z5441,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2847,(R (R Z6340 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z612 u80 80),Z3825,Z7563,(R Z612 u80 80)⟩,⟨(R u91 Z1425 91),Z4995,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2311 101),Z5541,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6774,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4178,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1552,Z5125,Z1552,Z1552⟩,⟨Z2435,Z5763,Z2435,Z2435⟩,⟨Z3233,(R Z6952 u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3447,Z7184,(R u65 Z127 65)⟩,⟨(R u24 Z1099 24),Z4428,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u101 Z1891 101),Z5339,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2691 120),(R Z6118 u85 85),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z481,Z3668,(R (R Z7440 u16 16) u80 80),Z481⟩,⟨Z1344,Z4650,Z1344,Z1344⟩,⟨Z2140,Z5461,Z2140,Z2140⟩,⟨(R u57 Z2918 57),(R Z6406 u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z665,Z3873,Z7728,Z665⟩,⟨(R Z1498 u85 85),Z5033,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2353,Z5566,Z2353,Z2353⟩,⟨(R u57 Z3118 57),(R Z6807 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z904,Z4228,Z904,Z904⟩,⟨(R u91 Z1590 91),Z5154,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),Z5796,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3270,(R Z7002 u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3306,Z7052,(R u1 Z15 1)⟩,⟨Z933,Z4290,Z933,Z933⟩,⟨(R u34 Z1726 34),Z5185,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R Z2590 u98 98),Z5866,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3546,(R Z7277 u108 108),(R Z193 u72 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4506,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5382,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2777 u56 56),(R (R Z6293 u16 16) u80 80),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z508,Z3752,(R (R Z7477 u16 16) u80 80),Z508⟩,⟨(R u91 Z1380 91),Z4724,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2225,Z5487,Z2225,Z2225⟩,⟨Z2946,(R Z6636 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z702,Z4088,(R Z7831 u108 108),Z702⟩,⟨Z1518,Z5081,Z1518,Z1518⟩,⟨Z2382,Z5678,Z2382,Z2382⟩,⟨Z3180,Z6897,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z7089,(R u65 Z34 65)⟩,⟨Z985,Z4340,Z985,Z985⟩,⟨Z1813,Z5274,Z1813,Z1813⟩,⟨Z2642,Z6016,Z2642,Z2642⟩⟩,⟨⟨Z298,Z3593,(R (R Z7306 u16 16) u80 80),Z298⟩,⟨(R Z1199 u88 88),Z4556,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1997 101),Z5416,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2829 u56 56),(R (R Z6326 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3810,Z7513,(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z4951,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2242,Z5515,Z2242,Z2242⟩,⟨(R u121 Z2978 121),(R (R Z6716 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z737,Z4144,Z737,Z737⟩,⟨Z1539,Z5100,Z1539,Z1539⟩,⟨Z2418,Z5735,Z2418,Z2418⟩,⟨Z3201,(R (R (R Z6933 u16 16) u80 80) u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3415,Z7159,(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z4384,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,Z5324,Z1854,Z1854⟩,⟨(R Z2673 u56 56),(R Z6074 u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R (R (R Z7414 u16 16) u80 80) u85 85),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4612,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2100 121),Z5445,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2886 120),(R (R Z6345 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3837,(R Z7584 u85 85),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1429 91),Z5010,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),Z5545,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,(R (R Z6784 u16 16) u80 80),Z3074,Z3074⟩⟩,⟨⟨(R Z775 u80 80),Z4188,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1559 27),Z5131,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2447,Z5773,Z2447,Z2447⟩,⟨Z3245,Z6956,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R (R Z7193 u16 16) u80 80),Z141⟩,⟨Z1103,Z4444,Z1103,Z1103⟩,⟨(R u101 Z1895 101),Z5360,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,Z6146,Z2700,Z2700⟩⟩,⟨⟨Z486,Z3713,(R (R (R Z7454 u16 16) u80 80) u108 108),Z486⟩,⟨Z1351,Z4664,Z1351,Z1351⟩,⟨(R (R Z2165 u98 98) u108 108),Z5465,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z6438 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z670,Z3878,(R Z7779 u108 108),Z670⟩,⟨Z1502,Z5056,Z1502,Z1502⟩,⟨Z2359,Z5574,Z2359,Z2359⟩,⟨(R u121 Z3138 121),Z6837,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z910,Z4244,Z910,Z910⟩,⟨(R u91 Z1597 91),Z5158,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,Z5805,Z2537,Z2537⟩,⟨Z3277,(R Z7018 u108 108),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3310 120),Z7067,(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4308,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5193,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2594,(R (R Z5894 u16 16) u80 80),Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3566,Z7287,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨(R u101 Z1941 101),Z5388,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2781 120),(R (R (R Z6298 u16 16) u80 80) u85 85),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z512,Z3756,(R (R Z7481 u16 16) u80 80),Z512⟩,⟨(R u91 Z1384 91),Z4921,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2229,Z5493,Z2229,Z2229⟩,⟨(R u57 Z2950 57),Z6664,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z706,Z4100,Z7837,Z706⟩,⟨Z1524,Z5086,Z1524,Z1524⟩,⟨Z2394,Z5709,Z2394,Z2394⟩,⟨Z3186,Z6903,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3372,(R Z7106 u85 85),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 Z1002 24),Z4348,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u34 Z1820 34),Z5282,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2647,Z6030,Z2647,Z2647⟩⟩,⟨⟨Z343,Z3601,Z7383,Z343⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4572,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5422,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 Z2833 120),(R (R Z6332 u16 16) u80 80),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z581,Z3816,(R Z7532 u108 108),Z581⟩,⟨(R u27 Z1401 27),Z4957,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,Z5526,Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z6744,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4154,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1543,Z5106,Z1543,Z1543⟩,⟨Z2426,Z5750,Z2426,Z2426⟩,⟨Z3205,(R (R Z6940 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,Z7163,(R u1 Z103 1)⟩,⟨Z1063,Z4398,Z1063,Z1063⟩,⟨(R u37 Z1876 37),Z5328,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2679 120),Z6090,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3645,(R (R (R Z7419 u16 16) u80 80) u85 85),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4622,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,Z5451,Z2117,Z2117⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6358,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z634,Z3859,(R Z7603 u85 85),Z634⟩,⟨Z1456,Z5014,Z1456,Z1456⟩,⟨Z2335,Z5550,Z2335,Z2335⟩,⟨(R Z3099 u108 108),(R (R Z6789 u16 16) u80 80),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4204,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5136,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2463 104),Z5780,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3259,(R Z6965 u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z161,Z3495,(R (R Z7198 u16 16) u80 80),Z161⟩,⟨(R u24 Z1107 24),Z4460,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1899 101),Z5366,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2716 37),Z6166,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z492,Z3721,(R (R Z7458 u16 16) u80 80),Z492⟩,⟨Z1355,Z4672,Z1355,Z1355⟩,⟨Z2170,Z5470,Z2170,Z2170⟩,⟨(R u121 Z2934 121),Z6526,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z678,Z3882,Z7784,Z678⟩,⟨Z1506,Z5061,Z1506,Z1506⟩,⟨Z2367,Z5579,Z2367,Z2367⟩,⟨(R u121 Z3149 121),Z6855,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z918,Z4254,Z918,Z918⟩,⟨(R u24 Z1621 24),Z5164,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2554,Z5820,Z2554,Z2554⟩,⟨(R u120 Z3292 120),Z7024,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,(R (R Z7073 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4320,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1786 u33 33),Z5207,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2613,(R (R Z5969 u16 16) u80 80),Z2613,Z2613⟩⟩,⟨⟨Z247,Z3572,(R (R Z7296 u16 16) u80 80),Z247⟩,⟨(R u24 Z1158 24),Z4530,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1972 37),Z5401,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2790 120),(R (R Z6308 u16 16) u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3764,(R (R Z7485 u16 16) u80 80),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),Z4941,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2233,Z5498,Z2233,Z2233⟩,⟨(R u57 Z2954 57),Z6684,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z716,Z4120,Z716,Z716⟩,⟨Z1530,Z5090,Z1530,Z1530⟩,⟨Z2403,Z5718,Z2403,Z2403⟩,⟨Z3193,Z6912,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,(R Z7138 u108 108),(R u1 Z43 1)⟩,⟨Z1018,Z4362,Z1018,Z1018⟩,⟨Z1827,Z5313,Z1827,Z1827⟩,⟨Z2655,(R (R Z6044 u16 16) u80 80),Z2655,Z2655⟩⟩,⟨⟨(R Z350 u72 72),Z3615,(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z350 u72 72)⟩,⟨(R u24 Z1212 24),Z4586,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5428,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 Z2839 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z590 u16 16),Z3821,(R Z7549 u108 108),(R Z590 u16 16)⟩,⟨(R u91 Z1421 91),Z4969,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2299,Z5536,Z2299,Z2299⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6757 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z765,Z4164,Z765,Z765⟩,⟨Z1548,Z5113,Z1548,Z1548⟩,⟨Z2431,Z5754,Z2431,Z2431⟩,⟨Z3209,(R (R Z6944 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3441,Z7172,(R u65 Z117 65)⟩,⟨Z1095,Z4412,Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z5334,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2686 120),(R (R Z6110 u16 16) u80 80),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z471,Z3661,(R (R Z7435 u16 16) u80 80),Z471⟩,⟨Z1329,Z4640,Z1329,Z1329⟩,⟨Z2129,Z5455,Z2129,Z2129⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6380,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z643,Z3863,(R Z7629 u85 85),Z643⟩,⟨Z1483,Z5021,Z1483,Z1483⟩,⟨Z2348,Z5556,Z2348,Z2348⟩,⟨(R Z3103 u108 108),Z6795,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z894,Z4216,Z894,Z894⟩,⟨(R u91 Z1580 91),Z5148,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),Z5788,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,(R Z6970 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z177,Z3515,Z7209,Z177⟩,⟨(R u24 Z1111 24),Z4476,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1904 101),Z5372,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2738 101),Z6180,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z498,Z3729,(R (R (R Z7469 u16 16) u80 80) u108 108),Z498⟩,⟨(R u27 Z1362 27),Z4686,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2194,Z5474,Z2194,Z2194⟩,⟨(R u121 Z2938 121),Z6584,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z688,Z4058,(R Z7820 u108 108),Z688⟩,⟨Z1510,Z5071,Z1510,Z1510⟩,⟨Z2374,Z5599,Z2374,Z2374⟩,⟨Z3166,Z6870,Z3166,Z3166⟩⟩,⟨⟨Z924,Z4264,Z924,Z924⟩,⟨(R Z1654 u88 88),Z5175,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2563,Z5841,Z2563,Z2563⟩,⟨(R u120 Z3298 120),Z7035,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35295 ok35295)
