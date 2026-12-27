import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s30051 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 9372081014206750490710) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 140750240251924) (lf 13758980235) (lf 13758980235)) (lf 17114734831)) (node (node (lf 9597722763) (lf 125353386082388) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 1044959917650018318) (lf 11879702697) (lf 11879702697)) (node (lf 51133264076883) (lf 8560118009296671146032) (lf 51133264076883) (lf 51133264076883)) (lf 16980549813)) (node (node (lf 3691175955) (lf 102266661453876) (lf 3691175955) (lf 3691175955)) (node (lf 8120639529) (lf 1022418281489170468) (lf 8120639529) (lf 8120639529)) (lf 9224362949183415074970) (lf 9445881521099733975230)) (node (node (lf 990895282450497676) (lf 131953878499386) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13356277955) (lf 124808529952848) (lf 13356277955) (lf 13356277955)) (lf 66527500738601) (lf 3522871))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1400971) (lf 139653412798566) (lf 1400971) (lf 1400971)) (node (lf 114912724082829) (lf 8191345243114743496726) (lf 114912724082829) (lf 114912724082829)) (lf 141303419363505)) (node (node (lf 13758505101) (lf 15436144742) (lf 13758505101) (lf 13758505101)) (node (lf 12550856883) (lf 1044959918052671508) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 8560136028093227171896) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 3825475609) (lf 126455917625396) (lf 3825475609) (lf 3825475609)) (node (lf 11585104750433446215706) (lf 1022431475763118118) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 8523604055) (lf 3227913)) (node (node (lf 3422855203) (lf 126457528238156) (lf 3422855203) (lf 3422855203)) (node (lf 125907571876035) (lf 1022435875957178438) (lf 125907571876035) (lf 125907571876035)) (lf 892971) (lf 3547567))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 1062952877562298508) (lf 1022401787203895308) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14966939847) (lf 1153042461221421082) (lf 14966939847) (lf 14966939847)) (lf 974899)) (node (node (lf 9731956877) (lf 125353386246244) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 1044959918186889238) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1044939579771912252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 50031738707987) (lf 12214501430) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107771) (lf 140754334122032) (lf 8389107771) (lf 8389107771)) (lf 107598678076773038304280644) (lf 3211543)) (node (node (lf 15369412773) (lf 1035947767908483156) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044291) (lf 1044959922884509788) (lf 127008023044291) (lf 127008023044291)) (lf 1958059) (lf 3375445))) (node (node (node (lf 1187975) (lf 1035926877187244039) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 1022398488803180558) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1153040262600785952) (lf 14027432137) (lf 14027432137)) (lf 1859795)) (node (node (lf 10403094675) (lf 131953073193006) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 1022408385615937568) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311374549144) (lf 140752253861980) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513900345000124)) (node (node (lf 14832328853) (lf 8855464076158700388406) (lf 14832328853) (lf 14832328853)) (node (lf 140200551866543) (lf 140749837197368) (lf 140200551866543) (lf 140200551866543)) (lf 128108608413863) (lf 3457327)) (node (node (lf 8486322021408760414342) (lf 1135039055815114836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 8191183109130111352846) (lf 14564270279) (lf 14564270279)) (lf 16175177933) (lf 3473755)))) (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 14630715482) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 8117288050842128351254) (lf 14698504387) (lf 14698504387)) (lf 1958119)) (node (node (lf 13624270987) (lf 14362386518) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026295952) (lf 1022407285298987028) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133264076869) (lf 140750240481328) (lf 51133264076869) (lf 51133264076869)) (lf 8523817079)) (node (node (lf 118209782145171) (lf 12080283700) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 1022425978070679588) (lf 101717107974297) (lf 101717107974297)) (lf 68725718605909) (lf 17249059068)) (node (node (lf 6375612443) (lf 8486529196882861523002) (lf 6375612443) (lf 6375612443)) (node (lf 14161600707) (lf 127558584090728) (lf 14161600707) (lf 14161600707)) (lf 132506789404901) (lf 3391803))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 16912449656) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 6789194537325686030362) (lf 130306155323533) (lf 130306155323533)) (lf 132506789224625)) (node (node (lf 783705509597364358) (lf 1089656) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 1022407285433204758) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 7969876246530466807864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 66528440295513)) (node (node (lf 10805780631) (lf 139650057355316) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 140752723427366) (lf 105016045559963) (lf 105016045559963)) (lf 17114587351) (lf 3195149)) (node (node (lf 11476967587) (lf 139651667968076) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 140752723689542) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909355) (lf 3342661))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 1022413881831981068) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 6936804522011184791584) (lf 16040845455) (lf 16040845455)) (lf 111830139851395718072385586)) (node (node (lf 11879456909) (lf 102266258800686) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1022408385213284378) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1153029269363392572) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 12550627467) (lf 1135007169977679926) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 104465953480760) (lf 12685107381) (lf 12685107381)) (lf 9003074085041039229124) (lf 3227941)) (node (node (lf 88858040197222780681601030) (lf 15435874388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 140752723886174) (lf 4899528773) (lf 4899528773)) (lf 2056363) (lf 3490133))) (node (node (node (lf 1253509) (lf 12483338298) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 1022407284896333838) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080978823225868432) (lf 8191345250811324891172) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2007157)) (node (node (lf 12013756563) (lf 8855464071760653877294) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1022420480244023328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 1153042465382170712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 14093884496544902529118)) (node (node (lf 10805747853) (lf 112162668904506) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044470) (lf 124807321976892) (lf 139650796044470) (lf 139650796044470)) (lf 9076870067985174806694) (lf 3162419)) (node (node (lf 2751782949) (lf 125358687682646) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 8191345238716696985614) (lf 15638012101) (lf 15638012101)) (lf 1941733) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 8191183113528157863958) (lf 51132727140421) (lf 51132727140421)) (lf 1958063)) (node (node (lf 1155085) (lf 1035945571099918422) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1022420479438716948) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 8560280138883256778800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523800679)) (node (node (lf 963870385950048390) (lf 117659824472116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717040758936) (lf 1044959919126413348) (lf 101717040758936) (lf 101717040758936)) (lf 14832853197) (lf 3162371)) (node (node (lf 1812127759) (lf 1026932871938080844) (lf 1812127759) (lf 1812127759)) (node (lf 46734412128323) (lf 1022425980218163268) (lf 46734412128323) (lf 46734412128323)) (lf 8855486620552901755048) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025445) (lf 1035953266674679908) (lf 12685025445) (lf 12685025445)) (node (lf 8707800064226900869260) (lf 8191183115727181119514) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8892402629997261095088)) (node (node (lf 3288473615) (lf 16912539772) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1022420479572934678) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 8191327247407931654200) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466164280)) (node (node (lf 12416393365) (lf 8855473082258443518004) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1022424879364341808) (lf 105015911211163) (lf 105015911211163)) (lf 811075) (lf 3326221)) (node (node (lf 8338730055520019054755) (lf 1080976068808933452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 140752723771472) (lf 56630687899719) (lf 56630687899719)) (lf 614443) (lf 3293511))) (node (node (node (lf 1368199) (lf 11678031918) (lf 1368199) (lf 1368199)) (node (lf 11142049619144025096206) (lf 1022424876948422668) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1071978770662473870) (lf 8117414157129253093408) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007251)) (node (node (lf 14027202705) (lf 11677630510) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 124807321698330) (lf 1499191) (lf 1499191)) (node (lf 12691760790363645214744) (lf 1153040264479834172) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 14020088513050138345532)) (node (node (lf 120409073868939) (lf 119858981978166) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091067) (lf 1022431476971077688) (lf 16980091067) (lf 16980091067)) (lf 9003074083391570215076) (lf 3162407)) (node (node (lf 96218610196643) (lf 17046683732) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436416069) (lf 140750240186380) (lf 5436416069) (lf 5436416069)) (lf 7584194661) (lf 3178841))) (node (node (node (lf 1646737) (lf 13691314252) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651726) (lf 1022420479036063758) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 6936804525309719674918) (lf 6107619411) (lf 6107619411)) (lf 8121131061)) (node (node (lf 46732801155093) (lf 7527091336166825705524) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 1022431475360464928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 1153049062720471132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304358953183)) (node (node (lf 14832377997) (lf 1080966172667183162) (lf 14832377997) (lf 14832377997)) (node (lf 4094107681) (lf 972880880249536572) (lf 4094107681) (lf 4094107681)) (lf 57731273498665) (lf 3391797)) (node (node (lf 3288670245) (lf 138552827412566) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 855780696156143636) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 139653278580836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551661581) (lf 8191201127926667378710) (lf 59928551661581) (lf 59928551661581)) (lf 13577312605488510992464)) (node (node (lf 1207006482650996740) (lf 14630838362) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12282405043) (lf 1022431474555158548) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 7305757431078695960632) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 5972893719) (lf 8412697181293080428596) (lf 5972893719) (lf 5972893719)) (node (lf 33539064487963) (lf 1022420480646676518) (lf 33539064487963) (lf 33539064487963)) (lf 1826911) (lf 3547567)) (node (node (lf 1318945) (lf 1135019264605585484) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1022439174357893188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 909421) (lf 3408193))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 846773498378748044) (lf 124807724097604) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14027415695) (lf 990896381961666586) (lf 14027415695) (lf 14027415695)) (lf 958547)) (node (node (lf 5435957261) (lf 17046757502) (lf 5435957261) (lf 5435957261)) (node (lf 93091568007182266614972436) (lf 972859989528608790) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 118211661586583) (lf 1153042463234687032) (lf 118211661586583) (lf 118211661586583)) (lf 1024123)) (node (node (lf 14564139161) (lf 8412553067204515938358) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1022438073504071728) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1859779) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 1080981565829988436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858438) (lf 140751984681048) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1941707) (lf 3490125))) (node (node (node (lf 598033) (lf 12080685108) (lf 598033) (lf 598033)) (node (lf 11142328842871013425166) (lf 1022438071088152588) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12396716465226405969936) (lf 1153029267484344352) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2023635)) (node (node (lf 3422724115) (lf 117659421818926) (lf 3422724115) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 1022438072027676698) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564376776) (lf 140750643249220) (lf 14564376776) (lf 14564376776)) (lf 141304224653533)) (node (node (lf 12684894363) (lf 12214796342) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 990893079735795768) (lf 16980091061) (lf 16980091061)) (lf 108203214782563847118798886) (lf 3326247)) (node (node (lf 127005875298467) (lf 1135032458745249876) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 6789122473134578204686) (lf 7047094345) (lf 7047094345)) (lf 7315693645) (lf 3342681))) (node (node (node (lf 7379454317793767374980) (lf 688133) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719377) (lf 1022431474152505358) (lf 3288719377) (lf 3288719377)) (node (lf 14430134467) (lf 1153042462026727462) (lf 14430134467) (lf 14430134467)) (lf 7852564565)) (node (node (lf 12147925139) (lf 8412535051706494795828) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 1044959918857977888) (lf 66524279136309) (lf 66524279136309)) (lf 122610245066907) (lf 141304358756543)) (node (node (lf 14832607381) (lf 119859250413626) (lf 14832607381) (lf 14832607381)) (node (lf 175925887434784) (lf 1044959920737026108) (lf 175925887434784) (lf 175925887434784)) (lf 66528037642341) (lf 3359031)) (node (node (lf 7046832169) (lf 1026938370838528086) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 8117396136133673811988) (lf 6107521091) (lf 6107521091)) (lf 8523735143) (lf 3424615))))) (node (node (node (node (node (lf 90119) (lf 3457387) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 125358956118106) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 1153042460818767892) (lf 1663171) (lf 1663171)) (lf 1974511)) (node (node (lf 10403029131) (lf 126452897726548) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 140752723230734) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 8191201142220318539824) (lf 48933972369429) (lf 48933972369429)) (lf 16443547829)) (node (node (lf 5838921751) (lf 8486340042399976734772) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 1022420480512458788) (lf 8120639513) (lf 8120639513)) (lf 9224371956382669815962) (lf 9408965512754617893054)) (node (node (lf 990895282853150860) (lf 12483231802) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13624713411) (lf 118760007295064) (lf 13624713411) (lf 13624713411)) (lf 66528037642313) (lf 3178809))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 16107110512) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 1153042460952985622) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856721)) (node (node (lf 1679501) (lf 16107217008) (lf 1679501) (lf 1679501)) (node (lf 12282388643) (lf 140752723279892) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1153024871048380472) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943)) (node (node (lf 5972959257) (lf 131953475846196) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 1022435873809694758) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14967070935) (lf 3260681)) (node (node (lf 2886000675) (lf 131955086458956) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1022438074980466758) (lf 125907840311491) (lf 125907840311491)) (lf 909411) (lf 3195205))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 1062952877964951692) (lf 1022405085738827788) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 13624729743) (lf 6789194540624220913696) (lf 13624729743) (lf 13624729743)) (lf 811091)) (node (node (lf 10805715087) (lf 98967723868206) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 140752723296278) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 140750240579644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211)) (node (node (lf 50031738707979) (lf 1026920777310175286) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860085) (lf 846777891659677752) (lf 68723570860085) (lf 68723570860085)) (lf 107598678076773038304280612) (lf 3326231)) (node (node (lf 8412526037914533249156) (lf 1080983764853276756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 140752253116508) (lf 15503909063) (lf 15503909063)) (lf 1859787) (lf 3391829))) (node (node (node (lf 1253511) (lf 98964099989511) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 1022399588314824718) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948557) (lf 8191345248612301635616) (lf 16174948557) (lf 16174948557)) (lf 1859763)) (node (node (lf 10403111059) (lf 11677925422) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1022413883174158368) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564262040) (lf 1153040265016705092) (lf 14564262040) (lf 14564262040)) (lf 9445872513899808129212)) (node (node (lf 12684845197) (lf 1035927977907241014) (lf 12684845197) (lf 12684845197)) (node (lf 140200551833775) (lf 140752723574840) (lf 140200551833775) (lf 140200551833775)) (lf 9076870068535266394310) (lf 3506479)) (node (node (lf 8486322024707362447494) (lf 1144046255204073556) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012103) (lf 855787292823355406) (lf 15638012103) (lf 15638012103)) (lf 1974509) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 138553095848026) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 8117360108436166410262) (lf 14698504331) (lf 14698504331)) (lf 16040911023)) (node (node (lf 11476885643) (lf 14362402902) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1022408384810631188) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 1153029268558086192) (lf 51133264076821) (lf 51133264076821)) (lf 8121147495)) (node (node (lf 819738705199775878) (lf 1026919677798547508) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 833265998702641304) (lf 1022431475628900388) (lf 833265998702641304) (lf 833265998702641304)) (lf 68725718605901) (lf 141304291885296)) (node (node (lf 2214780943) (lf 9372026955618059157562) (lf 2214780943) (lf 2214780943)) (node (lf 14161633475) (lf 17181425763) (lf 14161633475) (lf 14161633475)) (lf 128108608659657) (lf 3440955))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 17046683768) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 855780696558796826) (lf 121509793800333) (lf 121509793800333)) (lf 141303419117745)) (node (node (lf 1187857) (lf 983047) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1022408384944848918) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 8117450199120411656248) (lf 122610110882003) (lf 122610110882003)) (lf 66528440295481)) (node (node (lf 12416393367) (lf 8486529193584326639668) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 1022418282294476848) (lf 103916399648923) (lf 103916399648923)) (lf 139652943790294) (lf 3244301)) (node (node (lf 12013838499) (lf 1026932873280389196) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1022435876628267088) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811083) (lf 3162439))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 61026184060967) (lf 1022418279878557708) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065159878) (lf 855785095008026656) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2023669)) (node (node (lf 14026940557) (lf 112161863598126) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 1022413882771505178) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 8117459208518689669180) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050675347548)) (node (node (lf 14698111115) (lf 117659958689846) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 124807321944120) (lf 12685107381) (lf 12685107381)) (lf 9003074085041039229092) (lf 3260709)) (node (node (lf 88859811084653856798556166) (lf 16107044948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 140753059471464) (lf 5436416071) (lf 5436416071)) (lf 1663147) (lf 3359063))) (node (node (node (lf 1384581) (lf 12482723847) (lf 1384581) (lf 1384581)) (node (lf 105015105872015) (lf 1022408384407977998) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1153049058962374692) (lf 1728595) (lf 1728595)) (lf 8389599349)) (node (node (lf 14161240211) (lf 8855473078959908634670) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 124807321747488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 1153043564893814872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1720444884832141422)) (node (node (lf 12684894357) (lf 8855355991966666555450) (lf 12684894357) (lf 12684894357)) (node (lf 139650796044462) (lf 1022424880169648188) (lf 139650796044462) (lf 139650796044462)) (lf 1908841) (lf 3277107)) (node (node (lf 3288670247) (lf 126458199326806) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1153042460416114702) (lf 14564335817) (lf 14564335817)) (lf 16980484301) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (node (lf 3154468899) (lf 131956697071716) (lf 3154468899) (lf 3154468899)) (node (lf 44535388872717) (lf 855787293360226326) (lf 44535388872717) (lf 44535388872717)) (lf 1974385)) (node (node (lf 1206973497100812292) (lf 14630469637) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959840803) (lf 124807321649172) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632852) (lf 1153042462697816112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800663)) (node (node (lf 1253401) (lf 8412679166894570913844) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 140752723410980) (lf 101716906541208) (lf 101716906541208)) (lf 16980353243) (lf 3293443)) (node (node (lf 6375563287) (lf 1035940071327039564) (lf 6375563287) (lf 6375563287)) (node (lf 55530505150531) (lf 1022431477776384068) (lf 55530505150531) (lf 55530505150531)) (lf 1049465172316979368) (lf 3244349))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 11879620749) (lf 9298194966416557129828) (lf 11879620749) (lf 11879620749)) (node (lf 8707854109071898132620) (lf 1153022670011826202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445818464107209818288)) (node (node (lf 5435957263) (lf 17046683653) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 1022424877619511318) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1153040264211398712) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466033208)) (node (node (lf 14563877013) (lf 1035926878395613236) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 1022425978875985968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811043) (lf 3178773)) (node (node (lf 1351717) (lf 14362001492) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1022438076188426328) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 109412288176133264657432618) (lf 3342663))) (node (node (node (lf 1630343) (lf 11678048302) (lf 1630343) (lf 1630343)) (node (lf 11142328842871013457958) (lf 1022425976460066828) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1712209) (lf 8191201133424225517600) (lf 1712209) (lf 1712209)) (lf 2007219)) (node (node (lf 1204243) (lf 1080959575597416494) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1022424877887946778) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048106303450790821912) (lf 8560280145480326545468) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 114852565098911132447113276)) (node (node (lf 981886983751221386) (lf 125356540198966) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091067) (lf 972878681226281016) (lf 16980091067) (lf 16980091067)) (lf 1892455) (lf 3211559)) (node (node (lf 127005875314855) (lf 1035953265466703956) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286981) (lf 6789077437138304417806) (lf 5973286981) (lf 5973286981)) (lf 8389533805) (lf 3211609))) (node (node (node (lf 1384601) (lf 119852807913477) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 124807321600014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 8560118003799113007142) (lf 6107586627) (lf 6107586627)) (lf 8389566565)) (node (node (lf 10182836929063844724740) (lf 819754093865517108) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 1022435873407041568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610379350227) (lf 141304358953151)) (node (node (lf 14832607393) (lf 102262635135034) (lf 14832607393) (lf 14832607393)) (node (lf 4094042145) (lf 1022435875286089788) (lf 4094042145) (lf 4094042145)) (lf 66528037642343) (lf 3424565)) (node (node (lf 3825541157) (lf 139652339056726) (lf 3825541157) (lf 3825541157)) (node (lf 5167996995) (lf 6936804515414115024916) (lf 5167996995) (lf 5167996995)) (lf 7584211047) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 1433771) (lf 131956831289446) (lf 1433771) (lf 1433771)) (node (lf 100344827939109294114947140) (lf 1153024868766679062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510992432)) (node (node (lf 1155211) (lf 15301640197) (lf 1155211) (lf 1155211)) (node (lf 12550840499) (lf 1022435872601735188) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587159) (lf 7969840217733447778360) (lf 48934106587159) (lf 48934106587159)) (lf 17114783975)) (node (node (lf 2214797333) (lf 8486484157588052852788) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 124807321796646) (lf 32439015923739) (lf 32439015923739)) (lf 69825364451415) (lf 3383707)) (node (node (lf 10805772432) (lf 117661435084876) (lf 10805772432) (lf 10805772432)) (node (lf 97926681079912863791333380) (lf 1044959921273897028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 893027) (lf 3440961))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 1062952877965000868) (lf 1022395190134030348) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14966988999) (lf 140750240301082) (lf 14966988999) (lf 14966988999)) (lf 958515)) (node (node (lf 3288604689) (lf 1035953267547095140) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 1022435872735952918) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 882809993186279484) (lf 135804653068487) (lf 135804653068487)) (lf 1040507)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1022439173015715888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859747) (lf 3293461)) (node (node (lf 12148056227) (lf 117655797940308) (lf 12148056227) (lf 12148056227)) (node (lf 14430052551) (lf 140752723837016) (lf 14430052551) (lf 14430052551)) (lf 1941675) (lf 3211601))) (node (node (node (lf 598041) (lf 12080021511) (lf 598041) (lf 598041)) (node (lf 105015240155307) (lf 1022439170599796748) (lf 105015240155307) (lf 105015240155307)) (node (lf 1513271052884082704) (lf 7969930276531855818784) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 2023603)) (node (node (lf 1812127763) (lf 119858445107246) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 1044959918455324698) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311374549144) (lf 140751448555600) (lf 119311374549144) (lf 119311374549144)) (lf 141304224522429)) (node (node (lf 14832378011) (lf 138550679928886) (lf 14832378011) (lf 14832378011)) (node (lf 2072765) (lf 1022438074040942648) (lf 2072765) (lf 2072765)) (lf 108203214782563297027211302) (lf 3309867)) (node (node (lf 127005875364007) (lf 1080990361923141716) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 8117288046444081840142) (lf 7047159881) (lf 7047159881)) (lf 8389501005) (lf 3359067))) (node (node (node (lf 1006739467) (lf 1089620) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 1022435872199081998) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 855785096081768496) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 12147957909) (lf 8855256909476329340980) (lf 12147957909) (lf 12147957909)) (node (lf 8120639543) (lf 140752723378208) (lf 8120639543) (lf 8120639543)) (lf 9224371956933029675210) (lf 140204310257855)) (node (node (lf 14832607373) (lf 9298140900131284402234) (lf 14832607373) (lf 14832607373)) (node (lf 175925887369248) (lf 140752723607612) (lf 175925887369248) (lf 175925887369248)) (lf 62129454227529) (lf 3408183)) (node (node (lf 7046897705) (lf 1035945570093285462) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 1153022669609173012) (lf 1679563) (lf 1679563)) (lf 7449927727) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 126458467762266) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 6789095455934860443670) (lf 1794251) (lf 1794251)) (lf 16175194287)) (node (node (lf 10403045515) (lf 8926462036) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 1022399588717477908) (lf 16174686377) (lf 16174686377)) (node (lf 51132995624981) (lf 972881984928546864) (lf 51132995624981) (lf 51132995624981)) (lf 138554908639412)) (node (node (lf 84023517546404981246148614) (lf 112162266251316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 124807321780260) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1810525) (lf 141304359002353)) (node (node (lf 2214813719) (lf 138550948364346) (lf 2214813719) (lf 2214813719)) (node (lf 14161584323) (lf 124809066823768) (lf 14161584323) (lf 14161584323)) (lf 66528037642281) (lf 3277113))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 138554572243056) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 6789122479731647971354) (lf 121510062301381) (lf 121510062301381)) (lf 141303419314385)) (node (node (lf 1171471) (lf 16107233392) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1022401787874983958) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 990896383974932536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 5973155865) (lf 12080578612) (lf 5973155865) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 1022438072832983078) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 140202699612375) (lf 3293449)) (node (node (lf 3422871587) (lf 13691191372) (lf 3422871587) (lf 3422871587)) (node (lf 918844288368394372) (lf 1022439174492110918) (lf 918844288368394372) (lf 918844288368394372)) (lf 1007727) (lf 3227973))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 1022407284762116108) (lf 1433647) (lf 1433647)) (node (lf 14966939791) (lf 7231916398394055458848) (lf 14966939791) (lf 14966939791)) (lf 811059)) (node (node (lf 11879456911) (lf 8855247898978539700270) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 1022405086678351898) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 7969876248729490063420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056411)) (node (node (lf 12550627475) (lf 1035927976699134006) (lf 12550627475) (lf 12550627475)) (node (lf 8389107765) (lf 1022420481854636088) (lf 8389107765) (lf 8389107765)) (lf 107598678076771388835266596) (lf 3178789)) (node (node (lf 1368103) (lf 119854821228628) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 140752723869788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859755) (lf 3424597))) (node (node (node (lf 1384583) (lf 12214902838) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 1022401787338113038) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948553) (lf 1153042461624074272) (lf 16174948553) (lf 16174948553)) (lf 1728691)) (node (node (lf 12013723795) (lf 138550143057966) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 828750299010629664) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 8191345268403510935620) (lf 1794139) (lf 1794139)) (lf 9335178535360133824700)) (node (node (lf 14832328845) (lf 9298194941127789690934) (lf 14832328845) (lf 14832328845)) (node (lf 105015844192430) (lf 140749837393976) (lf 105015844192430) (lf 105015844192430)) (lf 9076870068535266394278) (lf 3244337)) (node (node (lf 8486322024707295297670) (lf 138546787582036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 8117414147233648443406) (lf 14027399365) (lf 14027399365)) (lf 16980484325) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 139652607492186) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 6936804516513626652694) (lf 1679437) (lf 1679437)) (lf 2089199)) (node (node (lf 13624369291) (lf 1026938371845161046) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 1022413882368851988) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1153040263674527792) (lf 48933972254741) (lf 48933972254741)) (lf 8121147479)) (node (node (lf 963853893275631750) (lf 98964100251700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717040857256) (lf 1022435873675477028) (lf 101717040857256) (lf 101717040857256)) (lf 68725718556749) (lf 17249059056)) (node (node (lf 6375612439) (lf 963882476215369804) (lf 6375612439) (lf 6375612439)) (node (lf 8338874188302428700867) (lf 17181728958) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1080992019110461640) (lf 3473723))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 11879669925) (lf 139654889193596) (lf 11879669925) (lf 11879669925)) (node (lf 8707854109071898132676) (lf 6936804518712649908250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445818464107210014928)) (node (node (lf 1140973581) (lf 1106040) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 1022413882503069718) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 1153029269094957112) (lf 122610110881991) (lf 122610110881991)) (lf 66527500640313)) (node (node (lf 14563877015) (lf 8855464075059188760628) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 1022420481317765168) (lf 105015911276715) (lf 105015911276715)) (lf 827491) (lf 3260685)) (node (node (lf 11476983971) (lf 8855473095452583051340) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 1022438075651555408) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 811051) (lf 3211591))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 25841409253391) (lf 1022420478901846028) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074081079438) (lf 8191183119025716002848) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2056437)) (node (node (lf 11879587985) (lf 8855355985369596788782) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1022418280818081818) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865737) (lf 8117540273311982485564) (lf 66526426865737) (lf 66526426865737)) (lf 14020088513050675347516)) (node (node (lf 14698373275) (lf 963870383869182006) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 1022424879901212728) (lf 139100906021045) (lf 139100906021045)) (lf 8707908163813707907236) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 983124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 7969786150348663422988) (lf 5973286983) (lf 5973286983)) (lf 9224444023323630321834) (lf 3424599))) (node (node (node (lf 1253521) (lf 12483354682) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651750) (lf 1022413881966198798) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 6789194543922755797030) (lf 5839167571) (lf 5839167571)) (lf 8121131109)) (node (node (lf 7748434236364146507923) (lf 9298239972726016966702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1022424878290599968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 1153049062452035672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1720444884832141406)) (node (node (lf 14832378005) (lf 918836586618650682) (lf 14832378005) (lf 14832378005)) (node (lf 139650796011694) (lf 1022425979681292348) (lf 139650796011694) (lf 139650796011694)) (lf 62129454243941) (lf 3309875)) (node (node (lf 3825541159) (lf 131955757547606) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 855766402504769556) (lf 15638077641) (lf 15638077641)) (lf 2072813) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 3959808043) (lf 15301804132) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 7969840199041750106134) (lf 51132727140365) (lf 51132727140365)) (lf 62129856913489)) (node (node (lf 9887797105876965343236) (lf 14630821978) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 1022424877485293588) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726246480931749908) (lf 855787295641927736) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523800631)) (node (node (lf 1677910037) (lf 963869284357554228) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1022413883576811558) (lf 1531963) (lf 1531963)) (lf 16980353229) (lf 3416479)) (node (node (lf 6375563279) (lf 1080976068271833164) (lf 6375563279) (lf 6375563279)) (node (lf 46734412161093) (lf 1022435875822960708) (lf 46734412161093) (lf 46734412161093)) (lf 1080992019110232232) (lf 3350935))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (node (lf 12685025421) (lf 1080989262948466788) (lf 12685025421) (lf 12685025421)) (node (lf 8707854107422429315212) (lf 855787293628661786) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974965)) (node (node (lf 2214731789) (lf 17046741118) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 1022425977131155478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631495) (lf 8191345261806441168952) (lf 122609976631495) (lf 122609976631495)) (lf 113643491687329514818043960)) (node (node (lf 12416458905) (lf 1080962874669400116) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1022431476434206768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1876195) (lf 3195157)) (node (node (lf 10773132748219717271556) (lf 1026938369496236116) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027736542807803314182) (lf 1022439175700070488) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1958125) (lf 3375437))) (node (node (node (lf 204817) (lf 98965106884660) (lf 204817) (lf 204817)) (node (lf 91277957880799342247591950) (lf 1022431474018287628) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1513271052884082760) (lf 990896382364319776) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2056439)) (node (node (lf 1543675923) (lf 95665565368366) (lf 1543675923) (lf 1543675923)) (node (lf 11437512781245968695334) (lf 1022431474957811738) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12691900403601495359512) (lf 1153042463503122492) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304224719069)) (node (node (lf 10805797013) (lf 126456051843126) (lf 10805797013) (lf 10805797013)) (node (lf 1548469) (lf 1022435875017654328) (lf 1548469) (lf 1548469)) (lf 57731273252903) (lf 3227943)) (node (node (lf 100617059360931) (lf 1080989262411497556) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028805) (lf 8117243010447808053262) (lf 7047028805) (lf 7047028805)) (lf 7584194637) (lf 3227993))) (node (node (node (lf 1646745) (lf 119855693643860) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 1022424877082640398) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 8117414160427787976742) (lf 6107586579) (lf 6107586579)) (lf 8389566549)) (node (node (lf 10182981044251920580612) (lf 8043600170231632674868) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 1022438072430329888) (lf 1515577) (lf 1515577)) (lf 122610379350171) (lf 141304358887647)) (node (node (lf 12684796045) (lf 117660227125306) (lf 12684796045) (lf 12684796045)) (node (lf 3825606689) (lf 990895278759051324) (lf 3825606689) (lf 3825606689)) (lf 62129454243913) (lf 3473717)) (node (node (lf 7046766629) (lf 8486529212276024311894) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 7231952420594004721684) (lf 6107537483) (lf 6107537483)) (lf 8523751535) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 15436021862) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 140750240268310) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13577312605488510795824)) (node (node (lf 13758472331) (lf 15301640199) (lf 13758472331) (lf 13758472331)) (node (lf 12148170915) (lf 1022438071625023508) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 8117414170323392626744) (lf 52232775721031) (lf 52232775721031)) (lf 17114783959)) (node (node (lf 3825410069) (lf 8855419039062914973748) (lf 3825410069) (lf 3825410069)) (node (lf 11585104750433446281258) (lf 1022424878693253158) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 6376087639) (lf 3178761)) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 140752723673156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1007725) (lf 3506497))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 1062946280492531852) (lf 1022398488668962828) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14027382927) (lf 7969876230037792391194) (lf 14027382927) (lf 14027382927)) (lf 974947)) (node (node (lf 5436088337) (lf 1035953267681312868) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 1022438071759241238) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 972881985733853244) (lf 122609976533143) (lf 122609976533143)) (lf 1007707)) (node (node (lf 3959644171) (lf 8486421108292781178934) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 1044959919931719728) (lf 1548349) (lf 1548349)) (lf 1876069) (lf 3326229)) (node (node (lf 15369281699) (lf 14630469716) (lf 15369281699) (lf 15369281699)) (node (lf 14430036163) (lf 140754334449752) (lf 14430036163) (lf 14430036163)) (lf 1958115) (lf 3244369))) (node (node (node (lf 598057) (lf 12080701492) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 1044959917515800588) (lf 97318524510351) (lf 97318524510351)) (node (lf 1513271052884049936) (lf 8560226086891635212320) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2056419)) (node (node (lf 5570256915) (lf 125356003328046) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091751) (lf 140752723329050) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564376728) (lf 999917877283504216) (lf 14564376728) (lf 14564376728)) (lf 9445872513900345131228)) (node (node (lf 10403094669) (lf 139650191573046) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309487) (lf 990893081346408504) (lf 105015911309487) (lf 105015911309487)) (lf 131407277777095) (lf 3359023)) (node (node (lf 6715398561535624495238) (lf 126451891093588) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 6936804512115580141582) (lf 13490512069) (lf 13490512069)) (lf 16175177957) (lf 3391835))) (node (node (node (lf 1812045835) (lf 688135) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 1022438071222370318) (lf 7583703057) (lf 7583703057)) (node (lf 14698569923) (lf 8117396151526836600880) (lf 14698569923) (lf 14698569923)) (lf 7852433461)) (node (node (lf 810731505810817156) (lf 9297978767246163886132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136281) (lf 1022408385884373028) (lf 66524279136281) (lf 66524279136281)) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (node (lf 846764701211852940) (lf 125356808634426) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 175925618933792) (lf 140754334220348) (lf 175925618933792) (lf 175925618933792)) (lf 62129454227497) (lf 3424567)) (node (node (lf 11342766245) (lf 1080981566367072342) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 7231970434992514236436) (lf 13758980291) (lf 13758980291)) (lf 8523735087) (lf 3309929))))) (node (node (node (node (node (lf 286727) (lf 3375473) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 131956025983066) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 6789122477532624715798) (lf 1663115) (lf 1663115)) (lf 17114718439)) (node (node (lf 11476787339) (lf 9060679764) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 1022405086275698708) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 990896383438061616) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 118207768879251) (lf 981883680853753908) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974313) (lf 1022424878559035428) (lf 101717107974313) (lf 101717107974313)) (lf 51133398294605) (lf 141304291885296)) (node (node (lf 2214813711) (lf 139650460008506) (lf 2214813711) (lf 2214813711)) (node (lf 13624729795) (lf 124809469476958) (lf 13624729795) (lf 13624729795)) (lf 108807751488355205353373736) (lf 3359035))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 139654083887216) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 855771900465643546) (lf 121510062301325) (lf 121510062301325)) (lf 141303419314353)) (node (node (lf 11745239183) (lf 983045) (lf 11745239183) (lf 11745239183)) (node (lf 12550824099) (lf 1022405086409916438) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 140750240546872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144050110474928310)) (node (node (lf 10268893333) (lf 138550545711156) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 1044959919260631078) (lf 105016045559979) (lf 105016045559979)) (lf 17114587355) (lf 3326217)) (node (node (lf 11208532131) (lf 138552156323916) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1044959921408114758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909387) (lf 3260741))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 26941189349415) (lf 1022408384273760268) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966907023) (lf 8191147090228696973344) (lf 14966907023) (lf 14966907023)) (lf 679987)) (node (node (lf 14026940559) (lf 100067235512366) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 1022407285701640218) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 8117450201319434911804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 14698111123) (lf 100063611879478) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064114740) (lf 846777893270290488) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 128108474179749) (lf 3195173)) (node (node (lf 56628540203047) (lf 15301640276) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1044959923018727518) (lf 1646665) (lf 1646665)) (lf 2056395) (lf 3473749))) (node (node (node (lf 1646727) (lf 12214919222) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 1022405085873045518) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 1153049058693939232) (lf 16174948497) (lf 16174948497)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 139649654702126) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1022418281220735008) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 1153042464039993412) (lf 52233044189211) (lf 52233044189211)) (lf 2089087)) (node (node (lf 14832607387) (lf 9298239977124063477814) (lf 14832607387) (lf 14832607387)) (node (lf 1144019321196298414) (lf 140754334187576) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 9076843046387410583718) (lf 3309873)) (node (node (lf 1384489) (lf 119861129461846) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 140750240202766) (lf 14564270277) (lf 14564270277)) (lf 15906676941) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 1026940569861783642) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 855785094336938006) (lf 44535388921869) (lf 44535388921869)) (lf 17114718383)) (node (node (lf 7453250302387237781643) (lf 1035945570965700694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1022418280415428628) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 8191345257408394657840) (lf 51132995510293) (lf 51132995510293)) (lf 8121147447)) (node (node (lf 963870386017198214) (lf 8043744285419708792884) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717040857240) (lf 1022438072698765348) (lf 101717040857240) (lf 101717040857240)) (lf 139103053766861) (lf 17249042672)) (node (node (lf 6375612431) (lf 13690896460) (lf 6375612431) (lf 6375612431)) (node (lf 1613893) (lf 17181925566) (lf 1613893) (lf 1613893)) (lf 1080992019110461608) (lf 3506491))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 11879669901) (lf 8855473108646722584676) (lf 11879669901) (lf 11879669901)) (node (lf 8117504253868195217548) (lf 855785094605373466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445818464107210014896)) (node (node (lf 2214731791) (lf 16912523388) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 1022418280549646358) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 8117540271112959230008) (lf 135804653084887) (lf 135804653084887)) (lf 13872496543863466164312)) (node (node (lf 10805780629) (lf 1026919679140855860) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 124807321878576) (lf 105015911276699) (lf 105015911276699)) (lf 843875) (lf 3293453)) (node (node (lf 12013854883) (lf 1035940072535146572) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1044959922079203408) (lf 1630279) (lf 1630279)) (lf 1007659) (lf 3260743))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 61026049777679) (lf 124807321583628) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065159822) (lf 855787294031314976) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2007267)) (node (node (lf 14027071633) (lf 918829989548884014) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 1022420479841370138) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865689) (lf 8191327249606954909756) (lf 66526426865689) (lf 66526426865689)) (lf 14020088513050675216444)) (node (node (lf 120409073868947) (lf 9298122883533751631926) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548475) (lf 1022425979412856888) (lf 1548475) (lf 1548475)) (lf 9003056068993060733092) (lf 3326245)) (node (node (lf 88859811120685952419553286) (lf 16912449620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 6936804511016068513804) (lf 7047028807) (lf 7047028807)) (lf 1941613) (lf 3490135))) (node (node (node (lf 1384593) (lf 13691297868) (lf 1384593) (lf 1384593)) (node (lf 8781442908838841073806) (lf 1022418280012775438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 8560081975002093977638) (lf 6107603027) (lf 6107603027)) (lf 8121131093)) (node (node (lf 1220629) (lf 6863008549512073887796) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1022425977802244128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 8560289170271767347292) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1720444884832075870)) (node (node (lf 12684894349) (lf 12482936890) (lf 12684894349) (lf 12684894349)) (node (lf 4094107697) (lf 1022431477239513148) (lf 4094107697) (lf 4094107697)) (lf 66527500755045) (lf 3375413)) (node (node (lf 7046766631) (lf 14362280022) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 855771900062990356) (lf 15638143177) (lf 15638143177)) (lf 1941709) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 138553766936676) (lf 3154468875) (lf 3154468875)) (node (lf 51132458639373) (lf 8117414151631694954518) (lf 51132458639373) (lf 51132458639373)) (lf 62129454063665)) (node (node (lf 1207006482449645572) (lf 14630469639) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 92484965266054652776169490) (lf 1022425976996937748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400518164) (lf 7231970454783723536440) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986798647)) (node (node (lf 2214797335) (lf 119858847760436) (lf 2214797335) (lf 2214797335)) (node (lf 33539064487979) (lf 1022418281623388198) (lf 33539064487979) (lf 33539064487979)) (lf 138553297944780) (lf 3514795)) (node (node (lf 6375530511) (lf 112158239785036) (lf 6375530511) (lf 6375530511)) (node (lf 55531042086981) (lf 1022438074846249028) (lf 55531042086981) (lf 55531042086981)) (lf 1080992018976014504) (lf 3375425))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (node (lf 12684927117) (lf 9298240003512342544486) (lf 12684927117) (lf 12684927117)) (node (lf 8707854109071898083468) (lf 972881983452151834) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958563)) (node (node (lf 3288473613) (lf 17046683655) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 1022431474689376278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 8560280143281303289912) (lf 122609976631447) (lf 122609976631447)) (lf 13872496542763149099064)) (node (node (lf 14563942553) (lf 102266795671606) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1022435874480783408) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892579) (lf 3227925)) (node (node (lf 10773348921001831055364) (lf 1035945568885194836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821732469624815622) (lf 1044959922616074328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941731) (lf 3457357))) (node (node (node (lf 335889) (lf 12080021509) (lf 335889) (lf 335889)) (node (lf 11142328842871013457934) (lf 1022435872064864268) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1513254010118275088) (lf 140750240350240) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2023651)) (node (node (lf 1812111379) (lf 1135002771931168814) (lf 1812111379) (lf 1812111379)) (node (lf 11437512781245968695318) (lf 1022435873004388378) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12691900403601361141784) (lf 1153049060572987452) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 141304224719037)) (node (node (lf 10805797005) (lf 131953610063926) (lf 10805797005) (lf 10805797005)) (node (lf 16980091061) (lf 972878682836893752) (lf 16980091061) (lf 16980091061)) (lf 108203214782563847118798918) (lf 3309863)) (node (node (lf 127005338427555) (lf 125352379449428) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 6789095451536813932558) (lf 5973352521) (lf 5973352521)) (lf 8389501029) (lf 3277145))) (node (node (node (lf 1646761) (lf 119855827861588) (lf 1646761) (lf 1646761)) (node (lf 3288719401) (lf 1022425976594284558) (lf 3288719401) (lf 3288719401)) (node (lf 14698602707) (lf 140750240399398) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 10182981059645284720644) (lf 100067638165556) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 1022439171941974048) (lf 3825655861) (lf 3825655861)) (lf 121510733373595) (lf 141304358887615)) (node (node (lf 14832279693) (lf 9371909862027747311674) (lf 14832279693) (lf 14832279693)) (node (lf 175925887434800) (lf 1022438074309378108) (lf 175925887434800) (lf 175925887434800)) (lf 66527500754985) (lf 3522869)) (node (node (lf 3825606697) (lf 8855464093750886432854) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 7969822183543728963604) (lf 5167996939) (lf 5167996939)) (lf 7584210991) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 1532075) (lf 138553901154406) (lf 1532075) (lf 1532075)) (node (lf 100344827939107644646129676) (lf 1153040261929697302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192074449)) (node (node (lf 1187981) (lf 15301927012) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 1022439171136667668) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 8191201146618365050936) (lf 52232775720983) (lf 52232775720983)) (lf 17114783927)) (node (node (lf 5972893717) (lf 125356405981236) (lf 5972893717) (lf 5972893717)) (node (lf 11585104750433446281242) (lf 1022425978204897318) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 8523604059) (lf 3211529)) (node (node (lf 2885984291) (lf 125358016593996) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 1022431477910601798) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 893003) (lf 3522881))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 1062952877965000844) (lf 1022399588180606988) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14966988943) (lf 1153040262198132762) (lf 14966988943) (lf 14966988943)) (lf 974931)) (node (node (lf 5436219409) (lf 1080989263955099748) (lf 5436219409) (lf 5436219409)) (node (lf 134702859493557) (lf 1022439171270885398) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 990896384243367996) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 6107389979) (lf 981884780365381686) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 140752723509296) (lf 4094124085) (lf 4094124085)) (lf 57731139018789) (lf 3162391)) (node (node (lf 12148088997) (lf 1026940568519524436) (lf 12148088997) (lf 12148088997)) (node (lf 15503777987) (lf 1022439175968505948) (lf 15503777987) (lf 15503777987)) (lf 1958091) (lf 3342673))) (node (node (node (lf 79791760605869320014184452) (lf 1026919677798285319) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 140752723214348) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226405969936) (lf 8560262115688654241824) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056403)) (node (node (lf 10134659219) (lf 126455514972206) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1022407286104293408) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374549144) (lf 140751985426520) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513900345131196)) (node (node (lf 12684845205) (lf 8486529194683838267446) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866551) (lf 1044959920468590648) (lf 140200551866551) (lf 140200551866551)) (lf 135805324288199) (lf 3440943)) (node (node (lf 8486285992611741450374) (lf 131949449314388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 855785093800067086) (lf 14027399367) (lf 14027399367)) (lf 16980517101) (lf 3440987))) (node (node (node (lf 2885902347) (lf 1106004) (lf 2885902347) (lf 2885902347)) (node (lf 11216124826914795094032) (lf 1022439170734014478) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 8191183127821809025072) (lf 14698569875) (lf 14698569875)) (lf 16980549861)) (node (node (lf 1237015) (lf 9371765743541136310324) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 1022413883442593828) (lf 8120639541) (lf 8120639541)) (lf 9224371956933029609626) (lf 9445881521099734106302)) (node (node (lf 990895282853200020) (lf 126456320278586) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4765294659) (lf 124807724646468) (lf 4765294659) (lf 4765294659)) (lf 66527500738633) (lf 3473719)) (node (node (lf 11879653543) (lf 1144031961552978006) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 999903580813770772) (lf 14698520779) (lf 14698520779)) (lf 16175194343) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p30051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bae3668d630dd538ee420871906ed36a635c8da90d9938e614782b49c6f00ec01f8283043608f271ac28d05ee0b5240cc82908d62062693cd270c911d76422875c9c6707a45934e219c42017a718c05f1c420262717c6010dfd38b62ff85649c5734943cb47f1901e1fc2714c6c30d8e098c1b545578bf2155a390c8210e42017a22ec45d1c13382402f4e0b80be382c0da4e278fde20a441d4e2584be077a39fc8310e7d384e09a8e12902f20e440b86489c471234391c72300bd1cd641987349c431ca438f4e1f937a14344ce4e1d8a1614244c74e1b9416269c28389ce91fb0a3c14888fc9c330b5c424877d90521df270bc82910332064324477190721dc23eac8210fa938563dd872990661ca2709c0cd00f1384606780789c1f0e3c2484e0d80be06dc705c7470e3d1c8e39180f5100a1ce26aec05f1aba1f5a704c72110421ef23a4c8210e91381e06380789c0b05ec11e4cff99fe0dda701c13900f13806141860504e137fe68186750b3e1b2a6fec3211bda13c26fdc2f305d6038c095810c9bf31b1430684050e06196427d4df79bba14042e6847f08fa37d61108df3843a00c2683c34f1a0d37c615482a70801367e361860f1b3d37be35e8291027e345c2758ded8f221e843f24deb8d7e33ea6f4c0cd0335200e40186fe8f9b20a43e64de78a3e1bba6f2c0d100f1210e3d087908ff71dfc3c3c80f0ff51bae42187870d761bac320831c9bc7349441a4d6d8d7e35b2699c6bf027e340418f85b11a65378636386df0ca60cca6efc6910bf21ba26eec5c30cc214026edc4050b99361e6d98d869bb3082c1894dd7897a0bca6eac56b0c59374e3638cf7067233e415382a91b2137462ef870c9b9f357402f4cf78d8e172c114822b19ed373623884a69b9715842c948038cb60cca2d9c8030b65372630086fc9b5b178c2028dac9b8f1a7437e48378d721a4c37647158e2a20da6bdc6bd07ea176c6bd4dc5844a17326e1c6c7044a0d8430787030cb60cea38dc6bd1b661c6c6c34dc18d8e08941b0860f0666196c38147db8bde1f6a6dfc21f069e1f6e051823e8e371f6c374871b0c6a20d43654dbd908a1f6a6c3c6bd09da13ac2d38d869b770d7c18641518d8e08ac0a883389b730f0c2574d1b8d8e346a6dbc4030b9936d63018d509b671ae442188470e361c5441a87dd09da13ac2cf86390d951376071811089b3136403a84dc9b631f6c38d88070c3936be35d86950dd536b630185cc8807101c20180309b571aec3658da99aea36926d3c3c30d4215a4228844b04d6031c0544da58d761a442fc86ea8ab714bc2ad4da387f635fa486c6751219368638286fe9b3f0d8437f4d9d86c61bfa6cdc20303fa152a6ccc5350b99365e29b853b03bd1ffe38d87ff0b6536562d98835108a1ffa3f1c5e31aae08ec14181de8e2f1c5c3f14d9390721f726c8c40b1b21053e046814f1b231024018440188020ff40184d8f8dd2348669087dc9b1b199c6c5c08d071603ac0184d8986a217b411d47f98ff221226c3c63f0dd1361629c853b00611bbe35d86ee8f6f203c3db4d838c36360641b8839101135fe2f78d509afb11bc28384e89af7211c38a87dd10861c6c41a850b0d9618e42744d798bea079635d86ea835f06bc15081e49aef14d42f48d509aeb358c42147f990521fe26b9c21504a50c3e18785b29ae316cc3f0880f100535be05182409adb0a4418e4d6b842a0a441924d69825a042a374c6bb0dd1359e10a827b04a535963ed8d63908a20d23b0c80f0ec1358606f80fc9abf017c3c28d5d900a1c8a185c03f03fa069c0e142cf85be0c2a162c2c50ca60b3a6adc2e1062133ce23b84fc98bf0a6c1994c5d85320bb2257c6a319e512ae25584af0ccd316e62e8c5f07b2316a62ec3db07ae31726acc03d026201e26abc1ff03fa08ea6aac4411aa60f1421d83810859354e1ee83df08593546363821f0b99353e3048d4d87f617326a5c051040201e26a4c3650c1e0da26a3c21b0bde35161ff85cc897712ec25a86669a871b1c1b44d418a6e1b0c34d86669a7f05540ac82cc9a7b05a40b782cc9a770fb431285948e8f20cc3a34d39826a066a69bc05103fe078a000c00f0006000402f83b30e3a1eae41887aa9a6b1ae43c3878f0e361c5c41a87e309d613b431c859f0da534ce32384ee9a63087c1208165067134be36085e50cfe1b7a696cd290da634ae41a871b0f0e205418e85ad0c9134a62cd85a10c920c74693c81910521e2a692c8450f0d348e35d82910d2a0c9468a86ea9a431c544234cf599ea140a68fc2f706f1347614d82cc8a9314d42a44d1b866a0cdc32985bb0dc9346636283ff0a011e7e36085eb07fe1b9432885008e331c643cf4d17827e0c92688c6c508ee148c20284fa9a1b1b1423b8523080a140a3c4c6bb1a221c6c41a8d0d0f121c5442386ed0dde18d42cc86cc9a1b0c7c31d8d0c9a2b211c689c8390f11344635d878710860c7c32086ec9a1f0a3c18e4d0d864216843664d0b87d21652684c6bb0fb61f7438d8715106a211c36585990dd1341e10f833690030a841b6430f90722002186c30f00e60c32682c67105fe1aca681c6bd08de14242744d018d7a04fc1904cff8f2e33f6422884299f71a543764cf98a02199419c4cf78a0233d623e847f006133ce29b860b03b615a22c7c69f0e0516362c680770b1d) (q (ReplayFast.packedGroup 6 0xb22734c34f1cd13b06094810a9d7f07042f485509d7b167c3654ebb829a374a75cc3ff1d1d3ade0a68eaa9d6b17b4759c35b0dc93ac63f3878a9d5f11b42484ead843e0cca755c3ff0a221402754c29b0ccd3a9e19c822506d9382670484589d4b211c38a86ca9d47175c33986ca9d4314543724e9f843e317a74ec1bb04753a6e74587ec9d3311bc6844e978786112a74ac69b0c0e1bf2749c36919bd3a462b585629d1f17bc05184329d171c5c42686ec9a1319d428488331a1213a44238e8a9d1b208c67e86ec9d17169c3744e85837a00c26cdc5630ace16d43058d9b1d0a0772744cd750d993a1e3e4883e9d0b069c2a54e838d9a378c18f4e8183162faa3e7c7cf0ed537de3368471099637da73fc6070d360f841f785629cfb080c0ee4e7b87321e5402f4e798bca19fc36e4e778f96208a73ac2f5058d39ce38b876a9bef0e5c6fb4e71810a02a2737c715104939b609c84e29cd719b42b786b09cd3087c19c4e67841e1652732c7e70fbd398e1a583389cc31c7c3ab81c89cbf08941994e5b9cb613b23c8c7910fb935f62ec8d7c9bef141c6fb87ec9cbb07041634e5b9aca1b4a419cd930e2a20ca72cc67f0a91395e3078dc69cab086c2e64e5389221f243f94e4f8bb61b2a723c5db0a1638946b286ca9c6314542f586e29c4b11c42858e1387ea13a26ffc69d0a52358a6fec3a9086137ee10685909bef12446d3c7c50fbd3686071810a9b3b19e46bec3970a8135be10685949ac7183437e4d5587020f12126c24d0b6534c638887129a5b132c35747ed87ea1fb2694c6091b4d345e0258e4e9a1f00cc7184cfb8d8a37da67cc6bf1bf933d63638d30908b1ae46964089809a022241cce471bf520ce35c8dfe8fc701443f148318d8a33d2414c59d1a51200e3618802904f014c6aa48218d8e33e240fc6bf1a2d20763618d6290371b0c6ce48158d7e343a2abc52f0aad203e0288e24901b082c70942cf82560b3a402c5ef1add1ff63618da08feb1aec67d47ed8d7a35f2190c6bf06411506296854081e700d407941b7806e06da0dcc037037106d601b81b4873700e41cd439980720e621cec0390739025e0198096812700cc04940958066025204cc033013104160238104839701240e541cd809207320e4c049039103de01a80f6873f00e41cf41cf8092073a07ac03501e90ed602583b4876f012c1db43b380960eca1dcc04b07711bb635d86ec8ab314bc2ac47c390721f0a3f4c8390fd91d6e422875a8f9721143fa47af908a1f2a3bcc8450ef11e9e40287a68e9720143a5472d900a1cb23d2c8050f5d1e8641087a48eab20843aa473790421cda3c0c7a10f011dde3d087768f9f1fa43e747c98fd21f223dcc7e90f7116ce40785b28fdf203c40647e79052209a3b9c8290ee51f1641487c48f5320a43f747958f2a1ea23ecc7950fb11efe3ca87be8f671e543d947258fce1c9210cc7e704311e8e3f387fc8ecf1f9c3b347578fce1d5a3a6c7e70e991db641987a28e4f20c4393471190621c423a8c8310ea1192640f86488ed720743244769903619223adc8150c910a5e3b582968e4f1da414b47258eda0a5a10cc75b0431017e393805e8e3f1c9402f471d8e3e017a389c71d00bd005e38980169ca30e5c2ec8679083e024412081b30a891e463c887a1109e1ba23eec51f027e0c7c32386bb064216c432085a90dd2211c41c87dd09e10c7635f831c864b1afc192431f8d7e0c7a191c6bf06451b2e35c86ca8da71ae436946d18d721b42276c6bd09d913c635e84f089d31af427444eb8d7a13aa277c6bd09dd150e29685428a8b14b42a24d69809e35a2717c6c31c5d38b629b8e2c9c93118c7244e458bc239126dfc5ef1b7d341e3638d069c03086c7004dc98d8637226fcc5271bf1371e3618dc6835f01440d74d9b8a6a366a6b0c03d1ac1362610f8d8889bb013c26e4cf38d8a33ca62fc6c718bd34ee1078d3a83bb01440ee41df80a2077a0f0c05103c10f1602983c48e031b0c38046ff8d861bfa37ec6c30df91c0e36187028b1f1b0c2c741e380a2078a27fc6c509fd13f636284fc86771b1c19d45038d8a140a27dc6c509f5140636285008f3f143c3cf46e18d821b820d8c53b03610e3629c838c8ad314dc2b4410d809e0432088c04f0221043e027810e8153013405440fd807a03f2085c04f0215152e29a854a8a9f14d42a745678a6e159a2b2c5370ac9158e29b8562838700fc0e143a780820e9a1d2c04107490eae02083aa875301041d443ad80820eb2199c6c706650cd63638334866f1b1c19b43398d8e0ce22a6c5350a99154629a85508dcb1b0437246e38d821b8a36fc6c10dbd1b7636086dc92f71ae44bd4021807e008271bc5e31c6d37763628ddc9b2f01446cb47118e22005a727c0bf07961172044c0a9010e02242e64e4d80be03cc39a871e87130f1429c83890ccd392e33380ed011d08ae2e2822b0452199c665c47908f600c2047c5c50b86023c6c24c759996155463a4cef809a0144137497b8d7a1afc4bd4ce58a3e282a63bcbe7049231da634ccef18d214fc6724e498c060fec227402180ca00840e14e47809e01441794e458c06118c3194e438a5e17ec34b8e429c8308547204e43838e1562720c5fd0dd71ae43754e3f8ce6175c366c6b90d9938f610a8d6c8d9f1ae43674d0f842a343a6b1c35f1c5d) (ReplayFast.packedGroup 6 0x19fc76685cd045609a41b545578aa6083c1f185930d4e0b7c17083af0ad6155c1fd84bb089e14d44f182f5140225dc2e682691e6d25de2a986c70cbe130c6aa89ff12ee10b4335868b068214143588e6f0d9d3cde77e836a9e6b332c2614efd810e172416d82e100a6278c054806d01820c4c218868304563552500c3af0aae014c50084c30cbe173404387f9843a332a2abc6911b4a1fe42ab46a787f612ec227853500a6278c18683110d0601b409586a71dfa196c33284c29dfb3bf432a85cd1e6309a40444efd8986197c2e6826904560d9a353c30d0d063554353855105763b3438444bb8a6a0fec37c87090d8219fc2e68d5b061a12ec6aa86a70aa20aec76644bb89760cb41b44d5b8d820b8416d84bb1d9906a62a984630bc20fec4f186030c4e082c77e807100da031406483111ab6113c21882db0df235541c087091daa1b040d483a89dfb189c2a985e108c6180c7988efc9e67085412b4f3187f61b0c37c86f3089e3ba61318ee91aaa10c4794c081015135561ee8d549dd3082c02983fb13c60ef41dd80790256130c32886650cc206a47748dfc9dfb3bf478fc28306d93c0e2e6825b1aa20d9a77ec7090416014c23185e107f6278c77e830900f214546a94f01833a06d277ec2db05c21c242a9820b08c617841fd831300ea3b341de8ed50a2a3b7a77cca8b14c22a5454c8049016600e47044ee9845e17320d4c0530a6a152c25d85cd0cce06a4227808719953b7e1fd8433046a1b9276ac6d50cfe0ea42164ecd8d82014c1c48d550daa10b24f1c041007610c24b8c2dd04be3b320d7c50512e206bc2898511144a289c4e589a30cea176c3658efb106a1a5467e89571e32278c4704ed3843e385463b4337843e0cda70ac6530671234e15088d29bdf18240ec8568843318242e640178432005a6cec681069a0a6c36f85bb067125c629381af835e281a4b5c2a1146d23ae30686fe89cb0a841af8f290dfd06be28281af09ca14546ce88eb12d625c26cec4e51e3e1f9442187df0f8a1f843f881af0a2a13942828e151b3a1b6436a89811b0e272c4d18923144611bc3378def12ae0a6476982cd01de12541c783970aa2284a769c1b30382284c748c5d91e0d37be35e868f1bdd38561ad81ae9b3b1f9442189810bda1b7c34089231b0f0a3c19f831e932b01b414448d386ba089419d48cd87ea107a272c8d3035e1394282852b0a2a0d4c46689950e1a3c9a4cac8eb0276194c73448eb89da13ac1fa846f132923363868717109a1f843f883530a2a34bc51387f50dde377c37689570b3217c42fe868713c6233474888ea9a6b1a2437649f782760ce2474c1030d323cba401c3611005234e22481af0a0a234c28a85291da613a41fa89a291a7255c3ef87cd0a523b4c77489f713d9233647488d31b3a233263bc5ed06a21b7a4f1c2a106ba3bf24c5c13f1a6923b60e28258918b02e422f8e15012906be0d78a2488930a841af8a36835f23b428281af131606bc47685051e3e3b520d7c8ed035e0a8422488c5137304ec73448c58a0a13ac2378d8713c511260d782a106be112409d833b0b821c3c37f444991da141476a41af89ca14144ab8f0313721a5438587f51dbe213c09d87191df2170422486110c120db419b833b17ce0cf414d81af030e0dec63b8d1f11893be62728f010a2d23b627285050e2e23b43878ef89e5f0bdc14682d69dfb089477e8e5e946f087c1a7833291db2134373852b1e5a377c3fa86ef146e255c2fe88ec9e5b213441f86ef0dda166431a86ca9a6b0d0469a46ff8d3e0d7c37f4f298b820cea77cca271e523c7c77c881b144a1f94421898111c20d04795c2151a013be64ab8a250a0a26041a08ef89e5313947788f0314493c9e2f686de9e4b0a843334f1d8fca1c5c421884d1e3925ae23787ed12d613aa791c6090d420f0c2b14f21851a385a4c5c98b1b0e3c7e09f89809317262c4f1813f1e153c7637786ed0b5219041924d0988de1a246844f1b8686205278cc5fd0ddd23b61e184af11d93c5e34086de90371a7c307881a9e2b1a2c70b4f13842a207a788c21b047d09c610d82709e1f1a0c3334f0d816a02624b5c13f12d53b5676a84ea9de30d7c150869f1de21bfa785c46f09d53c2630783610e053c1e1cb85449e0b07041664f039372289a62fc34b18bd2fbe0b0815b17dd3b861a58ee093733c0c4dc4d1f868a347a781c13b0a2e1834780c3fb1dff0d3c10f85ef1aa2198c19c4efd82ce0cea4dcc9b912ad3bb617d86b29373141428b85291da618341fd84eb0fbe1c5c3e6883f13721a644fbc9cb1dda288a4dcc9b90cea1b2c2eb8d7713ed39763418e5c9df71b2c6bacd750dd93a461e18e909df30a4469a4ef784560ce274bc6091d2d3bd62f386830a913bce2d584e89de3170419d816706653bbe040803092e304fc4b84eed8206132c2534eeb89961242774c6990d1e27f2773c12702153b960e0854a9dc71a5c0e38e430ff71fec16a4ee185360cd276fcdb30dd93b762b585649db71f9c3594def827e0a446f74ed984ea36fa76bc07700e6138a6e6c1031b9937be6f784eb0b5a39ca76ac5291da711c423789b89da30a4418f4d359a6a0c7a767c7770c913b3610081e29007183c11288029b1b1bdc3798d8d1aa13b2e09b84e300e2066a764c5b109e13b1e09a83109d8b07044024ec38536))) (q (q (ReplayFast.packedGroup 6 0x8fc0dd822100613d4e3f7861a9d8b087c7624f5199fa1ba279ac67706861b32772c1b30475041e2f48ee4804b00ac01281071e693d3e15881b49e9b039c07286669e970fec3088f388f2b182c13644379e961c4a217c4370b7210ba3acc2a704520ce21dcc3c906fe03d43ca8398839715540e583b90f661d626a6c3a9074a179c6a64f4b8ea2072412280a89e9300cc05c8712886716ec2e584328c3f0fb423486230c3e17327a3c6830aa13d163d987429e8703bc158848d0596242a3b3c71f0ece09fa2bac049006e06742ba81cb0ea21d14389857b036d3d0606884689e7f109c234499580e6265279ec60d0b993cee09b819a9d73144475c4f398bde3952781c07503351e563ca873c93f715b44fd4efd9a4a1e5c1bc4575806e15d42b68e0c88bb174c22e4ef9879e1c8277bc077051134c62e98677042f0d14366421387b2185c12982590426085c0598d309dd31a8c30581db0ac93b7e2dc85cb047510a62f684218d021b92178c42108521732174c2f10cb60ba276ac11f01aa12840824ecd87f610ca714c5ef0869382607486668ecb035407a473b8e6e1d92397c1ab038501762a3859680b7016c02c805d036a1d3439d872f1bfb03cc00580929b071d343974d5b8e56024a6aac5470751354e06b80f49a871cd407a4a018e9a1cea4a7c2d3033a0732413c6630cae0bba406c63d0c8a1fe60f286a79a2a0c7232ac21f1cd20d3c14d82a7047e09042b0c205038511766c186ca8433100c10c432d851a0bdc15a4269819a34e2117c3d7017a1172064c0c90d821b0c38441a99392142450240c98c06118c1fd81a9089e178406485cd04d2112c1178631041e0f8c2b08593065a1a9c32a8d55014610c2353c2e10de60d9a32ac60308c617841fd81a90896113c1178631041e03242e6808713fe014c4f1821d1e6917263f386b0865b09a402983fb13c63bf4196830d0d4e1a0c379822b07111586301846307f606a422785e1019217341348087089608bc31883e3077e16246fe80c10151157e33686890d6220ac41187f119fa15042abc59903c9154e347868d129d12ee3ad882288b70a44422422f8c06118c1fd81a9089e178406487a2835303242f084630c0606a431887a308c6180c1fd844d08c6180c2f081a90c621be406483fb045e0c9c6a18f02864f0b8416e8e2c845f1be41fd87090d82173411784bb064d08be1ee822f08610c9e1fd86f90e121b0419385571ab63c0a193c3fb104e10b41de83a883530fec2f084630c06083c0d4844d07c63b3423183fb0c0606a422683e30c4e03241e183bf0abe15841fd86030df2178422d836b0d8e173419383310e121e7c295445b88c60fec301844d00a61be42f089e304de089c11282230b9200c41b482a508b6199c23f852a88b7118c2f083fb1daa1c220e7c1eb039d115622a805908b506a637c80c907f6178430184470352154c2b486550d461734134836c8aa70b74135836c83531be406484630bc20fec30187f881930fec2f084630c0614dc29a86610cae0324107859307c63bdc22540c98352118c2f086030c2618c429a853907f6154c0648ee88eab0f5c5d740c987f614dc4b8855314021d541058233019214dc1fd8a01089e1be4029897113c610343848d53101a01e40898e0915fa2c845938a6b006e07d41eb80451e713826327820b07f6280422786f90e12354c06480531dbe10ac4f18079022608cc20680491c522a045cd8baf162202cc01c83d303d23822714c04907f6278c10580530192113c37c87091aa601e41ed81ef1df1354e1fd83bb1c52354a77cc20b07f6113c37c85370e1227fc4b8864f081a044c09881351dbe10ac77c80351e722bc455b818b14f13ce670480b3017a299a79bc13105991d56105840d17562c8c5db804903de0f6453d80b308b21ef43aa8f3704662c3401b819d0e42073408982d106213cde29a85391dd310c41ee83a89403195c32e853707f6111c0628ee88aa70fec226844b018a098c37c836b1ce23bfa0d4c4630bc20fec30185530352113422586f9140214d433185c50cc2195c77b8631018a098c1b58e7106720d443844f3197422c8c2aa8bb69def1be4107859313fe0fa4262842d0e1238a6287852a9403118c1fd86030352113422586f90aa617843d186310ff31fe436087088ff3083c37c804d13c61734043826901520db41b5807100da030417082db064e0cc42c9831308661a0c77b866709e614aa3d1c0c504c638a4044458785be043a15dc71f0f46161a0d4c2bb0bc2118c1fd8553035212646aa8431085a014c3018f311402113c04085150e121b0c37985cd0152193c33182630ff20e22500c5e108c60fec2a981a909323554500842c9e630fec2f084630c0601c403780c10192113c3188ecd8976164a15dc5e108c60fec2a981a90932355421686030576113c500c6f90a2a1c224bbc06f00da0c4a3fcc3e30c61155e36a87088577178423183fb0aa606a424c8d55086217142e4860301823cc20d4c0530aa60fec2f084630c0606a4318820f07c6164c29a84bb089e155c36186f30b9a021c13489770d061fe46aa8389057615423fcc9ff00a61fe426149ff85be04ac18847f9810e0fec4f187f892ef0c4c03680a88aaf118c30185e1035218c41fd855307c6083c2c984bb089e14d402989e30d4e0b8416d85570d82) (ReplayFast.packedGroup 6 0xb343a68a9110c624bc62d837116f22dac496853f160524b629a8537125924be29a8537168a2d7c5808fbb056624b6495892f0ae624b2548ca910c9e198c166886306e22a3a431c6610cc6082c18980630256217e0768d848e9b193c331835b04da08cc2f686e502ee0b340b285370a6a1b7c71185150b8a14ec142862b0fc61d34089812102360c4c547474d8a6a14e41d588611c663ff43a68a8915422a545458e0d15311d3629a8539075621847198b6f0c9e198c1668ac70e9a012442f82b315f921868058b9b07a22eba42fc5350a6e0124431885f10c215bc5934e33a01e38cc5884ac78a6a14e41d580bd175e2c2c5c982b30a7e247a3a6cffd0e3e373c3a68739158e0acc80dc0f3002206d2563c64f0cc60b345638d5306e22c041898139160e12345864ff585663c025b7cffd16f22c0c5488b6b16322dbc807900b0236383629f8049033a02f47064e238c4e1632136c5350bda193c1ad86e50a2a14e41d585c5203216f433086630a6e08fc11d8165013e026c0bb90211c463f3410482ab0592164c0338075078e0fbc6c2831101a603b416f826d01523fd47fc9023165a2a4458c80bb03d639327fcc12302362a6a711d01b203e2c547fc8e2316be081c8114ff98226048c08b811b15362a1427184d9097e0fac2588ff89c47388c1b98a8c9c473ff4811807700ca01cc1038d8509c62cac5a68b1701a6388c5aa50238cc614d429d864f03860b24811837315960614556502386e627fc59750218b8a406433086630a6a14dc29d864f00a2355c0f0830b1b0a0b2417180eca03f3ff429b853b16f22cb45a28acf15222dac0fc80bb040e2ed408d80d707aa0aac07987391b9e01240238b191562407617181e0a0373ff433185350a76193c17a81210592070c010830b00ee01cc0f38d8509c6034c1b88b79165a2a445b58b1916e6388e05d83d50092388a060c0c11e51406601f803b0481405e05a901580fa024a809c5350a7615824fec13309c527ee05f80b114f124d629a853713fa27ec4fc48cf8c4e0a143158283119d24ce49a8932a0230acc4854fe785a623ca62dcc5b15220ab45444c5b855e0ac458148cf8a7614dc0ef85c30a6a2b9c5798aed15f22bc462d8ae1024a00e40fd86ad00923f9c11981c3148610c415580b90826373c4d788cf0f0a071c1824fe795d22b9c33185350c9e2b7c16382ad1fcd3cde1868f370621403e0fa81ef15f9403601c8037160d402e1ec83d5172540260ce8e0aa00f02d405e8a54a0073ff454c8b9314aa2c8408d83d5016a400a802c11b200701240f787210e3a1cac6fec7351bf9400621583aa9fff26dc4dd4ffd806a00e454a4ffb818a098c1444e4d806a39327fcc5bd0b86112a7fbc2c117693fd6024804514d53fce7bf861a884b185c2124b15962a2cf40f58b26962b07e40f78b14895b0f842564ff182720f842714fef952e12845424fed80ea01dc1894feb809e038c6c24fe98a6a14dc4ef89d793ae15b44ee4993932e264c2b78990926b15b449a4fe78a7e24ba7f2c2fb11ed3f8e29a8537041e164c03a8312976b14d429d8bb49fc33f84508857914353f862b7857314253f7e692876e9fbb104c52f4fdb96a22d342098a4a9fb314fc5764fd78096011c55a49b78a6a14dc4db856f13693f5632b8661098a10ec2614fd3891e242a7e8cbcb17761ab45b14fcf8b6213ba7e6c5350a7608240e14fcb973a12345dd4fc995da12345794fc7850e18ca7e2c5350a720ea2256c5370a7212b41e2442584921d9a1d3c42507ca0e9a7e1c285041e18ba7e0c2d3154d3ed601e8fb49f7f2c4455082b116bd3ef65af837516793eee580853f16993cfe0658f3e9f73195c33185370a7601cc09c81df05dd2ed610381c2974b2bec5b18375167d2afe5d28bb509422afa7dbc2830c5d3ed607080831b0937263828dc89f670d6c7d8c67f0dc93ebe0a5814700613eb62fa868903c9041e34181069f57146c4ba4dcb87c6372a6aecd5d09a11e963d287d69f5317a42a4473d8e7a1f642684dcb8406372a7d3c381075112fe09684b307c2137a227c405089d12e625c84bf0ccd3e9610081e09ac3049c6b042a78cb6194c2a483811b3508a61538229066539f62b48e7d0ac53e8e2a882090a913e862f383a30aa13e7e2f782409ebb19b47ae4dd3829a14446e94f9d818639c276dc7f505f63b6c4244f9b86be163a7ccc3fb08c63a5a7a8cf5110453e5e1ff84fa9f2b0d3478b4f939bba1732015c3c31e463e3426385691ad2080c01581dc8aeb07d42ba4f91985a062464f410f8256043a3e5c7cb10693e3e23b84c09f1b0f0c35084c09f171c543664d4f8a6e353a792c6c71e493e26421884f03c93e1e38286de9f0b07942d4831c9f071dcc3f38e17056e120c3594f818d623dfe3f3880a9c730bfc71c4f7d85420cca7bdc5ad0636205a7bcc41b08a618b27bbc6011b8d3dd635684909d9f0cb41468ece9ee71fc43f04f71883e1ee43f94f6f87d20eb27b6c28d0eb53dae261877d01fe0b5a7b4c13f1b0d38ae71583769ecf1b0c34f82990ccd3d962b582750c353d8e0d381dc9ceb212c42487f10fce150c35881b31ce93b9613a8ee49ea73d4c4254f61838217a411d47e98fd220222e4c5c910913d7e2bc85431eb61ac27aec5790a813d6e3f488249eb3033c0cd4f57853e03e41644f558486)) (q (ReplayFast.packedGroup 6 0x4147a283b689a7134c6a187d29b630fa41d44d8387c60f126aacfa90385354e1f784de99ff0a647874c5b87020f741d24a31817228c25b7c07d01292d2e34e8529141d2cb61e583b2821b3d340864acf89460eca170c0df02190b6e17082db0ccd13861f584e0959b012c77c4ac78e5237f2549c20f0b252a46304856494e7046c6a944db87d604b425884da949b0fa46aa4723806a1c8a51ac035023e0f5c39143b586fe15541da4a3188260252517c5e31f8d11a61f58468941f183438149b1867e20524d7c66b0d9925c62948f08926b1a5417b8cff03c910a61ab842884cf099c70f8e1a84cf387470d425d84ba099c2e64097812e360c780492f81ae0ac4079405d87d20172467c75703991cf6038806f075200bc0e144b78e7a03d2073c4b701ce0432462c0e31ad106e60f4819d0371230610782070a9522fe73984ee91071a0433f81c28aef15dc5b448819516155454b48639aae203c17681e08e9b1d34596837516891d361b88373165515de1b88b4a883302146c240f78b8a03da160cc5b16022d141598a8e84db02bc53c40f78482404c11f40438c2e2bc2009ca87023e2bca005c5ed0c9e0d6c36f86e50cae19842e285350a6e14e428a83ab0016004c0218aed01ee05840bb8ac5048208fc5218e23202601f41368af90582024c5788ae7015a18ac7a08a6707d60f7c21f8af315de2bdc26086ad093a24d207bc00b06b6010c57480130bda193c37285130a2a1b7c543841901ee0aac15982af15be2ed457344198a6a14e41d58aed0a0a171429b813b02ca08fc52182751c462be41368af10c563d04497841907d63f244ea84bf8ae6274a136c4130172026207bc00b00862a1c29a85ed0c9e0d6c37285150a720eac57686df0b8a14dc562817d01ae026c07b8af90b1a18947118af104762b8c1e89021041202fc5708593009207ac1f78af3023e393207bc04306b605f404d800b0a6a17b432786e50a2a14e41d585c52032198433180f704da03b46c2806700c6138a136c4d90b7a170c09684bf0962138c1f5844a81ef2a1c5768ae90cc2198c29a864f1f922bac07b8d8501da09b456f82cd0a7e242a136c23315c60dbc573820713fd03de29a8537110e22042b78882808717b4327835b0dca1714331817102da090411f9013019a34e41644013801617b4327835b0dca14542e290190dbe14d429b872b0e6e09b43a68241047e081471190130026056c021401385561d3429a85390756198c29b864f15da290c5628af902c20f5454382c910c6021453380ad0aee03dc0098fc9082604e427183eb15e1218e43180f3022a3fac553486381a603546c2804f154d1d360b28171158909b63958737001617b4327835b0dca09b40b8809b02ee2ba454380d70e9a2b9c157811d01e51d3609d85c520321d345da886304751d3654380d70e561cdc331864f05560b340df80f30aef045457589ff154d09b6136813b001617b41ad85c5047e290c021c269008509b609d85ed06b617140488241047e404c02182c104d205f2021c5ed0b8a0d6c11f8241202614dc29a864f0dbe388c10286631cd2002c37285150a720eac80c82c91eae05b407d8aed15f22bac021826d011e0314144870506d509b62e2823f04820814033806109c6233c14440438a6a14dc1418263125e023c45e88c10ae622fa005c5350bda193c1ad86e50a2a14e41d585130b8a406428286df0a6e14ec1368e230e9a090410290130016058416080f90aee2de45678b6b149a2d1401c83d5016a405c09081fb0e561c8402480431632023c13081de8aef17b41ad85c50e9a090413690130c9e1b7c37285050a2a144c102800b058214d429c83ab0aee0dc45a6457786b609b429b85350bda193c36f8e230b8a1d34120820520261b9428285150a26002c0b082c112e214e41d585770c2618ac1ea837114962b347ed8b5100fa23124b8c37116bd15de29a8537125e284c50885731429002e15585370a6a388c0cc85390756198c327817d1ffa0b244d8870d141e002c52883d5149e25c44d780ab015e0a241318a3a80171c3429a853907563ff40058a930e1a27fc37c8a85031a2a7a005c0b5027609d429a8539075614dc08d800b0e561ca439b80f3000a0354517892f07aa10642bb871c945f2dfc4ff8ab28017046c05a813b04ea14d429c83ab0132024c001800b00f603cc39c8a31145e3fec53a4a2f8a6a14dc49783d50832373c2bbc5770b0a28ba518c6570b7a1c0c5398b7f082610fc5c04a0f8cae16f452e8b9b154202d450780990126104c03d8baf15020344144843f04c61c0a507c11b141d26c629b85351c4614ec309862b050621840ef89b114ba2e6c5508baf016a104c08d8099141f1cac39b80f301aa2b044ff8b8893633ff480180bd135e26c458e9005152926c605e89af082626c24d7ca3d148e046c4d749b1817a26c451e80990e621efc22f49b18a6e046c0098a47135f01240f78dcf0e7203cc06a8a4f13fe28fa009c0990e561cdc3d080f3000a004c687839b0b0215c44d749ab8272121e1f584e2883324bc29a85371fd228c450789ab146a121c2f983f509de104c20c8db0935b1fbc3f0492f8a6e24bc7f48397136215b44d7492f8af215bc4d6839713b51d3629b85350bda193c1ad86df04da388c37285150a720eac2e290190cc6059404d81770466) (ReplayFast.packedGroup 6 0x1bb42d485a70c7e33e2822c5fb0ada3d12821c67b0af238ea6dac5e3080a36d281ec36b06da087c0a682a1067115862f78f9f0ac208fa72dc3f50a16396a7c0cf810c3537862f6821f1bc13a2674481e4a06b3cd46f18f1a9f8715b472144bf8af212fa71dc2f90d1e1ac210cc537043134a629b8d288b8f171c71d49b98ba626e2269c11f09a5025e0f480969db71a2476d422f824608ba115c6c704550e2602983889db31a5476c4fab867e3f0a7d0c3551f413abe33a8eae9e8b174c7a24f7b9f5625e2012c069004916be2d78f7a901b168c40647918a3e1e42752c6071d4940ce2fa8daea05f177c8234e11809e3842739c35b1ce524be08e892e876b0f541da4cff8a6a33fa7fac1e91fe9400e08d80f49e9f07cc7a74ec586963b120d7c519035d20ce28488329cd71a2c73542b98bce0ae27e3c3591f8d0b8609b84e08413049c170405d841201724b8c69d12e13c060f48f009ebb17447ae4fb38bca3eca07bc5b701ed3ee60968fb89da70d447694def8d4637ba2c3c12b0b0d203e0ff880e8ffb18043fe4d6b8d7e35aa40ec69f10393d8e0fe8f629f4f0f747d34f8987ce3f1275fc6831d7d3b667c48d6c9d4b1a6c73e4e3b9c1202340a94e39867e09ec7e14df3831606345f04df1868a09ec71d8d30946b0d7c7be49b99d4a36ba200c4011be2051419c42438b9e090c4e585d10baa174c4e3898f0572273a2cec78f0e2e13ba25bc2fb0d6111d63388e3888473ce4211823c857314547d94243848625bc1a78475057224247629035209610a44e74475848625bc10f86c7138e17642eb898f139e002c7f542b9848625bc1a7821f0d8e173c43f887b0a6a0ae44e886010b9a10744e785db131e20146f881bd1cd20514200441d8e0a34ba15cc9cd0ce20bfc121896f069e167c2cc85cf10fa1a240f2884b1092211c42787b70fce364c38c86b10d6615ac1ed8df3139e3be433f902f0a0a144c2a58549131e26f40d9838f083a0df409182b90c8e0a2c4dc84ee85731dcc2ce859b1c2e0ae42388475096d10762828773069e087c2cf859d0b36173c13a81f9047e02440b2841d1cd202fc1458e17057211d451a4df38b32090c4b789cd0d120794427871905fe176c1a2898f13173b641bb424384860d6c4e785db131e175c4e39049121219dc147833f207a14642e7887f10f6273417f903313a21b0c300898b074626f409f828f0b3e1684191878b0f1e1dcc3f38717056e13c431f847108ea1ac435983db19f7047c25b43a3814614d41ff8cfb086a17340a3814b074637ca4c5c24306b6273c2ed898f0a0a262a7e1ce2b1361090e8248909067e40f42e7887f208641144e89047139e176c4c780a31f861be44e682ff04863252788c2831e21090e4bb8fed200604c46ac8dd9040e090a801cd3903053f0e2e790432092242482289d1208e273c2ed898f0146180419f89cd05fe328c7e183130262400a821c5052086273c2ed898f131714444de904912120a3c81e85191315410e8248909051e0cfc28a898f0bb2271c69787052085412681e85190b9e0d5482589cf08523f1c340904d131e1b7c14c85d90e0a25044e389d1020e07046f5856b0b12189c42589c904761e1c10d8e4311a140f62cc85cf0b4240f4824890906aa412c4e786810dbe1c144e88d2312820a64214904d86aa412c4e785cf0d021b7c28a898f0bb2271c08381c10c4e090c0bb82cca0970d5443f887b0bae176c4e38fa1131d4126824904b137a1444289898f0bb6273a825d0490a0a40f46c3884310821e3c38b828f067e167c277863908e226cc8218f770e0a1b3c4e75049a07a361c69287970f161dcc147833f0b9e41144e889cd05fe19c415a81b3208e273c2ed898f06ee028c13a823d08c610ca823c35b0e0a1b8a822c28f067e40ca821d03313a141061ad86e2a07f349418e4fa18d0607044028fa104420874018829f01f20b3281ec13b207a04fc4de503da06e263c2ed85d9139e271c81dc35b2073144c77c503787fe144427f4f1786ae3c5a81ac29b0b9e263c67a85d90382271a819c7f90d122732818cc5b0ac540be28a8ef9067a0d641a9890912de0a3c3fc502d8a2a39e23fcc5990b421fe2815c6a30ad140a61f784e29baf12bc0ed8dd69c07082c701502787da18a41068596a04b205c3bd82d49fd30cfc7f447a5893a40943d284d0a04b12741d945678d42159a811c04702321c823d0c20b132a0c421ccc5e30c61002601c87a10e4200241cc5021818a39c280fc5c10b961142807c0230751402e2da85c104754016046808b0b99400e09a81829fd7180c1fd85e10b993fa614789b11fbe0ada7edc5db07ea142c20d4e1182523842754c6c71d513f2614e829f08053f1e28a84209f6339a46a88fa9829205146c243318a6e1b1c198836d04321a8c0ec856484bb17841fd8e4904ba3d3606280889d5f14347574f4584f6186a787c5f704ad12a6252819309511ffe29785f30ffd3c26473895d095e288277cc5e51f6139ce51b85ed0ca61b92726c2a11cbd387e23b852509f538762e98f34959f0dfc5674765822a1d9270dc12b05be042a706c3a518b60e0c22549b58a7e26d248ac6ad056224520e5c0a9048a072a704c0eb1c1137f603d80ad01292cb61bf8b2c9a87103422b47cf881a0252311c28d0f9d16ee3118596847308e42dd82428fa7)))) (q (q (q (ReplayFast.packedGroup 6 0x10cc217823d07fa2932872c2150641438e1aa80a308661f6a870c18505ad167610a859ca15f0cfc17f90af06ed437e3e28494a1bb19bc3b987e71f060adc359848b16b1436e2668766a1b312ec65750d788ee199a86acdbd1a4a34ca466c5071199434e1aa86831d7e041c0e08f051cba23041f48239013e3562868c18506f10a9615280309a1719bc6854f5b827e321a767c18706f532be3378cae905f19bc76747778cde1ddc15b848b091e3d6c35b47778cde1dd43bb87f1105e3d7424486b6a19f18446ed50cd872e3d72863c54b0aa2431c73350cb867e11d2864c1db05d5431e62d84ae89ff04ec27f50c58d46076c17750779dd241dc25750c38bd63f1a696c38f01de1252685c68d1a591ee62a58551041a316c2578d0a83031744237866f07ea0e5c6438f5d02761fcc3dc87c9083e125404880ef0301430614c8ebf020e0e9472e88c10d46342a85fc7e5217b1e2c27790bb8b56385a85cc13f216f1f9484340f18f1603c46b650b58ba215e47f99042a1671d843f782530c36071476e4e2b842a09ec715831c9d9f14bc345907c8c7b11bc2fb82150d7e17548438ca90c7a19143f245af8c0e1a6c2b24575842216ca13ec33f215e0ddc13e8e39051e19bc2ba40f1867e42bc1bb827d21621a3c71c828f0d7e19bc2d685af0c923b3c3bd88250eee03c2858ce39067e0a3c33790af1da20ddc3c5827d0aeb1dcc3be87e708ea03c615b80f10ae91f9635f87df0fca385c42185ad06491e0619f828f05fe19bc34790af06f2061416b877b0f02344c3b8882f1ada0adc35984830b5d42be347833f051e0bfc35f879b0f323e0c68985ad1ad93e0e3378f828aeb1a3c25b85751c69421e2839086980f3e848544bf59f420e922a3cc0717ea151a654c50707ea32a2856c5f7213142ae2dc85cb0481108e10d90a90bde086c29a8ebf0382108a854c5350bd23afc830909ea14f171c70485cd044e054a852c66f072e155c7adcf5b1eb9428e30783630b1d421629686bf05224212050c0a1013a02a22cec46f027e141c1fa859d1a0142860e28564874b3afc0838cff070a0e9284fcebf020e0e961f483a49e0b1a0c782509d847205741624c5586e6315284dc5f704f642661cb87e898172f6c1b98c0a9a8b17846a2508d8552100a7c8c34f0a9d3c863478f209c37316c2a64df38d4238b26b8c52f2119200668388011cd132a66b8908698c705741204c0981c6386a603c5470916123c6544bd982fa3094626809f013606540548bd897ef0dcc7c84bdf97be062c6074bdb97b630240cb8c6297a72f4c6034bf597ea12245fb4c07989a301c0cb8bd89823071471a4bd39be630440c78bd2917f141c1fa88be991f0d2474f4c0b991e0634605509785f639de0e38e76a12b01bc0368310a12715cc30d4c439852310a848c4fd09fe19942e58338985330a40c48c7ea11f1dec16b508d838e4092845c0ef0332060a7b9c679072e3dcc843c46f210d42263f887b71ca13d7e2e88f5ea10f0fd42774c9797e6326c2468c9698f7325463d83731895421634784bb0aad420e3bc88228e7b2014102823305121cf4068842e8fd317442bc87e91eb9321e2838c868fd31fa430d4f739ee61512830c3830b9932ae17b832d19560dda753c383075539361058310990f19e42e8857908de0e5c1fa8c870a8135de17d855706ee1c644174c879ee613ba60bc5f70c352f965f28c510316305a2a7c35d1c990cd675383348703152c2a783dd0702179c1d24c85990e2fc42458c84995f1a3426586b299571dc43cc43c180a60f040184bf9932a37623cac1db0f292d7683084fa8abb2d745ac875a8a8f32bc5fc848d19550e3623784ee854f199432d82a70a8e0e342ae83871aed0e3673e85bf07190cae332832b0a0142061d28fa39f4616542a44e778d1617cc2b985591cee1ac2189c12b062541fe412907d8d7a11bc40b459f8b3e13ba83dc6890d2626ea41bc521106d41e628f86eca0ef083c1f185968eff0b5412987610efd3a7610e8e9c83ab0a640dd81d4a0eb09ec7a950738ce641c47bf85569a4f0a4409f84711a4e3b42838c57904bd41be30282830bc618bc11d856b20db06cc6c8505d8d2a33f469281e50b5235b20eac22303aa06c27a2ce3f106a349467e86730bae3a0c19086410b5207926c8c5d70ce6150a2abc579096d0a7e332829f1b22140a128c6890cd61e643cb871519fa155c36641cd842a150c2a086b10d5e0c0418183d3036a1d143a387510e3a09e41bd80af1e6609442fd81cc84bf17dc7a241d1a0d6087414e81bb03620d8c12f81d11dbe417427d86511e6d41ae8348faf09fa13fc23f840b006141a623e840909f5419e1ff8e29814638a225bc68f096d419610f829b100a06ec832406b807e01ac01e806906220b12832c21f1b7e20142f78205051200fc03084011f61418e112829b03ae06ec0d850618cc2173282fc29b1cd1417682e866509f5417627f84fb0ca211f416381bb1f5d416e7a9868906de41662bc85c98b923eb282bc5df0ffa192c36f4cc1992a330482acfed20a7083c2cb4f538bea17447d685791ea5414637f85c11469413e1a082151c7e378c6b647fb838e1fec721c56f1c8541361a086cd106a349434a8d6d0b523a2281fc8350b5240fa825c21f0bc6355a7bec21f1ef9412610d85e30b99411e28f813f0dde) (ReplayFast.packedGroup 6 0xd6c2f686e50ca63ecc34f800b0d861be437b80e9200a054c07080e305de0c2c07581ff132a0a246f4809f030503ae11c809f02ae022460540e992ee34e416f808917f2302a046c9690a0e25e200ec70f001617b4361830d003a183c10d85cd126e02340a980e305f603a45a58c0f020625d2074c08d02a603ac07180e10df21bcc2e386d50cfe3a9c2a384d9098e0eec22184e3026e2f7a00ec70f06b60d9449b82fb003a056c63d8995204236845ef401d9f66329489b896880330a9c387835b001617b436486c305561a04214834702ca05843c987370032183c10d90a7047e173432d86f10d3a1a7c3798281011a0b2426e831102a6044c06980f302c22fbc5ff818d17d9006638786c905560d1c3c9873708521a04153835b001617b43618019126e1a7c2e38e0902a6022c79e401982c205940ad82ab05a20bec1b2801901a603a47ab82cd212a06fc1448311022603cc5f7837317e1006636181530052006400e808d011602147aa85cd0482265437a81bf02160c445e942a7854e39a41548d0706c21bdc37c870f06b6087c51a905f061a060400585ed11e20e0c17f88f687070e0c3d18995021637a45e948f18dee1be4387835b001617b417d83830f4626540858de917bd0e0e11f817702e22f641b98c42854f1c3c1ad85ed043e406400586c3028a0a9c3078a4d06c21734222822904e6014420142a78e1e0d6c10f85ed03020594120823f040a05840ad8149028a1b5451a800b132a4084144810b062201c40308ec31896255c10f9019146a0a9c37c838317a60bfc47842a7843e28d4153860d1aa10e0e09d86c30df20cbc5e98d8d05fe06f447c8c8711e90a9e10f901904520ccc01881c3054e0e0c7d14c4b8e1e0d6c0c0821f146a17b40b28241047e08144ca8311028a042c810815b05f62f7e5e986f917be312a0c0c70f06b6087c51a800b0bda1b0c2148fb30dca39cc18686530df21bdc1b083390b9a0514753913f227a060489c88f08303255c186818122730bfc89c418191f2060447a513fa26e24ec89ec5cd1d4e0c3417d9138a27709ec2fb90b4a27344e411f8241132a08147a6810b051203345e95139813e055c0ae80890a8e23145e951378a0e44d65018951214a281a2aec28d0ab944ce8819131a1fe1b3a897c27521a544b641d87c5092144ae893883a9f271b140a682251f2544a60a682251cc5449e3f38cae87fb18141fe4f759afa0e5c7ba4f478b123ba278ac52f1e2934b60e08f471a5a3c12892c7c50cea1ae42968d7d072e385c3548490a22f210438c883b0fce0ddc88b86b088b70d0422d512387f6180c2f084cb195e342c248849305ea15ac1c780ef073210c411a8233058944861fd86030bc2112c7248fa7014210c251bc36d146d447e1a5821f191e3c7c3ed511d8256376288cc5db0d9620d46de9118a237041c31390d2a233240c8435105a20a1b3a88bc56b04ea18c2695cd651d4520a61a086b905221a644148d2b0d99445614f91138b86199a888c34122013b967728376853f0a7414f510f8c12158a886c5ad0c8a0c7247fced11b0e23fa885c1b31e0d44262848f0a871b14241c64e638536398a883c56b1af923b641a8dbd11d944164208719106a36f412fc8ed06f1095e33a85d30d9620f43b0883b0f8a20d46de88410e3209ec2fb87ef04be1874882910707b211bc1cd8d030b62095c12980b303de115c3de872122122622882c3d908de0e6c78584ef0b62095c12980b303de44140c7837d2213049408e8492a20f01240228258a20b11bc27785b108ae095c3de80450e413bae1cb8eeaa2070d0488190f90b4226ba881c3410cea0bec34782911ada43e43c589af0fce20a424086b2a20344043674d5f9abe0c12880d0f5106943fe1a090f8a1eb34946de834121e943f602880530ad13b3e13d85f721ca3b3c79950938be6424a87dd0d5106943e64208719106a349441d877d21c30bec34782911da243841bc50f78cea0d042e986cd106a34946de90f58a1234ca22dc68f08b543ce1c7854ca1e30d14877cf8f21db20ec36748fb85fe0bec47d50eb85fe32ba7c7c68f1f1d095628486750bb61b2c41a88411b7a1c6412a4f8f851a3e0a4c4c27b0bee26241be4ef5829a417a4c4c189030e13a42d88256920704ec82f4255a10e09543f648eda10e06243f6455984f60952227c5f30ae61a2c2ac4297852e0294227472585361c7e1a48e5c8d571a747c7458386be323a1fcc4531d1d084e3039064834b086c867401586060c0417f86750a1211bc2e986cb10761f141cd840d106a36f441e87ef0ec21ae4838825f04f617dc0d2856b0b0615cc35686ab0c3a13bc2488493071e035c00a89891dea240a0d2c5f708de14242d885ab07f2069200ac69b0ad6181c2b281c50bee0a5c02280b304261c7c29880150e4a1d6a1cdc0350072125214bc6070d3623b42b2425583120df20d2c2ff0cea174c365883b0f8a20f43f78761106a1ae4838825f04f6160c35686ab0c3a1244249875b073603643b687a7052e1eec0d2845701660952874c5730d161ac2830c535213e3afc2f4860f04364182873c2ff1be137060c48378949b0d3c6e047ff827e18568438ded1b0d089e23f8223844e088c018441b872e19e429683f50a0e17543f887b70b6635f430a841a885f1ffc40343fd8506178431880a31d1e)) (q (ReplayFast.packedGroup 6 0x344c187875d0a86342c4d883f11e1e06cc4cd8905014a1a041ac8299058e1834294845105ea0f0c87489a0830319bc49d82fb210a03c44cf81811209017602e85c68e6f0f9c1d64725867e0bfc77e89b08c2b441c79145c780321c3c503847b86b61c9426589ed0b8e04fc00585ed07ea141c45188a50d86185484389230fc21a048608f670fe21edc509847908f637d4728472586b61b0c2e3813f0bda141c237866f0c2a421c49187df0d0243043e28a13072e12422e3c66f0a66255a153cf23140909c640488071026344c3ae87191d9d097e13d825e80bb1c3c1ad800b0bda0064361805d054e1a7c2e38a030cfe430448b82ff1c72236c30790a306c6086c2e690c1122e0cfc44c8315214e325446089771fda356469c8445218e05f411982708b8f43342bc87f11056342c4f38b4b06c6426c46d42a792a20bec8528a030302245c139c78121610176387835b001617b400c86c300ba022c33f90c1054e132c337813f0c2a18f4488827311850a9e387867f054d12ae17f8e38854f1a7c18a86c30cde04fc30a863d1186183c8518363214e30dc29484d88117022c265866f027e321c31e89e911ba09ce29490a28117141c237808b0d3e002c2f683150d8619bc09f86150c7a247c46e86810532183c8518363214e30dc0a0c4ab09b101761ad85ed0282132426684cb099e0a9c7d98181061a156413988f7067e38e4463821b00ba04fc6164533852214c6347827d827e14c2078c33f04fa03c2298c46f216d110e17d868f0522085413d85f71cee1dfc50881c50c0e15942b58ff3096d0a9e1398f5b12a509ce237866f05221a3c85c41418a0e11bc2f6808b028219fc0c085590b8e1f7c0a1c13f210d0506283846f0cde254c44e889b05221a3c17d86b3104a208c6c98d130f8641f43bc9087092614c4299910d05ae05040a18711067e045439980f284bf17dc30e41af808200fc2a840e98d3a1302045c66f035d00663878019011603a20d7c3971ca64332075c6b70d6615e4347893881d3023400585ed0d8621a4436896901d21a7c0128bf501d503a64bc86bd12d226041ad893701d20bec0c0830d12022d0c7c7825e83031b0c83084428117022c387835b043e28d4337893b13460bec0c0899f0de21c941868c4b06c232520c0c2fb0d1e35dc7af827503663622045c70f06b6087c51a8181001617b4361808b12ae06bc17d8a4d1896417c683830d0dee327c2c28c2c81171c3c1ad821f146a06042f6866f01161bc43928165048208fc0d9827504e62544655891684e71c3c1ad821f146a022c15386f1061a0604392815b189205845f9811b0bda09cc26484cd09960172392c70f06b6087c51a86f1061a0a9c00585ed0d86341c61686f90dee0d8464f8585831206546248bdd0186022202ec15b02ca05846248241179e325c01980b500ba316c6508c990b0a00045668d5a8de3087c3618e9f0dee42a2153c2f50e4a1562139c70f03021b5428285ed0b8e097e3cd87df04bd022e387835b043e28d40458a03214a2542045c70f06b6087c51a82730116156426482a681171c3c1ad821f146a09cc2ac830d0302002c2f686f102c2022c64b860f1d4e3542378cd070caa1bdc0bb8d511d4e325a2acc2ff1fc90a9e387835b043e28d4139830d193613644b8870f06b6087c51a8273061a060400585ed0d86022c6838e690caa1be437b82a9013e05c46b4808917a5022e387835b043e28d404542738e1e0d6c10f8a351d3e417c1b0808b8276312c643895280331c3c00585ed0d860a9c04680190d3e022c1d2896901d719bc4bc898112020bfc07587e7195e43a44ba897f0c0e1b0c2ac88c90436428c1b181db0b9a1114139455988de09ec2fb85591012201c4098d930eba1c644c490868ab3175430d85478ad63c8a075c79b0fbe421c3f6851921461564464408b92d200964bc898112fa43343f58dbd0fda1464851909b119100661538969054e0d1c387808b0a8e183c361821b215203ac18685ed001617341ad8ef90cfe0064046866f12f224dc480868f051a1bc426484cb12ea2d2c23786bd0df21bcc012873706e6061c0c48c2904c62f82012c86d043640640b8823f048237a40de802508051cde5728c4d102e1bd60c9908e8de31a3c33785c70d661f7c41187ed0ef2064c16b4547868e023422183650a8d171e33787c50fce1adc359856b0c7e383c2a4454781d60c343378979126e24044c088c90d7a11bc347828d16921dac70b87170ebe1e6c4c4444386b610a475f81070382427c62d83e9005e3a946b78e67070708e40bb82c4868f060c4b443118d1e3bb20c1c98101d324dc852897c81170064153870f011603a410d860f06b617b43618ef921520c340758c2f04361be46188183184a05c411f82631bd22f5c09481971809060e6188373031e30a41318bd681d70bfc17d88ee811724dc1b282fb185e425469c8c2706e61e84615401d9fda39b200cc13b054e0234387800b0bda1b0c00c801d0d3e022c30790a70cfe03a64b489791302321c4be408b8d3e1c3c1ad800b0bda1b0c07486d502ca38240a98029004e022c802823f0482181c10281c3051201c484040e98d3e1c3c1ad85ed0dca194c07480eb02a6009c045809b047e0904102888281d7006c07080e305da0bcc4bb8fed1a7208046a58c55051204e464240e98e1e) (ReplayFast.packedGroup 6 0x36603b84cf09961334382826706aa178c15586010d8619bc0bf82d10d3e03c41d280d9222206620d0c3e5075906664d389f1142e0fd409f90870fc21fc43db8e510422086c47285d90a5a1af48438ca90fc217ec3f88615143d0366237866f130a25a4435897d11f6176c1cb883d10761fc43db87c5224a35f47838fdb119a12540d080d90e4e16047a4417f84ce0d54337817f04aa06644ad9101126d0666237866f033204fc44141998cde26144b4819911da1b3a12ac93905f609f44c2896903320dcc12a427d8d1e11bc337845b052209f44d3419985f619bc4c289690bb61b2c41e883b10821fc43db87e70e3212dc2b5810712fa0e5c783837d119a06cc13a8091047105fe13383550cde0a6c73486f10ef201ac09d88c10fee209447a84b70ad6027c50b88e513e2390c0a0cf23143d027e734813b013e20d46de9087071a21c41f88fb0813f1b2c75185db133d01de38282670a2e0d54361866f00ee225444c8a0b133a176c365883b0fce0c444a8869f01e22fd44bc8a0306820e5c6668737198d01de1aa85e30c021c14361866f08de01dc141821b084608fc11d809f02fe1a7c14c90a306c603c41cc8a13068233345bb84d9028212c41618c5c82ff11bc1aa88f915ca262479d8ccc80ef11bc1aa87050d8619bc03b819915ca1a7c07883a50732284c1a086cf107620d43e28dbd1a4a124c077817f0276439484388ca95cb11bc1aa866f11f226245ba8a4d0976256c49d86cf107620d43e28dbd0926421c077813b02fd29364c289370d9e39bc188407788de0d5438286c30cde01dc34f80f1074a0e645098341199a3b2c6284a1388de285c4d3839709221f046de8142873325a44be88fb072e44b203bc46f06aa180438288f913123334628813709c640a403b83e107d639fc6698ec7073234dc63a8c9d05f625524c4c7c31273256c1a089368f8719bc18888250f861c54248838f1d7e23ec1a084bb0a5a285a47dc9851d4625f247cc3550cde0a6c73486f102762304412831111eb256c49d89531a56421a460c46f1b261c5484384ef1d7a269a441c6bf0d1e0a4485f8ed081d703ac76847eb86a23ab2075ceb106210066387801901d60ae41404777999a007464e42818eee19bc2f58fc712461a7c28a835b014623d437289810ca61fa4470836305011fa617f8fe921161c923bbc5eb1f8e23ec3378a071246284c4ab86bd08de14b4347828d0626204c265882313da12dc735869d0ad6286c3038565038a4092075c70f057203aa189c88306210a0610d889b0fb60c2c14082eb06260bca39ec3530a9d03ae075870f0bd63f1c28a87e91406245c2bc82ff0e7a0cfc14787768fd303ac38785eb1f8e23c43f4891f05fe38e446e87eb06b60d8c48f82ff067e33023f5c56b0ae63ba450847e98e1e03ac47885eb1f8e14542bc87e9067e0a3c17f87778eee0d6c64e905519a51fa62bc86bd0bd63f1c28a866f0fd2428c460835b0fd523064158d0b0a5224423f5c5d10af21fc446085428fd317442bc852d11861fac10a827b0bee20243f4830f071e0fc4051843491e317ac7e3851511e21cf44be88f586be39ca39ec2ff0d3e14542f5866f0af223e44158d0b21d21cf4851836306b61b942a7865312ea375c4bf473d8cde15e417f88f910561ac432086b70eea17ac7e3851511ea09ec2fb873d0fd20cf424682b68e7b15e413d85f70fd2122449c8cb718fa1cf481385cb1d1d24e67f6905317f2324247cc5d10fe21fbc2a185e5036623d41ad889a91eb23bc46448f1920223be1a980f1843e28d2075c70f0bd63f1c28a80f101d5231e0d9823881e30c342ac88ef052203c42378a03122e15e419f88c691df156418688f712a60cfc1478579118f1ddc1ad8c9c81e319bc84280f1123d03ae075870e918306cc44dc21b1009201e7bf85e481d717ac7e3851500ba25e4501891712a20d4c89d86e511b6194c3bc405d8bd63f1c28a866f0d7a11bc02e877f06a61b9432586530ef203aa3bfc66f120225f449b9043051a14b4347907e81d703ac3bf89371b7e087c39e477f896e20ac41187ef0fd6201c40940eb8ab215ac2bc85730d52254c46e891f14220a3413d85f70c0e15940e290250b5a1dfa02ec55901d60d4c372864b0ca61de402e40eb920225f449b80eb0a5a220e40988228ef30d8472f405d8ab2017435b882b10461fbc3f588071026254c3bc88c690271a3c7b648078a5a166c2f288dc8fd7230c48f87798ba2179202ec56b0af215cc4a9891f14221a3c1888607104615943bc8c108033017400c89a289771afc148868f09760c4200cc01903021c3a3dcce651a151e4e14c80fb06120b223b5c6070ac51d7e35f82910d1e0c445c184ba8ebb17b40058e548bcb09ec60b45c7836603bc16641818d8619bc4ce846f0302171c3ae860f21460d8c28c85e50cfe14d435f835b1f66430410d8505120a173419f828f07e213a43ef87731e2a11d44d081b30f721e523aec5e50cfe1b0c465835b218212ac48245c788de0604361899f0b8e232c30790a30a321d74265852913351d764cf85d10af211bc33785ed00160d6c10d85cd07e21d7427487e10fbe1fc43e287e70a86124c35b81b301de0bd417f82c512091d762bc85050852241419f828f05fe1dda2e3c5d10af214b435f866f042a09ec2fb861b1016202440387a90fce))) (q (q (ReplayFast.packedGroup 6 0x41023fec66f141611bc3fe4807924e289425588e48f73161c050801906821ad43d7c8350872206c47c46b58cde1b3c4d785090ba6281a2c3d0c30142006433783fd09b2161c23684cb0d1a1ad445788b1144a2ee425d895b1036239413d8c8d132a37a41aa8fa118c2334450b83710ba215e440386b28d6b132c00c83410c470d54668458793da279c87b89f087fb028400c8dfe82a70d04509886681430284300815307fa1b0c288902f0a2222bc4588985029a33dc6ee8d4486570d2c6e940a18b0e054c28886010656220c26c83fd0c46132c050830d0ab232ca311d02f13e1161e0a986bf0c020cac44184d907fa17843378fc713e211b4265868d0142256c17d829102060b5c3bd881717062d4c2c38ab884b715ac716415384b62f5c1fe832b0bc22f8435a815308de1af426c866f124e26144f882ff103a132c346851d061a256c5a986231b991ad61fe832b0bc218043378fc7130a27c440e84cb0d1a14744ad82fb1b9a1ebc4118bdf0d69096e5eb83fd0cde278c23787b904b61ff45f6c51504a91ff609f86bf124e27c4472828f067e361c346851d042a1e2c85d8cf884b70ff419585e10d86206c2a985150dba192c32787fd1c8a096c7f545538ab20c3435f84d90cde249c4f8855312b60cfc2658b531a4d1ee619583fd13c604fc5eb85e10c023f1c4f8851d08c618b42b582550a0a1ee47854be1941625e45ecc51506a61b8a4f1ca0b02a71454817402d8ab20c345b08b63062a19bc65189e308de04fc619816702be401465c8bfb02a6123c245802d195a12ec659895b07ce39e41d449e38ab21afc48b8951051e3e3c3c0878b063d1abe8728d8711851aa62c38c1e87fb180419586af11061364361851107fa1aa4050830d0ab22d8c6598d450996222444589751313053467b40a190360282441c5251b8d0ff635783fd0d531aa435746ff8d9219bc4ba84cb13122932357c6b9065619bc5eb84d917b21abc37f830d0ab22d8465984cb13ce24444a5850921e11bfe1958bd717b21abc2f0860108c60fec4f186ff0146036476284cd00ce403a37fc4d912ea220c2658cde8d5f1784300866f0dfe25e44ba851d1066132c34688250d5e2f7e2318dd497b32f5c19585e10c0219bc1a084630c5a15ac12a85050d9e20ec41a87e721ea342c4f34bd7865637fa441c72706c9219e44a88991c7e3e84501437d88c6448219dc2ff08da1a346578bd310490cae382866f11060df445788b1124e0bfc433851107fe387c4f8846d0d1a32bc4128bd3130a05346e9832b206e33dc37c833a97a7344c35f833f051e2dd6886881690cf220c382837d0d86219c5eb898495cb2d4c189486786fa1c14505846f0d7a220c49382ff0bc219bc14780a310ca23944d8878b0fce3c546578a1f13e214a47cc4865867e0a0c10d823d036611d43b78d251ed10df644186010d860df428883ff1c3e219443388250e2a02841ff85110bc23e4c572886d10d238fc1d1897c90cf0ffc476814d1dfd21961be888307fb0ff4050440185fe3c6c65788d887fb0d0428883ff1c3e178430086c30cde1bc42ac83fd1c7e1b3c881851110ce21941d1895287fb20ec87f87e7195e252a1bec8830bc2180433783fd16ea0df419e8345122e240442c885d0a12087c0518ea3100a03dc48f81bd080235425bac88307fa1b0c5ba833d068a240410f80a317a52dd644183fd10761f9c361866f17ae2dd44764bd78146087c1a78bd381ee3faa5e7c33d068a03c44804b858fce11244764b758bc2180448082ff08c614a47cc91170d1625fa572c33d054d284e87c895087fb0ff444183410cde23e441a837d86fa1b3a47ccd2521ea245c78d88da87fb0ff421c48f588de142422d4439868219bc21c86cf0a12440c4a84439906a43fc87a895087fb0d8c1a086010d8619bc1fe883521ea0fec5a58f3909b2279c2658b8487fb178471f86cf0a0a14241fe8a031c02086c21c8d9891db25d48758900910701dc28882548d531c9c050c5110d52149c0508e4890d7222c5fa89e88fef0d946fc4737829a0d7c770472786aa0a9a378c5272145088e1ff85111d56377423e847f04461732354c5e108c63b3230ac7e70f8a19bc24986b3060603ca267c56f143d0e363378f751cd5073614d834b0ef101de2f182ab0c021c14337835500ee028c153838d11b6225444c8a0b1126225c7d080d9140625e42eb904f042a0d043668951107a20ec41a88410d3e1fc43b087e71a4a1c6418e8641052607342b5856f140a1dac7d384cc871b1c14337837d071a44441be8355054e028c45788b11f42133c26589f108c614a489044cf88de178c33784632242133428c838f027e12446d38f0a871b0e34382837d08de0d54153866f10da21a47d088fb10761f143f38463224644842948974899b118c1fd8430871b0d541538ec51b7e323c31586f922410df62828254854f0a0c13ec21b0fb5095623183fb1d1d0686296846f0d7a19bc34782fb09760a44265875b204a27c441181c50d3a12dc735856b0aca287a06cc3550536087c7d888050376100203bc3550bc6180438286c30cde145c13380770996036444a8899141626744f385db0d3a1b2c41e87f1033225440788bf512f2280c1a083971afa331c35686a90342445a0ccc66f133a176c365883b0fce0bec25b856b020e280c0bfce6b054d) (ReplayFast.packedGroup 6 0x15ac4068f2312fd20be0a086b517da248a3f4c1c504a609d41ad82b901460c2c11c479b802a19bc4c3892911ce14541ad80a30fd1115611584550f3624040a082ff12f21a24337907910921f9c358856b1dd225fc406ce6b057225f23cdc64902811ad634486bb0d691c7e3c5880c8c931a2435d866f0e3e11bc3cd828f067e16b62d686491c2e210c406c8491f091ee66d2882f108d1e6e36089230c0a147c09f8f1d09e20fc43ae471f8d121aec48b86b585fe0a3c19f86b51f0616b62d6880c8d6b0cfc17f878b0f3621246c38379031234d222ac22b002a261c506801512520914168828f08de1afc337813f1b0e1e2c78a86b48457430c0a042139a423c2a0a0c015042608ac22a8a1b1f2219bc12b8927145a0bfc34485c90ad615cc0a042578cde174c38f86890bea3eb47448847068a1c5412b89168e3f24a487388e68d6b28841e18f0888ab097422a8a0b145a1a242fa879084af1424365422b802a08ac35a8213096a286c39382568d6b33945164257802a12d450d866f0ba6095c34485f51f5a3a24423905b0e2a1b2c28487b884af19bc50688e70a1209ec2fb845d0ad615cc7918a208457084c00a84b514361b1c14c8213002a1a94337872704ae22bc4588a2d11ca3eb483a8849142e1f9c2f386830456353c50f90e905ea1c7a12bc015081a19bc2e982570d6a1eee34485f51d1112d600a866f08aa282c45788b1145a1a242fa879120b612d222ac61308a91c9e1a5854e8d6b0054206866f04ae1a2482d8e990f71095e50688e70a12095a22ac3410d6a20d467e90f51f5a2832109c01504261c9a12ec341067e249a109c3fb04ba1784109860301460d3c07b8d5084bb0fec00a85e10e1210345ab836b171a2e3c23186031c8a097466d8f4d08aa11345f387bb04aa12f43948c1d1bfa06445e8816518752d5e00a870905063912109c01504261c9e5138a070e4e2892572c6051b89084e1fd8212880325e44c28d09130d084e00a84010e12286c363834b0a9e028c82f8dbf204239242f0821308c6180c266862d07d30fa47e24a1b92f226144c387278d121aa628f8e98880300543378401144e281c512868906821424367883519fa36940f28a1b0bfa0f0c25788e089cb181482444b59f42285a200c3fb062a0054393836b0e122e345c782130777180c5c78b8d04bb097472242138bc21a9423186031c8a18b47a6820d089a12d41dd83c319fe164a050ce4504c6392200acae50142084c20086a909ca228c26c8559061a00543378be108da132c5ab8b5317de2fce1a9814d0f3d2fc6361860f1b892fbe4808313126d2b96050821308021aa427288a309b200544758bef00160ff2475c6bf0ab20c34337846d09961a346578b53104a12ec40b828f11ed228e26c8559061a1c3c5b28b611966132c488894b11d627c2272c6a909b2084c2008559061a0284337892312ae27b423684cb16ae2b92200c213114600541ff80a10802143c27285eb20812f864ba888911162f825f7c91109562362272c01507fe084c45180a10802143c2f58df90df213ec3288eb2880319bc387881b17ae10045f7814d09c92fbe480898521ce2322200c8070682174c4d7883d107620d442087610fce349438c84011d9e230a5ebc70f1036149423b8e1f17ae140c2828807068204ec3678de30d5d228e10980a112460bfc35489ed11462f664128cae97a70ebc3b548a3814200545ec88a511462f4c4c08be186a6374a5e9c0a10d5227b4346846d0426248c3378bd297b31a7c37fc70f05011aa65ec80148c4726144ba846d0dfd084e05090c30e1e0054311821317b214446fc8ef509b225d449b84cb05f6040c3548cb297bf05347704bd987fe144470f4bd7903614944418e1f14263a542f8850506be25fc4c288c90ae62ae613d845c94271a74292870091e3132c66847f780e23bda311c015062a0ffc288821320ce3a3c1f28fc50fee0ff6361860f1a8d084e00a82130d3e0a062938d6284270284861870e80bb0d042658622805b32cc5fd848d195900560508019005a005410988f107fa11bc35e8559061a19bc1408b6114262ae402e892711ca256c73b868f051a204c8128a1f1046071430384b70d363b7202ec0a1205a01725c1c9271e42256a55cc361194d284e4c2902d0efd23c62ac830d003219bc35c8b610ffa174c478846f0a121b2c41d87e7195e37fc4888f211295278e4808f21126d23c635c855912a2245c475c68f051a34c41a288679f0620ea3fec6b90ab2248c4ab83451f1e20ec35a45878bd62f62109c0a1003200b400a82130502161c22489848b0f028428a8e7911e10ff650585eb17c10a060508019144a40b41404213803219bc10985d31bfe0ff428486cb10761f9c47588ec87fb23ac4bc4213940e26042848ef106be338200ac02d014219bc861801507fa2614512895b0696073417d88e51cee084c50f43fd802a00b405083fd0b0e25e423785090dfd1ee67628a028b0f0d2c0e6860d20c90056861802d014200642a98979130a02844c0881b119217dc13d869f05a21b0c33785d30a120054365845d107615ac2bc85730fce25f44bf8caf19fe3a543b584b512e9154e1a59050805b1ee42c380a100321b0c3068dff0ffa154c2f585150dc60cf401645538aa6282a3fec0a1003237fc3dc858710361ff440ec5eb0a2a)) (q (ReplayFast.packedGroup 6 0x7f400a886d10d2240414690dd10921fd40f285190be217f45ae84fb20d2089c464401584ae07f434480eb067a054c02e806b0ab20c3400a866f052241742958823062212041b4831284af03ac19e8153002a261c40e86bf002a01744ae868f00d624a41468153022e143c2ac830d0e1a43743c588ff136204ec4738ddd0f1103ae0a981170a1e0ffc2f5805d00d6156418680150cde1b9432884fb0a3203ac35d868903fa3b6c376884906d22d2465284811c2e0a444f140eb82a6045c287879f027601740358559061a0054337895d0b0e261c64e8b4704ae12040754117802a01740a984a5002a01740358153022e161c19e85eb03fa115435a828d12f20eec3dc8515057225fc371897d0d421dc43864455802a01740358153022e161c0fe833d0bd6240448b845505221ee428a892312421b9477c864b123e1dc6296825a8b0f24a419f8987094b14542c38dbf1ce63c7c386411782a6045c1a9811702a601740358559061a0054651870d192a1b041b68b45044a3faa189cca70db6329212bc01500ba25740358929051a054c2ac830d0cde2d0c40983130ede0adc24585151939045e0a9805d00d6156418680150cde045c34481fd04ae1ad4146897907761ee44bf86a1094a2d84406825b1301129614684a50d121aec38686db04b643742d1884903c912966518b4304b61c3212bc901122e0a44237852a83fb01ac02e88f70d6a24da08bc15300ba01ac2ac80150cde22dc4598929130e2574506828f0d1e11bc194877b0f32209440e82d70e1a1e6c8578379062212dc3098245017607e408b90da82a701ac0a981fd094a0cf410f85ef2032095c4588dd284af0cf41a2885d1ba507f602e806b094a19242ac80150e120c340fe868916c22d9433782571416249c2378f21109241e212bc15300d6087c02e8559002a1c241868b6716c22d8c7a58feb04ae1ff2324c8f7068a256a252c05d00d6156418680150e12328c1a7815283fb0174035830d0ab200543848b6116ca19bc494895d145a2834347828d068a14242378e1721d9054e02e806b061a156400a870908c219bc0a9877103f9118624c84cb09b232ca0fec01500ba01ac3378929130e2574516833f2265054e00a870900d6017433781fd02a624dc4c38901130a25e428483450c91054e03581530d6a12944938461122d054e02e801512ba28b42308a0c80d723d40a9805d002a0d2c0358dbf1d8a447c4178275114a3d4c44f48f5802a017445a88b902a620be2f78c8f1b7e0364132836c8fd3385c6c98ef28b5b180c231863084b711bc17d86890d7619bc83e9025104a071412d84b68a571aec2d644a580ba14ac4a8415380ba0054861870902a6126426584d91d25054e86184a500ba19bc0a987718ee22e3c4ba47718d122e3c4a589f105220d0436bc7f92099192617d82510d9e0ddc41a827519fa391481989808a571a2402e866f12b60d0474c85090a321b3c41a8cfd1b4a3eb44aa8f9912ad054e00a90c30e121294344805d0cde0da450d8b8b02a6129c148907d096b211c83c44a78872256a0a9d0c300ba054c50544a5802a261c00a805d12ba19bc8618a2d068244ca230c66f11e91006147833f0d7e0bfc34684cb08da19bc65788250ee2205c23a852d0a5e2ee45b881b31432288438686d70b12152a1ddc68911da3dec746432b97b20ca635f8d1316e907f6174833b0d1207f435a8927122e146c74c42e98e12136433789f31252261c23684cb0d1a0bfc35f828f177243620fecf7b08010506470857911b903262fe81e481431454064405d8142017428a8b56819320bc2c340a1814207f40a0833b0a42050405081fd0676132c23680150d120174376884b10921d843e687e7094e23b46578d0b01fe1ad417a856b05d23ba449085731246032432442e986d6230c17482150bfa1fa2064c3ff0d8218143ae40a183fa01740a084d9002a27cc49484cb05fe02844f9858717e61c342958a0d0a3a33740648cb08143005405041fda186017600a814100ba0a840fe8329002a0cac29084cb0e121364675852b075f0534734432b922227c417f834504a2262a194c70909b227cc516892909960bfc1a28cdf196633444bb8d3905be0ca46308c1f030a30fa0fec05d002a1c240a083bb0d120cac1fd8521099611b41a5854f0d120a8426c86ed19d6212429587cd0fce05342888821094a129c6578d0b1d561d642e083af01fe0bd42b586510cb2158c17782c703fa077a195c889111627c419586a913cd0eee00a870909b222e445a89f309960cac4f9852b141a1474675405d802a1c240a084d900ba028419d84cb17762ef466f8f4b06d50cee48886b512e9028633789f3130e0cec494405d802a1c240a084d900ba0dac66f84cb13e225d41a08355198501760a0805d014214441ff86c50c223a3c8338d4708c23f12050c0150e1214ac50d84b517da0eec050836a97db281c512813f0a3e08aa02ec0150e12050426c89f3145a01744c34be78a6a19fc7924be19a4a17345e8c211064105060a08b8f8a2234423c4c6c50c0a351a115c3410f1105060a0851504562d5e1a985eb002a1b8c417c2550e192036344866f20b240b44be4455802a184c386881c8457005411586130e1a20740a0422b8456050422a879b105e05043cd868912020bfc33788c90bfa079442487e70d62) (ReplayFast.packedGroup 6 0x27c48282ff067a2674237866f04ce145c4d386cf106a07f449d830d0d1e15720fec015013e241417f833d0cde099c4d386cf10761f9c657899b004a0d7c5a5409f86960092046c015133a11bc35e89a9004a19bc046890505fe027c0d088031a5e4144465899f12760c34296913b0d1e0a344098461134640943fd8823133618040e289a1096e1a7476e409f920a099c28b89a7068a32fc6dd8c9c811b00544d48025011a06843408c76811b009414d8015133a21bc3378267134e417c078813b1276230434782fb104a1ac42b58107133e39ac2bc89a11346181c2f1809e804b00540fe896912f2009404689010776161c2d185fd0bea17e44648531130102360468359068d02360fe8347002a25a44bc808d004a19bc2e383bb0b0217f42fa85f9119226044bf847b1e4616244be45c78bda1b0400a89690d121b9c33786810dbe1c342e385f10bfa232410d847b215225f22e3c96907ea1aec0f2859d10961464301857512fa427c75f81070742189470645758f6e1fc429685d90aea39422cecd8f0fd914c64bf85310d4224dc146825a8a633d1c257897d078614c44ba4587802a16064b48689094f079422ac8471b26147c3f6434783fa00943738a1a83fb009435a81fd08aa129c1a38916894f129c1ac81fc8a67162479144a7804a07f42538455068f141c23783468a63146c6fb450f8b1240c42a444a78d6a245c3408f270d6a245c22a86890dce19bc38684a712a20bec148842311b617f40f288490efa1f9c16a84b7195e07142b589e7038e37cc50244238d02177c37285050d821814141847b0846280a253c6b5122e1a04373870d0bbe1b9428288971126226422a86c10d121aec33782990016446c501852d0bb211ec46d82150bfa079442588491cea15bc2c08a050fe216cc3518f0707ee0fcc3338819094b0a5414987110e8a06d223dc5d9072e177c360860505061d7410d83f11dbe08fc0d980911ee23c1a22ac6b5002a24141ac80150d6a24143408f27002a267423786b5120a1a04373870d0bbe1b942828347827e147c78e84ea83fb009400a82670cde1a2408b834703f90ffe2ed8e40868f19bc00a868920f204fc460884683fb282c1a085db209a39046d48efb12a2236c50284af078614844f34117802a1a244d386a91339009600a8117004a26a4506898703fa0d643ff892883fb00544d483471a5e28641cb85ed0dbe1a0449482ff067e07f21a3ca0d002a26a433783470a6625721a3ca0d002a26a41ff8929067e0d1c19f870d002a26a428386c1050618143ae8edf036611d486a876e887326a477c8c9d14323fb41cb83ad198d0ffe38685df141a00544d4866f0d020a6409f831388de141c84387df0f8a34b450c83970bb23dcc0dfc5c709290096012835b022d060648289a30956232a045c4d90cde3c5470b89eb09962d4a012c117034200543378d2f037e192c340808b011a25e44b4897d03022604012877e830317641cb83f50c02177c6e485190fda1f843f887b7062635f2045c6810c96022c0c0425792a63c8448f42279ede0eb41f2862c8303156418681a11a5e0054337822719460cfc482853311ed022e0d08d2f002a19bc1138257034234bc00a8181011611ea1a3c13f210e37b43574181802a06044d1425788de206c69786010bbe372437185190a0a04fc27582570fc20cfc3f887b7120a247c6be83f5072e1764189c56b1ef1095e3578ded09d5089e00a899d122e280c17f833f072e07f66518cc91fda0eb20dfc1171e4e06863828018822f00543378267022e0cf40d08a0d130e440451641a1867a0d540d0801504ce145c2ac830d16b225ec33781bf126e24048778984837f0054337843912b6269c50588fd0a6106861aa833d002a099c33781a1037e2614367883b1bfe2e120dfc81b002a089c00a82670cde1ebc36741a186aa0cf44bd801504ce19bc0d08901130a25e44b482ff22090686387833d002a145c13381a1124e269c50581fd0e1e178c1b1886502c604fc61c41a18cde1b3c0df883b106a0d8c10d82830f2a43d448b8a0505fe0a3c297868b1f05045e00a851704ce045c4c38709145a0d0466a4117802a145c133811703420c342ac8c9d04ba24041a289848343068412e8bcf1309068600a82670a2e2ddc3618cd50e1e18042f181a104ae240417f8c9d0eee25dc2658975169634e404482df17c9095e00a8267037e089e4d38a0b03fb167447241bf8cde1b3c47c8834834318045bb86c321460d8c82484451c0105062ed9034822f005428b826700ba045c0a0801919c20d9436180150c1e086c85483470682129c50581a1142d054e1058ec68283017400a851704ce01dc30086c302820d946704141978a41241418edf192606fc1b7837319723b1c632411782a6006440d81530d861a7c00a805d074a145c1338ce101d632e418482df05ba308c63c81171a7237a403880c31926414c5f58cf10492050208bcc65022e0dcc64990211d01054e02e86010d861a7c00a83a500ee38bc2f1851704ce2f140758cb905be308c0a98c6506e6324c3d18e8082a734e40678a2e822f31040c28c6481d70dc41b78c65192637a403a80fb026e01ae1d68c0319d21234673405d802a145c1338cd500ee1c3a00ac153022e2fcc0a981170a1e0ffc2f586c100ba01ac2ac830d01d60cf412b86bb0d12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143e28786148abb343400c45318d3a14941b281d688b727c422d894a8a1f1ccc24883910e21125e24b893a896b00544b489850a1a188a24bc50d12b511ee00a866f12d226142868a4c88f3101422ac4fb02ce140a0ebc70103ae1c0a173c10901d906c629284770d3e1aac261805302120b9c0d88030883f144c20f865300ed0eee0a685131a36424437c86e10ca2194c1dd442388ee1494281441f8a260eec32880768777053428983390b9614021c5c019029a34321a3d03900310cc626c88f112e90b6e6dc8a1084b733fc7a389271b52248212bc5131a2108663408f668427149c50741fd8a1a43fc72741d78c021c3a0ccca130a4a1c3c300858e82ff01ac35740ff880a140a04fc5270031022e17a83970cde1ea43e28f071afa06cc35682c501de125a035c13b1a19009626c88f113e5006600c868901fe045c0cc806b0bda006434480150cde254417d81d7122e009446d85fd03ca21243be87e71c6a32bc35881c5038e279c2b58a050ace05fc62d8e591405009600c808b00d617b4012821f06a21b9c04f8d2f03fa3be204fc0ff033201ac0128351013e19bc89a847b140507f63868165050608fa0ebc0ff033201ac2f6802506a20064373866f191e3e541b684230e1903fe045813b013e006434480150425022e0cc806b004a0d4410f85ed2032002c04f80190d121b9c35d86c7002a19bc769905f0eb20ce4386830d0ab2194c145865b0cca0aa40eb81fd08de0fd474d87b90a32146c12b82190bfa079442588490aea1f9c35984c9011617fc1898e7d078627a2045c77d12aa022c16b80ff09850866429821911bd095e10f86c705062b943028cef080507f6012806b06a2087c19c865b0332417c2ac80190dce3b4c38687590d1219bc48b895103fa236c2fe81e510921df43f38e350d6207140e3856b1c5a28120fec89906a2087c2f690190016095a0ebc02500d60d4410f83390cb60a2c32980190dce3b4c38681990bda00544ce893b0f72268412d83130a5a267a0ccc025043e01ac1a8809f00321a2415083390276066400a80190d1201ac0128351043e0a8419c86e703ae07f42a785ed2032002c363866f11b6245c2fe82ff03ca21243f38caf0d62279c2b586a502fe280c33f8be70a96382423c81bd029200c20bfccaf02fe279a109c199133907f61a8821f05420ce47be85ed2032002c363868108523e5467a816102ca1c340a2814903760b2411f803105b618841c58d5083af21c408b889883430f0c35086091cf9066683c851f0425045e22a9078813f01ac00c8689004a0054337850506a210a477c809f0a0e24144cf82ff20f221243f38caf1cd61ac44cd85471341027e012821f00d60d4428280190dce01dc3298333067217b4371870d0c96406477c842900161b1c00a899d1132245c50182ff072e157c2b5856f028a052450285ff0ac638b42e683870062075c198406b804a0d3c08b809f002a145c00c86e70e12099c5e18689004a19bc0cc821f00d6393c49382ff19720c342a788e519ca17f42ce4199822e005400c82670d120094337905f0276230425a4117813e005428b80190dce1c2413380250cde282c727883519fa045c1a78cd4822f225444c86890d8e0d1448b905f043e05140f28fad1b4a17f45038a0511b6178c8318218813f045c00c408d83663dca00cc019069e009202ecf8f1075006604680250032017404f8a0d125206844ae830d03320a3434782ff0a0e0fd423786bd0cde0d1c09d90870fbe07f43be87e71e423c544f98e35096e2d8451081c50ad637cc3864347801617b410f828d0d1e0bfc00a866f1da61d6419c870d0daa0d1c50c86550a5a0e5c2ec809110261ed420f43478cb622d445c825711ce0c4c6b88a20862717fc287425785521b1c2018ae4833301dc32981988343017404f892905fe283400c808d004a0a840cc81fd13e61a94150850707ea22d445c821f0bda39a467a813b0292421c3f087f10f6e394450c8be7037a332a0ccc92905fe141c23780150cde3be421c8a19072e1764734813b210e3dcc3ef82b321bd027e02e8019011a009433781a120a234bc186855916c22d9404f846f07ea141c10f85ed1da604ec84387e10fbe1fc43db8e5104ad027e2ac830d002a280c89a85ed072e18041138cac80bb023402e866f004a00643408a0d00ee066436c829b013d07f628e8caf1cca1fb20cccd9d1a5e3e5409d8a190bbe321c513409fa0be04ec18940778dc23744372405d80321a0401281a118ed0066046801504ce145c00c805d0e1228b4494834519a9017600a851704ce0094337805d0d7a11bc078830d0ab232745ac8cb9194a192437c821f0d1e32d40358e4f124e2e0c14687df20fa1bd4843406b88de1af441d88351c2e36f414589f7210d01765058917068a03c417f830d1939006600a8267011a0094337809f003244645164019813e009414d80150a2e099c0468779033207f402e806b003232e484a87a11a72324c1b98c6480d7009400a826703fa009414d80150a2e099c03b8cb9212a34e463283731926393403a80fb02723c1403541fd88de0a6c33782f505f6256c2ed86cb107a20ec3f887c51eea39744a94199804a414403b8018813f009400a8267011a19bc5068a0b0bb61b2c41d87e701e2254417d8caf0332279a046c08d002a26a40128353002a) (ReplayFast.packedGroup 6 0x9435281d708ee03a4261805318b60b7c08482e51ac2325c17f8859124e143472788351a4a1abc09d84230b9610242058615037a06c2012c905134e232c17f88151f561e2c42182750ee6210423a86cf0366141476f8e1e804700642c780191dea009433780231272027c38480eb09b212d41a0858713e103ae04f8025004624e400a82190cde03ac4c289870a1a393c2ed883b1b561f9c4bf8547096d03ae04f8023068228b4012893905221afc38482fb0d1e19bc1b48b8b194e425469c8c5706e63224726813901f604ac66f8c01183a120c0c68e1710921fd204fc025004603ac26c84b5068227c423684cb0682009449c8019002a19bc3e184bb0ebe14142968bb90df241a484f8a16804700941aa80230e120da46614023804a03ac25a84d906aa19bc01681d10046334426589f12262252a011c02506aa03ac25a802d03a2006436280150cde1c3c300809f004606bc1cb85e30c020064362801506ca2da465d8c5b1d4e19242938f4d08a1008e38785e3020e427c854856b0c4e008c10890d305160c743c588430fce210425b8e4f12b5027e2f1802506aa074426c80190d8a0054337821b050642a411f8649035e027c1cb8177198a2ff4265848308b5074626c80150cde125c28689f108da132c5b884ba81d7009400c85670032009434e852503ae1c3c37b80eb06c906be3378a172262254a075c5e30a4a0d5410d82831c6e08fc67781d102ca3432016c0150cde24ec4d3913312d1009600c858f00323bd4016870900321b1400a866f004a086407584d9035e196c161839713e228b4265905b19c628947b785e3044e33b42ff84ce835f0d5414c83a51cba3afc08385e9213e1a0c0d786a3060e0c241d08595004601e414390d281d70054012821900321b14352847719fe196c1cb8355005a1c24075903d19b2316c1d683e70a461302075c02d00321b14352847719fe0054012821906aa1c2433782db072e022c0758251064e0d04516905b14490c9e4c0905b130d094610d85e30c0a0a0c113823f191605c41b98c5881d71a940758ce119ce32e462d83ad05be0f9c262408b8c460062012c355005a1c2400c86c5002a19bc19384d9004a0cc466886890996330c4f8899b1112143436785db04a236ac7448efb107a20ec41a89eb0b5217d428c87f11a4a1a8c18e832113da21ac323813b01150c9e1aa802d00321b1423b86a519fe04f63378015027a1a9400c84770e12330c1b582db072e332462d8f6f075a0f9c26282df04590b6e3378a17143214342ed8dab05b504f638489a9133e269c4b486891c7e175c744883d1c8217d43f888cb1346086c837402d8032163c016409f89b2333466384cb072e27a2016c0190d3e0a0400c873706aa00b426c86c5002a1a7c1d2866f0e1e18042f1809f027a08641618a17130a27c429683970bb21afc23684cb0d1a0c9c28284910f8e1f043e487f10eb620b46be8f07063232bc2b5856f03660bd450f82c50ed6058462d8c3c864f22c445786c520d614ec10e8dda8587005410c866f068214344ba846d09960e6209ec70f0c02027c34f81d700320d543788737005a1b1400a83a50cde0b0c1de83270a1a393c09e883b12ea25f43e2846d1dd50c9e26c8a1713e20e5c2658cc518b63a9c1d68465089504f610a8355005a006436280150d3e0e94155866f0a1a393c2ed883d107620d442087f10f8a349438c90e5063a04ec3238641052a0a4c1cd808b113a27a4265813d0a1d022e3f387c50cde022c6be838d195e0de41bb856b13d60c9c5fb43bd8cde2364472850d1c9e171c89542c3802a25a44cd88cb133e269c23684cb0d1a38fc41d88350f9a1f9c6928d0b21ca15ac2b784a917a6268210cc9690682269a035c00b043100b600c8525214611dc36280150d3e0e941aa806b11063a547bb85b50b8216fc2de858d1c3e108c7b3816502b60584120823f058626543fb83ad09c608b4016837118c21ab4633422d99a2335c3568ca280d700642c781990e6e149485186c5002a1a7c1d2870f0dee08b427b8d0d0296051c3118405002a006403585e30a4a1b1433783bd10da21a44be88fb1b0a20f441d85cd0fe21f9c10e8d7d1cd615ac4bf83c10ed50ef62f180190d8a0d0445788b11b0a173410e8031077a407c22580c71ce113de116801500321b1434f83a50a4a428c39b858f033201ac38785e30dee0d543378d110a0a157409d814b028e059427b855f0b3a43944c2897d11f6176c41e883b10821fc43f387191afa3c1c73583770ad606cc4bf8275064e42722cec78d108634943f888410f2e1b3c1bb8a1704ea176488582388abf2324472885110a6393c6c28be1106908b600a80190d8a1a7c1d2852521461cdc2c7819900d61c3c2f186f706aa0a6417a859d06e20dbc2ae855f02b613dc0b082c9058a193c2e6822d0c9231141cb865b92fa0d0450b46499ede0eb41f286308c471414688459d802a0064362869f074a149485187370b1e01ac1aa8d110a0a171c2ae813b0c4643944c2897d0b3a23ea311c66f0f16210c42086cf142e176404546158b96102420590190061171e33788e511ba393c2cec5db011620ea035c9691196267c03589a68b1f144c214406b842a0d0471f88351a4a01ac190454b8cfe152a2c3c46d09962ee425d45818d3a199a2b3ca131a92220a2afcd110031)) (q (ReplayFast.packedGroup 6 0x22a04fc02500ba060c4c2405d802a00944b4801d004619bc0bf8e6f11d90096012801d09b201742f6809f0d6a10044f9409f801617b404f86bf00460064337885710b624a4488868908da132c09e88c3042a17f40f2884b10921fc43e287e7195e342c180856b01d614147d9891f0a5a17647488e170b660fdc1f984a481d719bc2488f75071e396448f405d804a027c00e84d900460064362866f05d20974384833b0d6a132c0d880fb177600b62f181a4804b007426c8023004a1564475894b002a266c0118911067e00b40c1827313d900b635f866f13e206040bf910d00b9009635f801d09b219bc01281af005a03ac19f828f0306066446c846d09961a3465788230eb60d6c5b84199936212ac3c5912713d9060e00c8513205d03ae0d780230032005448288c30a2640bc7d989232136247a016c1af0046006400a82ff120a230c016836f0a2640bc7d98923215a247a016c0231222132c26c802d06b63342016c70506b6008c49181af118617dc00a890504f642641a3891e804b007401180190cde0974378802501d20a3c07581811362236401688e4830319bc3c588430fce2104657817f13e103ae00a866f133611b4346832a81d3008c00a866f120a249c488802da25605fa012c01900461bc412e801d09b2005433782f506020c0c17f885710b6241449388c3122214340bf846d09961a3441e883b106a21143f887c50fce349414a82931d5e3dd42498d0b0d5e0e3c1ca8391123e15ac09d85e90a9a15243288025046e08c407987330e721c446e7807d04f22f32012c22d197a1be407f401d804a007449b868f00460c3448082ff003219bc01689870d7603a407588c906ce17f45a481e510921f9c4f183110902144c65240eb835e03a6012802d130e1aec0118901003a24dc146868f061a0bfc00a89690cde2614384834502fe2d84433402d804a007400a896900321a74292802d1b9240ec0c1402d8032149434e8023004a240400e8937051a1a3c17f801512d211dc3378985068a05fc23d883b09923daa00ec025002a25a400c866f005a232400e89870d1217f40f288470e2a05fc12b8984803b00642928025005a2324352801512d200746e489810bee09ec84c808b92fa0d6c1a3401d80321494012802d11921a94011890105fe00544b4886910da11dc362866f130a06641a2850d02fe20ec4208df10ee61f9c38c898106ee0de42f18275003a11542e585c30812102c0e886670d0a06f40bc817b02ce08f41738e84803b09d417f866f01d2132400e86b30eee2fdc3208165118e0ad2016c023004a240417f801512d20064362866f043600b4075817f011626120bfc50d1c9d03ae4c38689107620d43f38cfd0d6215ac7748da512fd00b629290a2804b008c0128559061a006401680eb06ce329c12b870881d70064362821b011600b401280230ab20c343848369194d00b6012802300320054337869d0a4a00b40758dc9030205fc19e833f11ee248c4618513214a175477c844282ff03ac016802500461564186836506b63252075c02d00320094298402d80321b1410d802d011717b400590ce805b086c00c85251cae183c34e8023004a156418684770d8a097438785e31c6e0a0c677802d02fe11542e1808b19e641ac0de81630d0a08f40d5866681170064011830d0ab209742928e570e1e05fc075828f0506178c10d866f0a0a05ec045823d12b606cc3c084751fbe0c7a0deccf320d6058c0de823c82ff178c10d86c5168a433a075c023002a19bc482892703fa23da012c0190046009412b825c804b009400c802301d606bc0bf835b0d6a239c4d8878b0ee611d40d980190cde0bfc7f485131f5609d41478e2b144e17b401180151df210e48058649207a123c65d417f918624a42fe868903ca211c689817e83a30a8c15241af8032050600585ed027b1b140d240eb804a027c011866f01d606bc09e80fb0d6a28b40a088e6835f027c01180190cde06bc0d8c9271252248c2ed87ba827b1c2404f86a5003211dc01186c50cde178c30282830c5e15ac09e81af8d6a28b42868523011504f649389290a1a393c2ed883d04b61fc46be891e81d700943848cc301d60daa07dc8c3124e0ffc49440eb804a1c245bd80190d8a086c09e85e9219d027e011801513521ad448240258d4a008c00c80150a4a428c012833d04ba0cfc6e489051186248c28985f704f63be484c891e804b0064292847708f20092045c28f05fe11dc22a85cb0b72393c2ed883b10823a0c3b98719027611d41bb8cf3036609d470240258032149485186a5004600540128dc90a26060477c8e1f19e604ec357878d0f1634943f887730f2e022c48f90cd1245022e17f847506ee06cc13a8ede804b006429290a300460054337802501161c3c40388830a1a176c2df80eb206a2f5c470408b8cde005400c80230a4a428c01286a503ae11dc36286010bc6027c342808b01d60bfc14780e9099200743bb8b45193e199c07d82e513621c94606859d030a059461640e98d4a03a42618c5b05be358464b409f8bc6180433780150032008c29290a3004a1afc3628535013e132400e808b01d60bfc1478c9f168603ec4d8878b0f8a1dcc3f38f8308ea1adc31f81b30ad643cc24840fb91ca176c2c28e8281d7249c72788351a4a05fa04fc66f002a006401185252146) (ReplayFast.packedGroup 6 0x28ac306819f08f2193c751883521ea368c4c142e794561a04325870f05cd0ffe3288eb6852f1a04514419f8d0228a451584790d0219a4328864b033e277c4cb847b138a101420085270a06141409d8e4f106a349423088d50bee393c41e87ef0ec2149c30685d704f60ffc82285e508a627742b5829688c3124c851897308c2251a1ffc3ff1c9d124e3878d9e88f728ac334864b08f6358c6ff85191c8e26ea20dc51d1c49067e23d819f1456192c173c2811411067e51184790926067c3f69109027604fc82f896c833f142423c8ea3055619a428e89a510761f1441e87f10a1211bc35c839708360da419d84950922067c2be857b023e06d417384d4892f143419d8e270da5124e2848d2a8907439409d848288f31a0c23c8a148907149c07f4481868243946f189ae88f71a043874479802a1a0c4e3446186823b420e9c5690ac639f40e98596857f0d742a782bf08c111d6304802a88c7421c6b2817e88c3194c32590c888b709d46b9444997be1be4221c6530ca20d2c0a683390b96140a21cc4b109b110de4ea89df0ade276a210c4bf13ad107e4f089e50af22762205c3e107891006202852709f50ffe6c0825e87ef0bfc33886b087e71bbc419884687cf3a2c27643c183d240221dec3e7008201340628e0287771784384862e875b0fec231842c874b0f343d243a3835a144c4c443a19b22389c751439b9c42405a1ccc0d50e450e2e1a0838a872b086c14183551ec10e461fa85b2871b00544e843118cd60c44412838b9a261c546b685a10d99060629a818087071b1c57243818d8a433a1b5c6c51a890da633c8e9082ff19d40bf43678bc213321a3c6c10eb90cee33c8d7c86571c1482b432786a237820d6c51306a6053419c8653035a2082180c049086d0b6617a8f42856b1b1c6c641cb83de072a14ac35b054d0a4e34d876a85173d8c1c041ad8b721b920d3cea30f96390a013c6070a6a1a7436185291e460f0c0d0802b0b1615a40178027034e06b43288d4d1a5216e42a84287842a0c7212ec35b0bda1b8a06ec01501b906be350828a81bb06bc34780dd03ca17c46d28deb1f5a0a4417d89cb139226f428d89b30a661a841e18f23138e15a42b5866d038a12dc84182d4835f10141438513050e03746f585190d1e07942d482930dce01dc33481ae845b04ec07f41af89fe06ba0dec3db1ab9037614385ed05261b9c06e858f1e2e3f1c386822d0c6e19b433789c71096041c31381bd137a263c12188d107ea0c02116c0150d1e0a4c42487e701ba0a1c21485ed1e2e1b9c386822d0b1e1df414886bf05f612dc16a856b038a26f44e3852d1cd6385c4e484711be626ca116c1070ad6189c35882f50459037606e866f0ce2242206ec2d1061a21243f3877d108e1b9c3478291062a0a5417d84b705aa15ac0e282b501ba1ad43dc907d195e14b45a4891304ba24aa06ec8490fce12dc3be82910d1e0bec16a81ef05ae0c4408c83db05b2213c38c88471a261dcc484833f1b0e0ddc1bc852b056e037405d8722856b21243f384b70ad60a4417d82870bda1dcc2a581b3056a0a8e00a8908852b21243f3877d0d1e0a4417d84b705aa15ac0e2832706760a5435a8caf1232155c73582a312390a5642487e7096e1df4148868f05f60b540f782d7062204641ed82d9109e1c644838873067e0cac1bb829506f10cee19388490fce12dc2b582fb050e17b43b982910a9606cc48b82b5867e0ad2193c8490efa0a4434782fb05aa07143f382870bda0a4c2898ef90dc61b9432584b70ad61b9c3868e2d002a0bec4e38e6b13910a1e1938341050d0cc60ae90aa84bb09741b3432b8d1e0a44338833f0622126c2954327802a273a192c5e30c0a3eda189c6031b6d0b66024804705b10c260838f651ec106c62b581b113910c0e2df843486031afc2fe82150b650ba63388e3a85cf1f643a741af85221afc1928d23035e1e2c2d1881885cb1f9c38f42518d82094216dc5ed1e2d0b0e3ee8d15208d0a9617d82d6850f1a3c33582868547243c6f9891a852b02ec6ae4293867a4174148868f05f61c7c3be82d70f2e0de40c28ed11086213c0c68d3485170f0c263428785221b5a139c21b04dd0976350860b0ac9096e3fc8e8884af09d4836823a84a318443ae41b18d4208620ccc2910d7a04fc0cc90bd036108b60e08382844f181c34d90a0844717ac75042198a92316c6cd41af852213ec2808519027606bc37641fd8bbe19fc18941d78bea26e20e8c4770a4606ac68641bd84363d820d8cfcf064906be68a832483571a841e18f8d118a131a0d2c13b1d050666148813f0fc9060e35e86e910921fa442341818a6e16345e5413d8d46443a07dc5fd094d03ae1ac842081d3385c3ef84e8813f04fc35f8f130fca1e2c85d84f08117181436285e1044500962888f968047130c7f884c6803b18041d140198a22419a00ac0150032009400e8351083d0076012801500461c24045830d0ab211841a7801d194603a41a289f08117005400c82a1075d009600a8019004a01761a883ba804b008c00e8025061a156402e870f114611844f6405d802a00640a68e690cc636d2012c449002900761c5801580460064362801d004a25d4346805d130a17b40058015130e23b44118cfd019206944644015804a01744c2801512d2007401188ed10561fc404f8981219a))) (q (q (ReplayFast.packedGroup 6 0xd24454905f0536009410f86c7029205147d88d85062606ec1988d1c80ef0a6c30085ff145628741d78077141103ee1d18a0880ef17e4348851f0dce009414986e91306211c14d8d9305ce0d3403b836b02760cd42a7822311c6269407d89cc86d7141478589cc85cf211c28f8a2910662732149c5f90d22147c37488471b261e4419e83411452088c4e687ed13490a2e36290d684b736e44ac42598c8e18fc31c83410ff2096c81f86cc845b009401f803d0595078e34d860705260a2c2b2402586d600920d3cd5703c500b602483c0804b00b4173847904b2175c0d3822d004a19a4327864d12de272c09f834109023a0c71f88d10c8e0a4441a894109ca36f485183f10a3213c2188c3410621074e1c58e830ef61e640e9434ba1c225020e9c68f05220bec0e9402d85ce11e412c85d7045a0094328834b139626f429384050a0600b409d848111a100b6327864d00590d2e0d3896e85cf0d2c173841e86971a0420d834b04cd106e4c781a712de107c12c861308f208b43408ea3106a36f41a589bd07ea04fc20d84ed136614643878e56883f096401284790bae1ae40d3852d0d0219a41a589bd12de234410a85f7083e099c4c78ea307ea365220fc5790bae0fec20f85050886202c3d48f5d071e38a2221c5f70c36186413a845321c5107e2fb857915710d2e309822d0d02192c37f41d3a1a20a920e6cde31c7d069e11681d30d061a040d3834b13c2107c387822d039a1a0446b85f708f2174401286690aa62524347827b05f63e021a5c1a7045a073401284790d021c3c2a989cb11a241cc4a041a7937a08b43008681034e099c2f0887f10f603620d3c681139e069c116860108f23a8c41a8dbd0c9e14a44d9841b1b46263a0d3c22d0c02110c11686011f3611e40128ea310761f9c1a581cd0d0619a4325894111a2069c25b89c90ad60a4c71685e3043e417c7d38f63048205946344443845a073401284790ca2192c28c8f9b128223440d3851d139211d44d943ff8bc63c421ddc42d02f610c2116c36b045a27421c3c015131d0e0e1a0832086d7005401242bf857e24f2116c025002a08b2162c3411d110afe1cb817f1d0e3aba12ac5ff1c5a0eec0e2845a81bb25bc06e8940845b009434482bf0d02273c16288d104aa146423c8651225225bc1a0822d1e890b1612186690ca617f47448341075e25ba15fc255052f147c4de4255804a0054012868908f2096412a8341052d095612a896e852f35d471f42598d02273a12ac681139e0a5c32983af08f219a40128259108e1c5471f905b10921f9c42587f10a0a0afc285898f04aa272a15fc34b004a1a2437384790cd2194c4e1905f043e178c0a28149057e28dc1b586b11b220bd40d98c6305890dae2f1887710ea009423c864f0c9615ac2b789c10bfe38b46a8856303b20e1c01842bf8bc621dc43a802508f219a4327864b0a9e18141c18283127e3a7417d84b7006239ac2b583870ac6270214bc0250d1211e433485d71df5096669a802480570d0471f402588f20a5c12c8025108e1c542248ea2804b096414b802b004a0afc4b9851f1bce169c1b542bf84b200ac28f82be86fb06bc1e18e971bde042420142bf852e00ac6ef82591e32379c3fa85a712b20dac46a82bf13b90dae2848d030e2e3cb212cca09004a260c14b802b04b227340bf8443225220d428c88e319fa3c6212cc3ff134900ae0158a2a804b009414b8341005628ac0cac2c31411009614b8341005611e42eb80250cd2193c0ca8a2b139a41346d48959143a3ba42b584970f1226920cac02b08f20a5c2eb8669068228ac72088e2805700ac5048527052e11e40ca83411c7e20d412c88e31a4a20f43db87f1004a00ac50489cd0c02194432790a312b235b476882110b6204ec1b585e306aa13f44d285051ca109666928195052e00ac50483410ca2120a0cac02b0ca228244c18527080a0534281402b852e11e401584491d4620d487a89cc805727342308b4b13060a5c23c836106be124c2378461052e1124012860108f2175c30986830cd219443258519114e238c4ac837d00563a8c4d28a1d107a20ec1cb84630bf61a5c0e387f10f6e1d843c387c50a823f6c24a8491032a156c12c8571023e345a249c4491d4620d46de89032211118624984a508de0fcc14b844908c211e2252c493052e1124012860108f2193c2f183f31d4620d46de8d0307e235444c1449387e60a5c22480250c0211e4334864f137611c423089731b46391c4cb4461827e34ac27544498a1227321f9c51d13dd074e3258449050107460388f02833f1d2c3c2402587e6067c01289df138a17d40e9846120f61a440e889dc88c325cc23c868113ca175c44288870cd207947448847067a1c5475185051d75074e0cf802508f21a044f285d70cd2074c826894683a7067c01289df0bea11e434089e50bae19a41a08e411b523a2446a89dd1b7241ea012c46103a614643288025052e074c0cf8479144626940bf883d0fe20cec2b68a1d0a4207444f741d38d0228a423084790ca2074c0bf8ea31c7e26942828d19029a11ee1a0898283a7067c51185f503a511861f98a0883a720d467e86ee83a3182420286830ca2192c29181d107863a5c7c68db91bde0fac0e943f39446067c28f89cd052e067c2fa83f285cf193c3268f4a833f0b9c14b89cd0a12) (ReplayFast.packedGroup 6 0x27bc83b84af09724312015c027130602340158a148117009c4c183410115023645688a91f4227340bf89a48117009c4c185f50d2a079442387151c3a249468985d306aa212c3f78d6d1c7e08441848a1480d701ac514883f0116288c2e9802713060d0405086cc80d70234045870d004e260c03582110b6217b41ad825d139a38c469785050a26269450a8a0921121f840a1406b80d61e3c0138983063a0cfc16d8924811b1e3c0138983011a24944d888e30c1e361c09f8347080a2822046c08b14460754214850506ae17b42c790c3139a28244d283f500d6022c51188110f1e009c4c186bf103e050c10885a90fc20c242ba8a1480d7022c511802713061afc31d8645051e0a444928959034201ac18b8319011a28ac0d38a290b1e430c4e68a09134a18f465488e30be217cc8518347143a110425741a7804e260c1a0806a8343288c2e985d10baa069c514406b8c76022c511883f011a28ac07d8a2900d606840eac5d10baa069e50a82b9134901ae0138983052225641478925115a22a410a831b11c6183c1b1806b06ae0d1c0ea8d8b186906860468a2b107e022c511863b01f628a4013898305222564147892510221e743b1878f1156229c0d088e3214601ac21484f31a0228220d0c291051e17dc13d85e504be0dec1bb8f3304a60f640f780b30242357a07dc5d30d990236320808b144621346bc408b811628a44e685e3109a1fcc013898301f60cfc4928f170b1e430c3828a09134a28ac0468da50a3628744f78f230a6615ac19d8a1481f7022c51485e3109a1e3c013898301f6238c4d88287124a190478b80c9034103ee0458a29139a0d6c2f1884d0f1e1fcc013898304360a0c14a823b134a06cc1b48a15083a0e54515892501f60a3c7c2408b8f1e20fc0138983115a22a41a081a71c7e28540eb88e3072a249414786771e6a0c8c36785db0276269404584491411075e0138983068220fc71f8a150f1e22b445489b1050e249431d8fa10d9a176c4d241a7804e260c10a88e3068220fc0d381c7924a0e5471f8a14834f009c4c185a1107e3cd20d0c705145505468618924822f080479b40a18cea2732046c6ef0dda377c3fa85fd0d2628744ac88e300ef36e44f74027811a28540508a2906a2087c4568117146a256403b86970d3228744f78b4b06c2009a03bc117014228a41a8821f146a256403b892505ee0a3418688a9115a0e8c50486bd139a11bc33e808d142a0ae44d281511a0e2d2409d88be82a3023450a80a114520ae44d28351022e107451185d5043e28d44ac8077124a0bdc14688a9115a0e8c50486bd139a11bc33e867f06c2238c6b88a1d03c6009c2b583f30bca26b43f64117945622a445680a114520e8c50489cd011a285415c89a506a234bc386811701f71a1c34881fd1439028610f80a105420d3c2a780f10672238c515813b0bfa0ebc504851f1bce11246d940a1869e2564364808d142a17a403b8925043e0c341a282f7034232541b088e31be2288c30080a10d3616242f48e2d0ac63d8c4028e1a8143238c4ac8a1d038e069c638408d869e01dc492867b115a02844d285d9011a28ac0eb88e30bfa03ec5148709068a36a46618e3f1d1228741b688350d260a8467e89ef1bce3c64504851902a2101469440fb939a023451581d711c617f400580fb0e1a093442587b70fe217b405089a50bb2087c45688a9072e0da40d9824101220e8c4668a08849b379c6da8a0881f717b405089a50bb222b445486df0dc63b4c3298505027633d44e681b31ee603ea0ebc08d014201dc492854f061a256417b81a114561a544d288ad11520e8c4e68117141106865148709068a328a046c21f146a256403b892505ee19ec04681a114521c3c1a285e31c7e20ec42087730e323b9419641a180ee249410f8a3512b20a3405089a50cf614b445688a9074617b450489cd0d7a0fd4283846f21121f843b490870fda1a5c09d851907e628743ac8dc30341023605089a50bb222b445481d714520e8c2f68c770dc63b4c50489cd0ca6141467a813b0119075e40188e3043e28d44ac8077124a0bdc18680a1134a176433d86c7115a22a41a28df1168a288c2f186010b9a075c3ac908d0671075e09d814d1412396c28c8f7707e5028603b89250cf614f4296821f115a22a42f78dd3100a36fc0518a090366404c18582050ac2195435e872f045202845158a350ef2256418688e320420bdc12b8e311452175c1a281d7065a2f7463883f10eea093c12642578dee368a050c6e704ae0284514425780ee087c2f789250cf6175c1a286c71b52353c50e41d780ee249417b85ef1afe2fc430088e31be2288a03bc0250692075c4d28ec5142a088c1738ef5141201dc51481d7134a17bc511905f02760d2410f86c70ce63a8c41e883505261fc46de84ef0b4e353c50e856d04ae1172173cef51412112451441d78536075c1d78a08852720d467e883d0f0e01dc511834905360094235863f1af228ac2c187791a8225644718fc31439075e03b8a2320be04ec01283f5052616dc2f685e91452285428586731d4620d46de84ef08d611c475489ef0d4a1a744ac81d714550a4e82f813b052600941a482e700ee288c2ea905f02760a6c2148cf50366070450a8f7313990cc6041803085cf141428586e514510a4e5148463139901de03b88ad0bc6)) (q (ReplayFast.packedGroup 6 0xb162e285b7058903860708185030e298a07dc61b1b0203ea1f8c5c50b6e08ea1f2c5370a7607fc0f043db826e37a21d4c3a915cd0386553819114cd021601e853b0a7202140708030845b14dc29d820303c1023e331864f045a0b1c1648233011d0ebe5558ac10aaa2ad21d4cfc115c10e9e4408aa087370e145774395872a0f6c1ec8baa872b1d545db438d8a6a14e41d3438595c2155457c4383881a0eaa19dc33b17950dee1ea83db17290dae58381b916390da629b853b1f490d6e5c8853f16110d5e586848d15110d365288a57091a28f219dcb290aaa2ea219acbcb173a14fc589432384ae2be2129c253166d096e2e2866304b50c861f7902900e6041a18dc5bd0b6e18bc3198ba5041f083c0bf4319841a041a18bc37316d50c26528841517250c1e7e58aa285db2b040c28ada85d70af411f423d8b8a16dc11e42e7954a29940c58ac4858b026c12042a787de041a14fc07100de041a14ac5370a7212cc1e2429395fa14fc58e42718b7a170c33185b71f61097e2b7801884bb0f947e2425b9f520ce212cc6570cc614dc29d82ed101e209a12bcfd915bd09562e285b7047a0a0c1428d96813b170c2db809c847314ec29c823884a72a342468b30849f16dc327816f02e21b92126cb1316c60ac455142399f5e37720fec6570cc6098c13082ea811f037c04741e38e9a2ba4573836f15c5010e57c804315c5075e5bd81c796c60dc457d41bf95da294456980b502360e6a0d5c0e30831069630483c3205506561c6801882ff0fb4083415187d6381a0a5c0150031051e00a887a82870d0436840ff8d3a11dc04540a180c6019c26f408d8d2a38d2045c04f00a6131a03bc0df1dcd01ae23b81aa805717f403b40278bda0d4410f8e150dc900761ef83c4803300ac50486c5115a22a40e38a29011601ac28880190b9e175c2e98a15003a288a00cc02b141201ac28881c71452022c20081c71452022c0158a0900d6009c4c1866100320ff4492903511c501ae0158a090142071c5148027130626942ed806b124a11dc4f7808b206a023447186f112b102860138983038e28a40358925068619dc14789a50bb6022c0158a09080a149c0d28502811b071c5148027130626942ed806b124a3cd441d877d051e050a035c1c7145226942ed8027130601ac09d808d12b20a4407f80a11d0503fe0e381951451023645488ad005628240a3814b1b0a04ec01281c71452022c7b384f9139a428c0bf88e3106a34940a8406b86aa00ac50481c71452022c293802b141201ac32c80fe80d722a4456802b14120a7c4d28025038e28a403587c903aa11ac23e89cd0cea143484f8a15011a0e5c0df41d58d8a444c28141cd804a1b1423b85250d3a445421141c7805628240e3858f1249071e0138983051e0cfc0158a090a26273475a86690ca200ac50480271306344420089ef145611b4349852a834f144c12e4195804e11ea0a8c027130608541c1414382061a6417b82d6805700ac0a1851f145500ae0358717139a1fb44d28143145600ac5148151004e0b0c4c14143805628a40ca87051446071c47185f7028626941fd8151034e174415c8a148287009c4c1806b0e2e050a0e3c02b1452002c360806b0e2e009c4c18f4b134a050e0a189cc82a3009c4c1833f02a1069e13d8027130609c430e851507f106560158a2900160654360802713061afc035871705b6249414781a70b560fd44d28f4b139a238c23789b10f16385c3438d630a3204fc1b5825c834f37fc4f7847100d61c5c0138983027e0fcc2784195834e27344d2806b0e2e06520d3c02b1452273433e8150813b027421a41a18a5a175c6ca8e3e8057009c4c1834100d61c5c09f84491a66210c42086cf0da218e42cf401986aa00940138983044628a400c83411412071c47182a714461c3c0158b7b0d863d2a00cc019071e14440128355044628a445488ad1f422854339802713060d040d381a0838f00941aa8223145222a44568fa1142a009c4c18215027e0d040e68320834f22a44568fa1142a10a45148355004e260c2248a0900323ae41f283a9070a0d04755813b039a175c0d381b30a8a1ea441d8e3e834f028c013898317a23e7a0d0c8a9115a3e8450a85d701460d54012802713061b4c663883d106a1fc46928545036608e47cf889b0866238c1f280d11c7a256414c8793058e0c1c03c4195804e050c4c141078a6e14d42c9409f88e2027a045c8ad1152022c2ed85d7134a28540838fa11249041e0138983011616842cc8a2b06823b644ac82590bae28542ed89a50056288c364828f0cee14ac18e86870d221e3450e87611e8e162412a88e28117009c4c18341011502360bf8e2706d1022e0458a2b0bf2287429b85fd11c600ac51180271306178c10d83810329022e0158a231456009c4c18077042a238c0458835145633f40f2869313de369450e80271306417412d408b804e260c10a88e31e6a071a03bc6eb00ee18ec353407783ca18d4375402b9456174c01389830056249470e83430cee20d47208cfd11c6022c4ac85f50ba6009c4c182c51b4a1a4c03b8a1c805728ac04589590bea174c4568299005620f43f7808d0bd2041c2b5912f0c3502362e98a2b0d92184c383808b12b200ac41a8cfd053200942fa8355142a19cc013898306820b145be8b7b1c82369434988e3143a) (ReplayFast.packedGroup 6 0x47401a85370a760dc41ba8b6b16fe2cc41188163101e2c1c5288b1d0562067402d802c80db14d429b81e703f607dc5cd8b310c520fb42c8401b973a0264598807b15da02ec08d8071003601b401a85350a6e34ec5cd81f900ea2acc1bd8dcf0fae04ac5ca81b5172e122c4e489c70ade135a0dacb3102ce0c5a095c06d00ea2acc095848680eb01ec576811b00e201b403a873501aa1d9407982ab176a2c1c1598b6b02ce2e5c24589ab172901ee04c8b3100e201b403a87290b8619842db864f02b2055c0ad8a51086a2e5c37280b7012601ec53a843f019b13ec133409980e201d439a809914a200ec041823302c62c1c5b582b302ae2bb408d80f301a603546c2804f1565026603a8729019a02640f48a748133033404c807100ea09bc0da8aed02362b1a0dac6630c9e04d469f8dd8819b02d4066409980e20aac5da8b0705662dac04c80b5033f05645764099855601b403a8729012601ec53a843f173202646ec411384c639c204cc12b026a2acc0c68aec80e301d43948ad300e2294405380991661029e05b901481330334569807114a201d4394901680e32b4c04c80708037012400d83691639026604c841501ae01d439a80f305560acc5da8b06813304d403680cb007601d43a3811f022a2e5455983eb1a96384458e8207036a2c1a038caed15a607245768ad300da10fc0c48b9880db01d43a38035014e2c740248153033e2cc40f5809915da046c11a8245049229d4060806d0132029c58e819f166207ac0248113006a06fa036c19f1662029c58e8035009201d43a3815303d60264576811b172608d41248a75048a0834738807100da08bc2718b94846b2e4c10681130ecd07260c38a74813301d43a380a7163a054c39485c30b6e02645288157049e05c45cb842d1bba099a04cc091202a0264569830902b62e5a0cfc0750e8e029c58e81530e52072453a819f14a207a603d8092833f072453a819f02c62b4c0b7818715d9067e1198b07014e2c7403a8747033d072603a8747014e2c740a98735009a09bc58381c915da046c0f4803b01023614069823516d60acc07941e9806a029c58e80750e8e054c1378b0703d2044c02481c915da1ca45288ff516d606fc78682718612059c5cb426f809a01d4394803f176a08cc1558a51158e405408a8ad303562aca0e4c0750e8e029c58e8b07036a067c52880750e8e029c58e81530e5205640b98ad3172e0c245b741b582de067e7fa8b6a82a72e4c05f80b9017a2cc45288aed02de08cc5b58ff5160d044e1e3819e80eb01d4053c36905ba2dfa03acb1d014e2acc08a81b5006a01240e4871d00ea044c52880b7016a2cc40a98aec822700ec58e80a7156604540da80350092072438e80ef0cc2198c5bf8113166202ec0588aed14ea0134040815710bd072655983c7033e083c1e78b9a833f14d429b8270814f029c0e48b30814f16f42e28275051209bc053812b055a2c740f58049006a14d429b830515da046c0cf43058256066a156c0ab0176066c5764289851202ac05b80b114a23ca453a4289963a07ac5bf8075163a012401a85350a6e0a240cfc71d078e067a144c5c5023e2e5446283651cc60c32138ca9310c1083629a85370c26185c2c68b9a839304ac7268075839201d20e7c3e30895072616f8b7e836b07ac0f78b3108022e6a0cfc37b15262e6a03ac2d1163a01243a98741006a195c331865d0a6e193c55982f3022a0354082849902262cc40f5819f173201d40da8071015607241c4871d14ea2e4412483b1039d06d60da819b14ea062c5764075822a035408284990cae198c32e85370c9e01d409c8389172a3b545c841c98cae198c32e85370c9e01c405580c7071210cc38e41b583362bb405d871d087e2e4c22383c0833f126429b8539093e128c5ca840b1721044e0898a75018a098c7388ad3030a34e45764113831603361348aec803f01240f7871c803701240238b1d05c62aca006c00d048a0334168842316fe006c00f827106c90336066840117361ab41ed8b94819b0334583819d03da0ab4182819f03690336006824503da012410282332026294415583050f0a2e7401980cd0512189c3158b9310c202e46e7400d801a044c0908de915d900361fc836b041a07b4024841f04662944019871d0e261ca43a881c9001a024a20fc049160e40340ce8e6086d70dac16882d300ee2aca106c5350a6e0f1c5ce820d083e2acc5cd8861079f0f3c5c8843b087a2e640cb8a7488672e4c1e0c3cb17210dae17a841906d60b4c5598a95160e0ac408e8ffd00920fe45ce83c1083f14d429b83c706f608345cd437b878e0dec1e7841d852a2e4220cc6630c9e08c4164901286d72a5408e8ffd03da07140248b07033a0ac40e487530ea21d1c3c1836b060a0fe420087130afe2e6a156c2ab20262c1c15882ac880314d429b8e2317390fe60f68401160e067420c8b31083a107c576875107f2072455982f70846037c0718a9515a624bc39c874b1e01108e16882d31d822aca20fc41d15da1d142008b07033a3c047a782ad855a2a540b58b6a883b0dc405a8b6b046a294220dc2631e5110062008b31083302ec05b836f15da294420ac16f16d5100617a86630c9e08c48098b6b05920dc457683fd825e37a2106c20d0c4e16421fdc37516610fe60f682d303910fce05780bb14d9)))) (q (q (q (ReplayFast.packedGroup 6 0xf641058d5907ba2bbc25081ca803b01c456f807515c2067406280e31f122bcc00e8af915e20f640fa8037009a010429d8539007a290c040803101be2a9c08c830105a20b4c57381311c9900f65708049158a2be457883d915be07d401b85350a7201f401e871d0e521f3c1d5403d958a01f45708f8915e60464553803d081a3584155809681c72be457883d9150e038c52180b90256057c08e811f15ce0ef4579415f80e22b7c03a8ae100922be40fa80370a6a14e438e872902be2b141c18b6e82bf03140a9c11315d504ae07180710479038e54380e3023e04aa071caf101c602fc57180c104c62baa071c5390a6a0eac57c807115be07d401b8af107b2038c6e787d70e421ef4206842b1f122bd454383d90a6a14dc579848b08be12fc26b40e38a6a012c071412b9f122bca08acae700da2be2038caf900e22b9c7c4806d15e5042e0258d0e80e32be412e8af10a6a14e41038bb51fee0aac15e8a871f122bcc08f80ef200200d41ec85c50b6e290c11f80b9158e007c0388ae081fb14dc499892c81df170c29a85391d1e0eaa071cfa715dd0296002825d000a02942de85c300421132067c1150731033629a85370c5237ea053c2e306d102165d984a1157901ee0e88fc4807b14d429c83aa804314d47d3400d957e003424e849f156900365d084a31575001e02780e300f500160028a95001a021424c80a7172a008425e8b91079a00f40b0816d02ee2b4c5768a510246405c39587d5000d00f60028a950042037c0938085014e03dc01e8b97047203ba010c085014e03dc2e185b70c9e2acc06680cf172e008437282671faa10b2010c0a7019a2e5c0028a95010a03dc067802115da057c0c28ad281ef195c330804f00a61312053c085001a12c455980a7010a00342588ab3019a2e5c0028a950b8619840aa80f38a0200862e185b70c9e0082077c03d0b6e361407e809d01d6099a06bc1a9143d020e0418018810b001454a8209156603340428ddd02aa029a042c005152a082455980cd172e170c2db864f010a2bb4010c16902d60082042c005152a08240428ab2819b00140668a94819f001454a803d047203360b680a7810a2bb2010c435004102660268eee812718ac7a0409187d627f2042c005152a06140c58ad3003a29d2041c5350a6e3f82034c0df1b09016e312858c801b002c2e185b7001a016c21a8b970cc2033202dcb99001a2e5c02d8ad309ce170c33084fb000a2a542e286630b6e193c0ba8b6b06721b944bc83411415016e0028a9500b60574528405b800a2a542e18661001a13ec5cb85b70c9e024421a815f00431b94133401d809a021200dc5370a720072006cb99000a2a540068005152a05840c48ad2801b05b4576400789a2005426a4005800a006c5a680ef03ee07cc5988419160d00160108b9300362d3408e8005156603540068a5100b603cc39c80070e9602fc0a98b31163a09641f2405b80362d3415882af160e08dc5b5400d800a2acc06a804700422e4c00d8b4d023a03bc01a8a390b7a14d42db80b9000e03cc15582b1055e2c1c20c830b1f9a2cc458e882717362184318800b05a6185c68789610ece259c207824b048e0682003c0d5008e2e4c00d8b4d023a00d429b85390e661ce439f8dcf078e21841e58b91078a126408282d105a608b458e400580422e4c00d8b4d023a00d402d80070e7200340028a75008a1c743a38069160e0ac480d407b8a7614e401d833080d300845c9800d006a016c00d8b4d023a001453a80450e3a1ca40038739009e03bc331853b0a72193c01f806905560b2407980d301ae00c4569808314a209c46fe4069803603bc20c8b31008a2d3408e80350a6a0c2c7e68b1d084a2e6a002c02117260034003873900b6013c00d8b4d023a00d429a806916620014583803f03562b4c06b80f305560abc1858fcd16d62c745cd8237003e294439480a6800b001c39c80211726003402d801b169a047401a82b101e600140088e0a80d3013c00d8b4d023a03bc20c8b07056224bc0798ad301a606ac034902103fa042a006c01b169a047405580bf016602e405e8b3114ea2944576800d01022c7413080a8800f00845c9874b000e02fc0598153166229d458e807583fe01c61308d96800f00845c9805b00362d3408e80351b9e012c5c8800707c20f8c5ca8b9b00db1ab400c4007806a00845c9805b00362d3408e8dcf00962e44003800500061d2c39680ef0a6e14e41e2829509322e5467d848b172e3d3c0498b0714a210640b8817b03c5016e1e383d7079610745ca4021803603bc331864f00420d54164402180362d340368aed07f6016c56980d700362d3408e802101e61ce43a580ef08322c1c29b853b16fe203c7808b1c80db006c5a6811d019e01b40068b1d07ca0964094819a80db016c56980d700362d3408e802101e61ce43968b3100da029c528406d9662006c5a6816f06de2daa010c05b15a6006c5a6806d023a03bc01a86570cc2198c32e85350c9e0ac41578b0716d600fc20c8fcd00420c2c11b8b3117362c7452880b7009240543958721159a0dec5c8843d1c95016e00d80ef0cc6193c038805b059601d407b405b80b62bb4038801b01de17142db841902b208fa03ac05b033d01c602d815715d9016e02d80b5015e294453a803b009a10fc0d58b99031a2aca02dc01b169a) (ReplayFast.packedGroup 6 0x170c330803f02da05540798a58807f00fc529805b14b601e400d808080f300fc529805b14b601e451f4081888e29540598a3a80f300cc5218001071e170c2db864f00f229040ad8159086a29643728d1104cd01e60c884471475016e01f8a53147e00cc52180590156195c330851900b63cec261405b947a0354000838f0cae198c32e85370a72193c6c1838914ba0f841a68a57093e01e201fca3f007e28f406a805b0102023c0cb8a3a811f128c000837f0066290c02a805901563e741d987b3149e1d0c1358105148e0b4c69c8a4a8103064c520405b807e00cc521805b1476020452a80bf149201d4523808f147a28fc000838f0cc6193c09a81370832292c12c834d148a0b2c1588fe6811f00cc0208a428103296c02d843f147501e64db84d280b700fc51f8033148602ac05980b114aa292402d819b00be297451e86630c9e04d409b8fd50832292c1658a57122a291202dc0b314aa00cc521849909420b8452b40418156066a01fc033148602ac097819a806702d40578033200e28ec01f8a3f087e063452d403f816a00cc020900700be29740578a3b00ea291c21e8a530aaa00fc02681ab00b500fe00085350a6e00fc45d853f1489016e05a8033148200cc05a80af1476401c21f818914b500ce05e80330082037c055841b170100ce057803300b601041198a69007616f42e184510102136c01d8033008214d411980af14d2016c040804f14ee000402f8a810a7e016405586630c9e29ec04780a914d607fc053807914de049c16c8a60815300041bf853f076a1eb43a3876d03720e74155848d1ac22982047c465015e00cc020805f01062a02040c0af14ee0004020805f150214fc32b86610a6a298c04083eb14f6131425089e8810302bc531800106fe010402f8a810a7e016405585350a6e020453d8fd509420ecc4fa888d0f5a15543b68a6b073a0f940ff848d04b201e40988a60810302bc53180010a7e010402b80ab0a6a14dc0388a6b076a15543d888bd0eae380c4a78a6e80e301441f28e0304b1016e000804100be02bc0198a81046629a429f801b07be10ec02d8f3f0c562a0a02dca7f000214d453e8d1100b6001c14a8a6514f6139c24489be80b729fc0c68a62806710f42db804100b6058c32781650dca00040268fb50cc2170c21f84fb000e00ec0408d8501a601d402f8535046602bc32b8537098e00cc0478071150a2a7c5448a8b152e14fc2aa84a313e9023e55e818d177d01c602a8059000214d424780f50e661ce43d587a700e226fc4ec850b073d01c6000838f06b60ed4149403395820634019406980020e3c1ad85550525016e0208081087e016c055818915a2098c054405b808202ac02d405f87da033202dc0a904c62e1a020c0bb07e6047405e8b350082063421f8b3a80832ab4003843f1596062459d403583f207ec0fa805f165500ce540843f178d008629a853700b5007629a853b03ce07c40e18b0e800b29dc2568a7e800300147c4800507d2001403885350a724004000803303de008400e8035000200cc0fa802103ce07e4020805f8b8a16dc57f82eb1769010629b853b03be0da416e8b0504620ffc0414035806a2c5455581851592062c5358041163500d60538b15014e2c6c0f385c50cc614dc29d880f059e302416f8e33057a0ce45648365030e098c53540338002079c010801d0b8a16dc0198bb5057a00d411f8b8913fe2b04176818b150201060628112806b0074010800100662ed415e8b7904660dcc59e40339c660da416e8b88800300840028071003a010400080331fee058456b8185157601a40bc82c4806700040af8ba1003a0014038838d175602f45db83950a6a14e47fc8a9b006a2b343de81148003001429a8539070601c4002838d072a00840af806d003a048c17a8005071a010429a85391f8a0eac033842b200e00cc38e805f0e521efc22b8b9f14aa2dbc56a80951bfa000453c84a103562ada019c035006e00cc0958a3c80db03f40538fd68043001403885350a72023c010806d20022972036c00500e2023c01085350a720eac2158a5700da292a047c6570b8a198c29a85b70a6e14ec0f380ef03f207ec0fa81ef16562c0458b81c3046210640288075011e218a077c1e70a6a14dc29d8b5f03ee07b40f98b3d164e2c4402881e100ea070c118841904b2023e0b0808e80430074077800500e20e341ca8021003a02d400285350a720eac7d3840d02162e9a010c00500e20e340d0801d016a03bc1ca8021033e2d3a0d0c01d01de0014038838d072a00840368ba103f6007405a8005033f012c29a853907561034687415f80420012095ca451fee292a034c04f00d101c6002825d00e1047605d80b5149104566a183aa81fb012c0248b1e810b02145d140ef8246038e0908b5481bf02f413640a58b8616f42264097939215bc4e3407b85460062038c0ef0009010e315870e807b14dc49680fd04be15e4498401d803a01ec002401d814a001429a853914ce36c412e8af900e22b7c0fa80370a6e14ec57883d901c63e24579801d15c6010c08a80bf007a1d248118aa7012e080480e409795c23c041558d60807b02fc3de85350a720e0c22f401d9f122bcc57c801d00da2b9a00ec0e3009a14e429d804115e2007405c8a43010200c406f8aa71f122bcc0388adf00ea2b840ce80c515f2)) (q (ReplayFast.packedGroup 6 0x76410180110cbe033c2038e9708a20fb406380870112187c2f385ba80233c8c0d2820303b20f0c351860921fa03cc26081af021204b4061801108a1044e1a4905f043e0a6c78285e90382318a085c6bd072100460088150820b004412d40ff802208e207cc011039903d60088eba81e700441be40ef80220e8a06fc0110625036600880d881bb004460340db80223f2206bc0111f4103560088e0281a700447d740cf8022332a066c011056903260088e4a818b00446c540c38022100a05fc011029d02f60088d84816b00444184031802200c2059c6c30b0100de00883eb1bc900b601b802c8163005406e40af8d1e0a92035c52300d500ee1ae803a815b00943c940ab804a3d9a054c025058d027601282cc8133009416440958a4a03fa02ac5dd2235003e0128d3c80131a242e440038826002439580950006003c02a40938e2a344c1478f350b420c72047c3531df1018603180610335020601282ca80f3030c69c40718a7e1234485406987a200e405e81210e39016e3358677121901661f5809280af1f9c3be868f05f20ba416a856b044d015601c841307a239ea015c215005501060648689003100fe02380ce8077234c1508db903b61a8c41c401b85f60dda008c1471151001601980010cc2198c29a864f00220014553817102d2055c0b78abd150a03b4558848f00ae298c058801b155a2b041198aa91a7a14fc808401b800a02cc0588ab700be2ab2002c011006602ac0028169003600ec57880b314ce106c575403b8066004400281690036057456280e10a6a08cc000838f02d2017c191866302ba17140ba833915d216dc32781770dca14dc03a8057087a0e6c07c897f12560d0c519401b802200140ae803302d22b1406d86630b8a05d40bb85b70c9e1b9457a805500b2000432b85350a6e2b8c05880bf14ce2bc402b843d01f22bbc1bf801b09120fc47fb830b1f9a0bbc1d487db070a25944af82bf0fa5006e2e285b70476195c33185350a6e3fdc1858fcd05de0ea41cd8944800b0044019805500b20004002815702c605945438af501aa123c07a87330f56006c57180b1017e299c578843d087e2bbc5678af6803700cc5748a87002200041c786630a6a193c119805b15be0b340348a66800b004401986610cc603b402b80810cc2198c076801b002200ec02a80ab0b86193c0b8816f049e140400280b3016201041f5803f0466017c0388d3d00f2064456c407980020e3c29b80d704ce103404e8d8500a60e9c029800101aa123c1dc885516da0acc584403f83222b2a002c6610b8605c42808001049e015c02a8a6114fa299406a848f04ce10341dc81930009006e008803b00021984331853b0a72193c01f823300b601e4076808f02de34f400d8a7b14c229c4534848d0566215404d80308037198c008803f00b601e4047816f02e2193c29a82331a7a0004059804100be006c5db8a9b161a2dcc5d9853f05663f4a020c19115a9006e0088535046600047ea801b00be010454e8a891fde2a8424489b4808300041c78535091a01045d38b6d16120d6c808404181aa0102047c0330103038456240798a6a08cc000838f0c9e00cc331815702c62bcc5438adf14ce2ba4166848d00d30acc059890b15e2017c191405b802200cc05586610cc6015c076815702a500fe019803f15c62bcc54380b1017e03545338af1087a2bbc020c4a1008100fe00886610cc6055c0768057007e01a453d84a100b501a624c80b301622cd459b801b09422cca02dca6d14ee016c4fd403f80b200fc0588a6101aa010453d4057807614ec29c809880830164000848d19f500fe000838f166e2a3412980d519f5004601985c50b6e00fc05b804101023f5400d801116662b8c5568b370942015c0b9823e80af00041c785c30b6e10d403c8b38802302040208fd5003600fc0568033015600041c785350a6e017c034801105a20f9469c8aa714ce2bcc57c839b15de128457589f504c6095c73882311fee05f2008c069007e02b401980ab002201d469c8a66802301a4040805f00823f5400d803300aa016402b80ab0002023c69c8af315c20e6c577837f09420edc3e987b10022233a047c069006602ac69c8aa680d3020402f80411faa006c01f80ad006614dc12c83e500d2023c55d8ac1155e0ebc3568962811f002c12c83e500be3f5400d853700863f444b1894d1e621284006843f14ed01a612c83e5075237a412c83e500be04bc7ea8419003601a405480010cc614d43278abb15822a145548aaf011e0b62054c0a9015e02d459382d316bd02d60818ffe815f000429a8357091a00545508fef0a7e27e2054cb5505a62c8a034c0010a6a14dc0348357015e3cc40548bb680d3198c32782cb0a6a14dc4a1894511e601a47df40af8002123400a8fef12990206020803f016e02b405c803301560004331864f15e22adc53c8b35175601d45908d3916a20964169819b025e2a6420c82cb091a2c2c15888f28083020401f80b90066010457840a98a7e257a040c0ab1e760202020c1370081023e000838f0a7e0a4c7dd82d31551020601f80b7015a00cc5338ae3087e10f4019805f00ea0e6c57c8aef009a2a9c1f580ab00020e3c32b86610a6a14dc57b84c7094627d444782571c06081420c813302a101e620b84891319016e7ea801a807f00cc5218001071e) (ReplayFast.packedGroup 6 0x106401e86131fa201240008039071e2bec5b18bcb066a00cc0fd82ba806f2e34037804b083200f4142828302ce198c734807b01a20d947dc803681a301bc03d805f009603267e880188097032400581ed00de01ec06880c900020e3c021804b01a60d9c0c0404b80de01ec02180d10026032402f843b0372059402540c980f601bc0bc817b02ce03541ac80c881ab08b4068823100be10ec000838f0a6a14dc0218335060e0cec4e940c9a23a08d203dc07b02e605c40b6806f013b09a4040c41902bd01ee005809d010201bc03d80d5028e08ea03dc001071e14d429b8e2300f605dc0ba81a11fba2ec203dc66308320264160807a813b01bc040810503da0274119818702f9027606480d5028e1c3c10586570b8a198c29b853b0c9e3cdc04e911d0fc60bca06ac5bd0b6e18b40418bca819314d429b8e23029606d40ac896e8103002c03780c902f208c40b3806904ba198c04085bd0b6e092a034c5350a6e388c0a5887d00d103260b3817b00de05e41aa822d0416195c2de86630cba16dc7f1830d223a032417981470c5a3fea068c0d107d60352037c06f0b8a16dc0718177047d01ce0a3807315d5038e0bc806f81c601bc0ae809b02ca10e405e40e381c601bc0bd823d1dae0482071c32100dd01ce11c8b2e80df002c03780e30cae17140a387090fb6084c28b406f8b7a16dc12b85b70b7a14d429b858d0c6605fc037807303360942071c25904be098c21d80e302f605cc11b801302ce1b6c00080390a6a051c12d8517081a071c11e819f026603f438e872904c1098e36d85bd0b6e18c43874261949e2dbc568425f84b21b6c010825d824a096e32b814704261c2212cc5bd0b6e094c12bc62f0301094e0b982518a6e14d418d858c807b198c040803c830300041c78307040e0602125c62d0079081e29a85370842092a0e3c2070479012e331853b0466027429b809b017a447416081c70476203c57480330095092e29a8537086d09260008535035d01c65bb8b5b06de2ce2007c0010cc614d41198169001e2c3c0388a9c848f050c28b423b8aee2baa0f9c09b017907b67fb817702bd034e29d85390a2e034c0be415986822dea090c001071e195c330865d0a6a193c1aa815880eb046c0908a8e80d3000457d8bb116262a8c56e8b6303e601a44974045808a01d407e41eb83da07ac595420780020e3c32b86610cba14d43278207057a056211cc37316d101b6019800100720e3c03680e30e3a343c39a834d147a29cc520423780662b8c05b8a42846b195c32e843f0191061e0c3816502850496000838f0b8616dc09242098fb6145a070c04f01c1038e1048000805b2c4c0168b2880972c0c0168b18809301240718af2808b012c0228a76845f00041e883d3175508b632b865d00a201d405380c880273fe400941258db60692024c12502462b9a023c049008e2aaa04bc019002a025a114c5df1f0d089e00c801505f6250210ec5551121041e00c889f0ade2282032c06700ca041a0f7c69f18b904b609684e103dd08361fa83e6839718040e54185989e304c0c28c3484130f241e98ba083f707cc0fd8c6a807b0604126803c83ff006400a887910fa07fa043c537010d080e34a8e191b5d080600c801511a107fe1eb8d5c83fb333c2508c1881870d4406141f9893a128c60a41e18cf60bfc0f040c384a208a406141ab8ae60bec84b863b1dc504f6351813d15220efc0d541f78cd60a4418888290716126c3bd80ae83eb09ec0ca4057851a015a07dc57301f507be6a9862c83d30d4419b4135826a07a464f83751905050e000838f028507a61b9837118fd079e0ee870a83c711942338d58824f184409341e18d123d4435841df8392099a0eec70d0dc5076669a80188063087401841d18d8a36b20e6c0830301072e1788632839300041c780a302c5070e0a581b512de090c4e8802b11a1070609c8dd8837f0fbc1f58630837300041ea83c9174d06d60a589ce835f21fc44f839710e106ae0ec8030835317842d6418f97b6063c610818b17d106961dd851683430e1c00c419f86aa0c2a0cbc11d178a03e607f8266800702e40014095812a03e20cac5f72165033619780cc81b317bc06c418f831a063c5ea411d8c9e04720c9c87f1162142444c40b1803202c40ca40ed8df603b2064c64f0cc6198406440e181c20b9a0c4c5b5060504ae09f812a830f13d428b417582ea05dc0a141758b6e170c21641638b6e170c21a40bd8cc6198405e415f8b6e1714120415d8b6e171411f41599aaa1cbc0ac40ed865e199a05ec0ed0179056629d866682a72d0459f866681f7174c33580fa80d31cd403441518bc20eb20a7c4a11121051e37c8708828716dc2e18430826b3134623836f18a504ce099813503f207ac6394135826631b40f78c80826707b40fd81f718dd04c60a5829682330bf416b81190d65000e1e88002825f04fc6de8d251d923402095c4710a3a13aa093c21b0a6a17a42e6411d8b6e1b72038c2b300e1045634985210dd9042687d814281e70a3c19f831c81bf0a3435e84710206205c3bd8f2e815319b43d487e70a861ac40d982f50151033e06780a9053a0772049c3390eb2198c15480de80d70d0c049401188ee3434291801100d503a62d385a301d1033e14c80a8818f191c18f40898a0a10a2043c6a30c1243f40d283c31e46))) (q (q (ReplayFast.packedGroup 6 0xdc14789d10022211c68982870282234201bc9bd027e090c19f82c31b0e27443c588431a4a1f9c42087971e6a273c38289cb003212ac33882ff11a200c68748377139209d402b894104360d8c3ca402b803219c419f828f1bfe26cc346802b128223a43bd832908e2069c4de402b9bfe26cc34f881b0502358c46889bd0a32027a008cda51392004408a89b2803b0d0467e905d1b4a20dc4a080451391004e1a0824300262744015822b0586234409d89bd1a1a1b1420289b3106e211c38a8e3f024e271a009c01d13960d04121887f003226bc41d883510821df4692804b0e3226f487085271282428c10090350902242409d8023002611fc0188036809321fc02a401d8c1a1b24309801d00321c3c37e8dc70d3e26cc0fb8940803b0d04364824310fe149c4de804b003a20d413380491c7e016c06b89c68097349409f80c7025d012612186cc808f006400a824303e9011625783c31365010e34a86b90cee0a341a282f70086011471f86cd0d9e16642cd81e50406212442781010ee61df470b8719065a0adc0468d1f03e206740db84851402400a022c695107620d4420877d19fa1c6479787f5031a347a021c2f7068a19dc49a83770b323e2c3cc403d8222039401e403f8a0a384a018c221006100f603b810f013100161a7821f0bc60ffc0b28004807307e40fe40018002072a01bc00103a100d6000810c80670004059402f80020a2a016c001070100a600084e48047000405540218002033200fc0010b9900761a08108802700a401784090169003e00086c301d900362fb8d6680171a3c08c40038006060a003c69901bd001636380928007169407440018006019c03184e30006001c0028001071e170c29a85b70016093c21a81ae8017000c0168005000e00041c782490326058c0ab8ddc8007002c001800501fe077a001c003001a001c09b85bd0b6e138c6f481be801b0c8400280831781000e003800500020e3c001816302d2007a001c007000605ac0b483fd000a08f47fb8070800700140018bc100022ecc1e98a9d00261234011800f14b2104c5d6800d0c562ce401a80b7007e2af400e8006801f00145d980131782001c2de85b702ae003c318809b017a00760948f58800700145d98007000214d429b858d0c26000c0b5815502d22b6452c807d003a2eb420980b914621cc43df8032803b001402f820f00e1000e2b580051766000429a85b70a6e2a74246811f006e296400680211c462eb459c84130006264400e81f101d60e844cc4037800e05bc00685370a6a388c0028071053e34e4003403380020f4c22c401f800a00041c781510025003e003800502de003c5bb40078a6e001c028805300ca007c1cd88a0803f001c29b8535020e001c032804f009a007a003c0050392001c29a8537012d001e0198007000a136476b82a715f200dc5d783eb09c6344409c8267023a01647de4037800210440d04033800a001c29a85371dae0a9c04b8bc0800f14d429b8097000e00145e080ff0016077a003c00500020e3c29a85370b1a054400280070042065a003c005000e002c07c4007800a068411785370a6a14e457a8bb3175a00cc091800b000e360c1f18dcb09320c645498b2503d607fa003c0050002006400a8af51766048c5d1800709a21f443d58b2c800f006400a8005139e000429a89c707262bd45d9812317460e942098a590cda02140038ddd1c8e26f2016c0f700ca014c028804f000a14dc5e08b251746021410e40238a6a14dc4c9401f9582062c54040138a6e14d42c6800500022ecc5e08a9d091a081a006cbc5000b00340308004801b002c002806300ce138c00980230086001400f802300e60032011c00501ee01940298051009e14dc5dd8ac30676053c5d4401f800a059c02680e080270014026805301490036029804f0cae198404580a1001a222a002c00b000a004c00f80910086017c0e680c90416078a00fc00502ee198c3278661006e195c002816103aa091a009c0130b8a16dc0028179047d004e0bb80058026001400f81730139004e00985c50b6e08fc00fc1710009004e0b98005801600dc024804b000a004c021814301a5004e0408013000200e45e48afb15462f2c52f803302360f540af901305562b1c00f818d1652029c56140138b7a170c02f81cf0631001602482310096000400281670026008c022803d04aa2bec5e5824d006601d41ea802c8047002c2e180370cc21154000838f0b6e0692009c05f00d1001600580490462012c01b86570b861984331865d0a6e193c037845502ce0d5411681c1223a3fb47198013000a008c0238517071210340dc8d0f00da290a037c3551fc5012e331864f0cc200dc32b816503aa0124119817b0b8a002c4028516809317142db8049047e01bc024c5c3006e198422a804b00921b6c38781a90a2d012e025815d009601be01b86570cc21714331864f02ca075400582088097012401080370b86198422a8124809316f42db8049009601bc317815d0196109c234818080df193c32b86610cc6083c0a98b7b06de2d8a025c25302f6071c5d240498b7a16dc31981cc806f01bc01b816d02e605c404e4037809601bc03d8045006e05e40eb40458016010a01bc04b00de106401b815f009601bc20c85b7007a01ec02f843b037201142de816503e60124258812c8093) (ReplayFast.packedGroup 6 0xd3c078830d192900064e7800513a2000c468800912de21fc43c887d06be2504008827504f609e413b89cb006e0004484828d05ee003400c883b0d1e1df43f38d0511d2002c0de86b080031b1c300821f0bc6007c1af802505360d2482f8e9d047e02fc0628021000203040ab8033001e099c28b84dd031d00364e7800513a200244b7887f001a0d2408989c71d46141407a82670c1a0362008c00513a200244b7835f1282273c00188d1048621fc00c866b002200343658349022614144e380f520e6099c4e5860101b100464e780190cd600244b7800513a20d7c4a0800311a220f441d88410fde1f9c38c84b7003615ac19e83451212009414d8113138e025c83885af13963d8c08b904b019d00361218010800b00144e7800311a217f4373800912de090c400813b029a26f428f8de70e36212c423850504ce1fc438a800d138e044c008c90900b6085a006c00912de087c1a788050366028c121887f0ce638fc2a28345071e24240c480d8800b1b9c001800912de21fc07789bd0a3e001442488470fce364c006898f07ea200409d84ed09e2141431f80190852242404783f7001225bc001887f0ad6025c739802706da05240a2813c801b17b4004896f043e21fc07789bd0a3e0d4c00188d10bfa1b9c28a8e310446430c15c87db100a079c3258909138e1884313830b003207842b28096800b00244b7887f01de26f428f81d8800700444e8800912de089400989cf035a26f428f873d06a60034363887f00061814141800500520ffc1868d891df2009c0ab81350616111413940038026273c00689090bda00244b7873d12820bdc146801113a208940d689bd0a3e0d4c4e585f52066080c4258849108e04043be8d93011a00740ee801113a200244b78013139e1cf44a08695001a24241468225035a26f428f8245048621e443e85050a2a000c4c7864308e60fd408583e7034601fc00b401d801225bc1a986690c72088c75a803f131d004e00889d1001a00244b7824300b6004c4a0854f00760cf46d489c8802700444e8800d00862422008c00912de0d84112887f0022273c1a983330552030a008c00912de004c0a680111379004e004896f06c2341a008c00d12120d1402d80111282090c00989c90d9a20ec02b801880270034484805b00222504004896f0a5e001c4b889b2802300244b7836112d50036004896f0e4e250414d83490ef2274434a905f027621fc77a89bd0a3e41e4006898f07ea35ec1f38089139d003614d83491d5a09f413280d880130034004831501610026006894100220024484802510fe1b0c00c868f003a008c4d9870f0852141428989bd00262344307821b068e03744e3866d033211ac06d80328027008c4d980130d3a006400689410022272c10a81ab1ad627243c68607008d008e00689410206007400c829100221c3c057877b1b2600d200ec00d0012242416d89cf068200b2009c009121204ec09f80951379003600680110e1a00344e880091212007416d89ce801b0024484802b0a32003416d8013139d003600489090056006428c802308d61a7c14c801113961c3c37c83590852141427989bd027e13ac05687e101ce1d843c382f3038a003422788d103b62722015d0a311a2085434f80111396090c13d802b139e006401789b30062272430381950fc200d600489090b1e10a44de8505025500c600489092186263c00889cb04f617dc10a86bf048614bc8498809061e0fd42c789bc805f00ac4e780091212428c4688011139609ec861898f0032085434f8299004a1afc121802f137a0fd404389c9085e424a015d0a311a200444e5827b0bee0d0400c86c9139603ec3878e95139100460048909004a090c00886c900562744361803700620d0401e86cd003200b441d88410d3e008c14c87cd0e3211ac02289b309b21a3402088d1090202b401a804b028e00e42548049138e02a400986ad1b81012e09d8c13030a07bc0c8807917c5010601589d100220d0401680412145011600883410056274401b82430d9a20d46928009121200b414c869f004a00bc4de804b1e56146485188d0807b00ac4e88dff002200ac4e88601007a250434f86fd00831464009403d936600441a08031001224241688103007a306a01bc66b003100c60048355121100b600c8243135e210438c88351a4a20ec3be834a8057004400ec0190dce0c543648243068226bc0e1801d106900464e780091212009400889d106b208a2008c0190d12002448485df218603ac4c785050a2626f4098813f04190026008828f062a090c19f802d1396006433882ff09562344004802b1036273c0e98940801300644e880b1001215ac2b98ee9139100b6008802d0056274419f828f00622344192856b003219c417f868905ca1ac2018c011005a00ac4e8833f051e0a1c421884f008100b64e782ab00b6184c19f828f04863cd441d883510821dcc6928719050e00b44a082f71a3e3b4419682b700620dda016c28f067e349414388d10022206c00e89d080230a3c1558243067e00444e7805b1e6a40d40358e8310761e643b9802d0c26006417f90cb06ee0de415b803183e202ec13f873b14e500b63878011867e004438289cb003212ac33882ff11a200b43c58d250fce1e5c018402d8022006438289cb0956234401b80f3042217b40164011867e)) (q (ReplayFast.packedGroup 3 0x5400188d1000a2744004896f0002090c43f821f11de17b41a889410032089c347805d137a002c484830d0ce200340f48e73064e1fac1958b490a2a056c0b286d51396001c63d82410bee09ec0d58f81136608140d8872e801b000400289d1001225bc00c887f0016242433888ef128201744de8351001a34bc4e3852d000e37fc4d9400d800200144e8800912de006443f800b121219c447789410d1e089c2f6800311a2090c3798705139617dc13d81ab1f0242d44e4856b138e19fc15c821880170d442f6821f004a0a6c62f905f05b610a401081bb19e9000600c800912de0004647890905fe273c1a2800513a2) (ReplayFast.packedGroup 0 0x32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30051 : (runProg 6 (evenMask 217) (s30051,get4 s30051 0) p30051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h48 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30051 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z5816,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R (R Z7144 u31 31) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z202 65),(R Z4568 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1209 86),Z6094,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2137,Z7641,Z2137,Z2137⟩,(R u121 Z2979 121)⟩,⟨⟨(R u15 Z505 15),(R (R Z5333 u48 48) u112 112),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1412 32),Z6358,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2346,Z3260⟩,⟨⟨(R u78 Z703 78),(R (R Z5568 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1689 65),(R Z6578 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2681,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5846 u48 48) u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1954,Z7287,Z1954,Z1954⟩,Z2894⟩,⟨⟨(R u78 Z269 78),(R (R Z4656 u48 48) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1274 121),Z6162,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z7695,Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z5398 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1471 u31 31),Z6426,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u15 Z2420 15),Z3353⟩,⟨⟨(R u1 Z819 1),(R (R Z5688 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1741,Z6634,Z1741,Z1741⟩,(R u53 Z2725 53),Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3879,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1127 86),Z5966,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u103 Z2014 103),(R Z7394 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z361 68),(R Z4684 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z6226,Z1328,Z1328⟩,⟨Z2236,(R Z7739 u31 31),Z2236,Z2236⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z618,(R (R (R Z5466 u48 48) u106 106) u112 112),Z618,Z618⟩,⟨(R u32 Z1504 32),(R Z6492 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2581,Z3424⟩,⟨⟨(R u86 Z908 86),(R Z5763 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1805,Z6694,Z1805,Z1805⟩,(R u117 Z2745 117),Z3707⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4295,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,Z6030,Z1161,Z1161⟩,⟨(R u103 Z2057 103),(R Z7482 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5294 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,Z6298,Z1374,Z1374⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z7793 u31 31) u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3207⟩,⟨⟨(R u78 Z685 78),Z5495,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1594,(R Z6529 u64 64),Z1594,Z1594⟩,Z2649,Z3540⟩,⟨⟨Z967,(R Z5784 u106 106),Z967,Z967⟩,⟨(R u68 Z1853 68),Z6989,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2782 117),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z7198,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4594 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1233 u96 96),Z6114,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2147,(R (R Z7659 u31 31) u64 64),Z2147,Z2147⟩,(R u57 Z3000 57)⟩,⟨⟨Z535,(R (R (R Z5375 u48 48) u106 106) u112 112),Z535,Z535⟩,⟨Z1423,Z6374,Z1423,Z1423⟩,Z2354,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u15 Z709 15),Z5572,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1700 65),(R Z6594 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2693,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z7332,Z1966,Z1966⟩,Z2904⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4662 u48 48) u112 112) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),Z6178,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z7707,Z2213,Z2213⟩,Z3060⟩,⟨⟨(R u68 Z577 68),(R (R Z5402 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R Z6446 u64 64),Z1476,Z1476⟩,(R u103 Z2444 103),Z3373⟩,⟨⟨(R u65 Z843 65),(R (R Z5692 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R Z6650 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2729 53),Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z5982,Z1135,Z1135⟩,⟨(R u103 Z2023 103),Z7434,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5228 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z6242,Z1337,Z1337⟩,⟨Z2242,(R Z7747 u64 64),Z2242,Z2242⟩,Z3158⟩,⟨⟨(R u78 Z633 78),(R Z5471 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 Z1531 86),(R Z6497 u31 31),(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2607,Z3491⟩,⟨⟨Z938,(R (R (R Z5769 u48 48) u106 106) u112 112),Z938,Z938⟩,⟨(R u4 Z1822 4),(R Z6706 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2750 117),Z3713⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4394 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,Z6046,Z1169,Z1169⟩,⟨(R Z2082 u112 112),Z7561,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z2946⟩,⟨⟨(R u65 Z430 65),Z5299,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z6310,Z1388,Z1388⟩,⟨Z2316,(R Z7845 u64 64),Z2316,Z2316⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z689 78),(R (R Z5525 u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6534 u31 31),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2665,Z3553⟩,⟨⟨(R u4 Z973 4),(R (R Z5796 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z7031,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u86 Z2786 86) 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5838 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1935,Z7245,Z1935,Z1935⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z228,Z4604,Z228,Z228⟩,⟨(R u57 Z1248 57),Z6130,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z7683,Z2157,Z2157⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z545 u79 79),(R (R Z5383 u48 48) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6394,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R u78 Z2383 78),Z3317⟩,⟨⟨(R u15 Z716 15),(R Z5666 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1717,Z6602,Z1717,Z1717⟩,Z2715,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1113 86),(R Z5854 u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1973,Z7350,Z1973,Z1973⟩,Z2908⟩,⟨⟨(R u4 Z340 4),(R (R Z4668 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,Z6194,Z1302,Z1302⟩,⟨Z2222,Z7724,Z2222,Z2222⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z586 68),Z5408,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,Z6462,Z1487,Z1487⟩,(R u57 (R u53 Z2524 53) 57),Z3380⟩,⟨⟨Z859,(R Z5702 u124 124),Z859,Z859⟩,⟨Z1773,(R Z6670 u64 64),Z1773,Z1773⟩,(R u53 Z2735 53),Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4226 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1150 u31 31),Z5998,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u103 Z2029 103),Z7449,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5270 u48 48) u106 106) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1341,(R Z6258 u31 31),Z1341,Z1341⟩,⟨(R Z2264 u48 48),(R Z7762 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3182 u64 64)⟩,⟨⟨Z645,(R (R Z5481 u48 48) u112 112),Z645,Z645⟩,⟨(R u86 Z1535 86),Z6510,(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2611,Z3498⟩,⟨⟨Z944,(R (R (R Z5773 u48 48) u106 106) u112 112),Z944,Z944⟩,⟨(R u4 Z1831 4),(R (R Z6855 u31 31) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2754 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4488 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1179,Z6062,Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z7578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2950 57)⟩,⟨⟨Z456,Z5315,Z456,Z456⟩,⟨Z1392,Z6326,Z1392,Z1392⟩,⟨Z2321,(R Z7851 u64 64),Z2321,Z2321⟩,Z3243⟩,⟨⟨(R u78 Z693 78),(R Z5547 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1618 32),Z6549,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2670,Z3564⟩,⟨⟨(R u4 Z982 4),(R (R Z5800 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z7109 u31 31),Z1871,Z1871⟩,Z2806,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R (R Z5842 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1943,Z7254,Z1943,Z1943⟩,(R Z2880 u64 64)⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4624 u48 48) u112 112),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1265 121),Z6146,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z7690,Z2189,Z2189⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z555 4),Z5391,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1453,Z6410,Z1453,Z1453⟩,Z2401,Z3339⟩,⟨⟨Z758,(R Z5670 u106 106),Z758,Z758⟩,⟨Z1734,Z6618,Z1734,Z1734⟩,(R u53 Z2721 53),Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1123 86),Z5923,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2007 103),(R Z7366 u31 31),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4672 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1312,Z6213,Z1312,Z1312⟩,⟨Z2230,(R Z7729 u64 64),Z2230,Z2230⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z592 68),Z5425,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,Z6478,Z1498,Z1498⟩,(R u121 (R u117 Z2550 117) 121),Z3417⟩,⟨⟨Z888,(R Z5757 u106 106),Z888,Z888⟩,⟨(R Z1790 u39 39),(R Z6685 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u117 Z2740 117),Z3677⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4286 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1154 u31 31),Z6014,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2053 u39 39),(R Z7467 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z5278 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1367 u31 31),Z6278,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z7775 u31 31) u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3198⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5491 u48 48) u112 112) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),Z6517,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2635,Z3506⟩,⟨⟨Z958,(R Z5777 u106 106),Z958,Z958⟩,⟨(R u4 Z1837 4),Z6935,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2759 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1190 32),Z6078,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2123 121),(R Z7629 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z472 78),Z5321,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1398,Z6342,Z1398,Z1398⟩,Z2334,Z3247⟩,⟨⟨(R u78 Z697 78),(R (R Z5559 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6562,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,Z2677,Z3572⟩,⟨⟨(R u4 Z989 4),(R Z5804 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z7124,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2817 53),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R (R Z5817 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7169 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u65 Z206 65),(R Z4572 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1212 86),(R Z6098 u64 64),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2140,Z7649,Z2140,Z2140⟩,(R u121 Z2981 121)⟩,⟨⟨(R u15 Z512 15),Z5335,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1413 32),Z6362,(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2347,Z3263⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1692 65),(R Z6581 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2683,Z3581⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R Z7289 u64 64),Z1957,Z1957⟩,Z2897⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4658 u48 48) u112 112),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u121 Z1276 121),(R Z6166 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z7696 u64 64),Z2207,Z2207⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z5399 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,Z6430,Z1472,Z1472⟩,(R u103 Z2438 103),Z3355⟩,⟨⟨(R u1 Z823 1),(R (R Z5689 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z6638,Z1744,Z1744⟩,(R u53 Z2726 53),Z3633⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u86 Z1128 86),Z5970,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u103 Z2016 103),Z7423,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5201 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,(R Z6230 u64 64),Z1329,Z1329⟩,⟨Z2238,(R (R Z7740 u31 31) u64 64),Z2238,Z2238⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z619,(R Z5467 u106 106),Z619,Z619⟩,⟨Z1507,Z6493,Z1507,Z1507⟩,Z2582,Z3430⟩,⟨⟨Z914,(R Z5764 u106 106),Z914,Z914⟩,⟨(R u103 Z1808 103),(R Z6697 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2747 117),Z3708⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4303 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,Z6034,Z1163,Z1163⟩,⟨(R u103 Z2059 103),Z7483,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5295 u48 48) u112 112) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z6302,Z1375,Z1375⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7811 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3208⟩,⟨⟨(R u78 Z686 78),(R Z5500 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1597,(R Z6530 u64 64),Z1597,Z1597⟩,Z2660,Z3542⟩,⟨⟨Z968,(R Z5785 u106 106),Z968,Z968⟩,⟨(R u68 Z1854 68),(R Z6992 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 (R u86 Z2783 86) 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R (R Z5821 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z7234,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4596 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,Z6118,Z1235,Z1235⟩,⟨Z2149,(R Z7666 u64 64),Z2149,Z2149⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z540 u79 79),(R Z5376 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1441 u96 96),Z6378,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2356,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u15 Z710 15),Z5583,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1703 65),(R (R Z6597 u31 31) u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2695,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z7334 u31 31),Z1968,Z1968⟩,Z2905⟩,⟨⟨Z334,(R (R (R Z4663 u48 48) u112 112) u124 124),Z334,Z334⟩,⟨Z1288,Z6182,Z1288,Z1288⟩,⟨Z2216,Z7708,Z2216,Z2216⟩,Z3061⟩,⟨⟨(R u68 Z580 68),Z5403,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z6450,Z1479,Z1479⟩,(R (R Z2450 u79 79) u112 112),Z3375⟩,⟨⟨(R u65 Z845 65),(R Z5695 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),Z6654,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2731 53),Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1136,Z5986,Z1136,Z1136⟩,⟨(R u103 Z2024 103),(R Z7435 u31 31),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5251 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z6246,Z1338,Z1338⟩,⟨Z2245,Z7750,Z2245,Z2245⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z634 78),(R (R Z5474 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1532 78),(R Z6498 u31 31),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2608,Z3493⟩,⟨⟨Z940,(R (R (R Z5770 u48 48) u106 106) u112 112),Z940,Z940⟩,⟨(R u4 Z1825 4),(R Z6710 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2751 117),Z3716⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4395 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1172,Z6050,Z1172,Z1172⟩,⟨Z2083,(R Z7566 u64 64),Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z431 65),Z5303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z6314 u31 31),Z1389,Z1389⟩,⟨Z2318,(R Z7847 u64 64),Z2318,Z2318⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u78 Z690 78),Z5528,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6538,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2666,Z3559⟩,⟨⟨(R u4 Z976 4),(R (R Z5797 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z7033 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2787 117),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1036 53),(R (R Z5839 u48 48) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1937,(R Z7248 u31 31),Z1937,Z1937⟩,Z2859⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4621 u48 48) u112 112),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1253 57),(R Z6134 u31 31),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2159,(R Z7684 u64 64),Z2159,Z2159⟩,(R u57 Z3011 57)⟩,⟨⟨Z546,Z5384,Z546,Z546⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6398 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u78 Z2384 78),Z3325⟩,⟨⟨(R u15 Z718 15),(R Z5667 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1718,Z6606,Z1718,Z1718⟩,(R Z2716 u124 124),Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1114 86),Z5855,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1974,(R Z7352 u64 64),Z1974,Z1974⟩,Z2909⟩,⟨⟨(R u4 Z341 4),(R (R Z4669 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z6202,Z1305,Z1305⟩,⟨Z2224,(R Z7726 u64 64),Z2224,Z2224⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z587 68),(R Z5409 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,Z6466,Z1495,Z1495⟩,(R u57 (R u53 Z2525 53) 57),Z3412⟩,⟨⟨Z864,(R (R (R Z5754 u48 48) u106 106) u112 112),Z864,Z864⟩,⟨(R Z1787 u39 39),Z6674,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2736 53),Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4228 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1151 u31 31),Z6002,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2030,Z7450,Z2030,Z2030⟩,(R u121 Z2934 121)⟩,⟨⟨Z387,(R Z5273 u106 106),Z387,Z387⟩,⟨Z1349,Z6262,Z1349,Z1349⟩,⟨Z2266,Z7764,Z2266,Z2266⟩,Z3183⟩,⟨⟨(R Z651 u79 79),(R (R Z5488 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1536 78),Z6513,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2613,Z3500⟩,⟨⟨Z952,(R Z5774 u106 106),Z952,Z952⟩,⟨(R u4 Z1833 4),Z6906,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2755 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4557 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,(R Z6066 u31 31),Z1181,Z1181⟩,⟨(R u57 Z2100 57),Z7586,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z461 u14 14),(R Z5317 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1393,Z6330,Z1393,Z1393⟩,Z2322,Z3244⟩,⟨⟨(R u78 Z694 78),(R (R Z5548 u106 106) u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1620 32),Z6550,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2671,Z3566⟩,⟨⟨(R u4 Z984 4),(R (R Z5801 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1877 53),Z7118,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2807 53),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5843 u48 48) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1945,(R Z7256 u64 64),Z1945,Z1945⟩,(R Z2881 u64 64)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4649 u48 48) u112 112),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u121 Z1268 121),Z6150,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2193,Z7692,Z2193,Z2193⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z557 4),Z5392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1464,(R Z6414 u31 31),Z1464,Z1464⟩,Z2413,Z3341⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5673 u48 48) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1735,Z6622,Z1735,Z1735⟩,(R u53 Z2722 53),Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3876,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1124 86),Z5954,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2008 103),(R (R Z7369 u31 31) u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z351 4),Z4674,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,Z6214,Z1316,Z1316⟩,⟨Z2232,(R Z7733 u31 31),Z2232,Z2232⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z599,(R (R Z5447 u48 48) u112 112),Z599,Z599⟩,⟨Z1499,Z6482,Z1499,Z1499⟩,(R u121 (R u117 Z2551 117) 121),Z3418⟩,⟨⟨(R u86 Z895 86),(R (R Z5758 u106 106) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u103 Z1796 103),(R Z6686 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2741 117),Z3690⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4287 u48 48) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1157,Z6018,Z1157,Z1157⟩,⟨(R (R Z2054 u39 39) u48 48),Z7474,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5285 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z6286,Z1368,Z1368⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7786 u31 31) u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3200⟩,⟨⟨(R u78 Z682 78),(R (R Z5492 u48 48) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6518,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,Z2639,Z3524⟩,⟨⟨Z961,(R Z5779 u106 106),Z961,Z961⟩,⟨(R u4 Z1838 4),Z6942,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2761 53),Z3733⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1191 32),Z6082,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2125 121),(R Z7634 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z478 78),Z5323,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1401 32),(R Z6346 u64 64),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2342,Z3256⟩,⟨⟨(R u78 Z698 78),Z5564,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z6566 u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,Z2678,Z3574⟩,⟨⟨(R u4 Z990 4),(R Z5808 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7127 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2819 53),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R (R Z5818 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7177,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4578 u106 106) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1221 86),Z6102,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2143,(R Z7655 u31 31),Z2143,Z2143⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z517,(R (R Z5356 u48 48) u112 112),Z517,Z517⟩,⟨Z1418,(R Z6366 u31 31),Z1418,Z1418⟩,Z2348,Z3292⟩,⟨⟨(R u15 Z706 15),(R (R Z5570 u48 48) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1694 65),(R Z6582 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2684,Z3585⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z5848 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z7296,Z1961,Z1961⟩,Z2902⟩,⟨⟨Z281,(R (R Z4660 u48 48) u112 112),Z281,Z281⟩,⟨(R u121 Z1277 121),Z6170,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,(R Z7701 u31 31),Z2210,Z2210⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1473 u31 31),Z6434,(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2439,Z3357⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u106 106),Z6642,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2727 53),Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,Z5974,Z1129,Z1129⟩,⟨(R u103 Z2018 103),Z7426,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z366 68),Z5204,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z6234,Z1335,Z1335⟩,⟨Z2239,Z7743,Z2239,Z2239⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z631 78),(R Z5468 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1513 32),Z6494,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2585,Z3488⟩,⟨⟨Z917,(R (R Z5765 u106 106) u124 124),Z917,Z917⟩,⟨Z1815,(R Z6698 u64 64),Z1815,Z1815⟩,(R u117 Z2748 117),Z3710⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4342 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,Z6038,Z1164,Z1164⟩,⟨(R u103 Z2062 103),(R Z7485 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5296 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z6305,Z1379,Z1379⟩,⟨Z2295,Z7812,Z2295,Z2295⟩,Z3209⟩,⟨⟨(R u78 Z687 78),Z5501,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6531 u64 64),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2661,Z3547⟩,⟨⟨Z969,(R (R Z5786 u106 106) u124 124),Z969,Z969⟩,⟨(R u68 Z1857 68),Z6997,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2784 117),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R (R Z5822 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z7238,Z1924,Z1924⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u65 Z219 65),Z4600,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),Z6122,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z7681 u64 64),Z2151,Z2151⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z541 u79 79),(R (R Z5379 u106 106) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6382,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2365,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u15 Z712 15),(R Z5663 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1706,(R (R Z6598 u31 31) u64 64),Z1706,Z1706⟩,(R Z2713 u124 124),Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),(R (R Z5852 u48 48) u112 112),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1971,Z7343,Z1971,Z1971⟩,Z2906⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,Z6186,Z1299,Z1299⟩,⟨Z2220,(R Z7711 u64 64),Z2220,Z2220⟩,Z3072⟩,⟨⟨(R u68 Z581 68),Z5404,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,Z6454,Z1484,Z1484⟩,(R u57 (R u53 Z2512 53) 57),Z3376⟩,⟨⟨(R u65 Z849 65),Z5698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),Z6658,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2732 53),Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,Z5990,Z1141,Z1141⟩,⟨(R u103 Z2026 103),Z7441,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z377 68),Z5254,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,Z6250,Z1339,Z1339⟩,⟨Z2256,Z7759,Z2256,Z2256⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z635 78),(R Z5478 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1533,Z6502,Z1533,Z1533⟩,Z2609,Z3495⟩,⟨⟨Z941,(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),Z941,Z941⟩,⟨(R u4 Z1827 4),Z6824,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2752 117),Z3719⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4396 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1177,Z6054,Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z7567,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2948 57)⟩,⟨⟨Z436,Z5308,Z436,Z436⟩,⟨Z1390,Z6318,Z1390,Z1390⟩,⟨Z2319,(R Z7848 u64 64),Z2319,Z2319⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u78 Z691 78),(R Z5529 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6542,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2667,Z3560⟩,⟨⟨(R u4 Z978 4),(R (R Z5798 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z7044 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u86 Z2788 86) 117),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,Z7252,Z1939,Z1939⟩,Z2865⟩,⟨⟨(R Z250 u14 14),(R (R Z4622 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1254 57),Z6138,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2161,(R Z7688 u31 31),Z2161,Z2161⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z548 4),(R Z5387 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z6402,Z1447,Z1447⟩,(R u78 Z2394 78),Z3331⟩,⟨⟨(R u15 Z720 15),(R Z5668 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1723,Z6610,Z1723,Z1723⟩,(R Z2717 u124 124),Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3873,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1116 86),(R Z5857 u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1975,(R Z7353 u31 31),Z1975,Z1975⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4670 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,Z6206,Z1310,Z1310⟩,⟨Z2226,Z7727,Z2226,Z2226⟩,Z3076⟩,⟨⟨(R u68 Z589 68),(R Z5412 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,Z6470,Z1496,Z1496⟩,(R u121 (R u117 Z2538 117) 121),Z3413⟩,⟨⟨(R Z885 u22 22),(R Z5755 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1788 u39 39),Z6678,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2737 117),Z3671⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4276 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1152,Z6006,Z1152,Z1152⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z7457 u31 31),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5274 u106 106) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u31 31),Z6270,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2267 u48 48),(R Z7765 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3196⟩,⟨⟨(R u78 Z679 78),(R (R Z5489 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6514,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,Z2623,Z3501⟩,⟨⟨Z954,(R Z5775 u106 106),Z954,Z954⟩,⟨(R u4 Z1834 4),Z6913,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2756 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4558 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z6070,Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z7593,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z462 u14 14),Z5319,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1394,Z6334,Z1394,Z1394⟩,Z2325,Z3245⟩,⟨⟨(R u78 Z695 78),(R (R Z5552 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1623 32),Z6553,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2672,Z3568⟩,⟨⟨(R u4 Z986 4),Z5802,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z7120,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2808 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1946,(R (R Z7264 u31 31) u64 64),Z1946,Z1946⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z263 78),(R (R Z4651 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1270 121),Z6154,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z7693,Z2194,Z2194⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z560 4),Z5393,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1469 u31 31),Z6418,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u15 Z2414 15),Z3351⟩,⟨⟨(R u1 Z814 1),(R (R Z5680 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R Z6626 u64 64),Z1736,Z1736⟩,(R u53 Z2723 53),Z3618⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3877,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1125 86),Z5958,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2010 103),Z7372,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z352 4),Z4676,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,Z6218,Z1325,Z1325⟩,⟨Z2233,(R Z7736 u31 31),Z2233,Z2233⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z613 15),Z5449,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1500,Z6486,Z1500,Z1500⟩,Z2560,Z3420⟩,⟨⟨(R u86 Z897 86),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u103 Z1802 103),(R Z6688 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2742 117),Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4288 u48 48) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,Z6022,Z1158,Z1158⟩,⟨(R (R Z2055 u39 39) u48 48),Z7477,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z5292 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1372,(R Z6290 u64 64),Z1372,Z1372⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7788 u31 31),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3205⟩,⟨⟨(R u78 Z683 78),(R (R Z5493 u48 48) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1590,Z6519,Z1590,Z1590⟩,Z2645,Z3536⟩,⟨⟨Z964,(R (R Z5780 u106 106) u124 124),Z964,Z964⟩,⟨(R u68 Z1848 68),Z6982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2780 117),Z3735⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),Z6086,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2126 121),Z7639,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z490 u106 106),Z5325,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,Z2344,Z3258⟩,⟨⟨(R u78 Z699 78),(R (R Z5566 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6568 u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,Z2679,Z3575⟩,⟨⟨(R u68 Z999 68),(R Z5811 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z7129,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2821 53),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),(R (R Z5819 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7191,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4580 u106 106) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1224 86),Z6110,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2145,(R Z7656 u31 31),Z2145,Z2145⟩,Z2999⟩,⟨⟨Z523,(R Z5374 u106 106),Z523,Z523⟩,⟨Z1422,Z6370,Z1422,Z1422⟩,Z2353,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u15 Z707 15),(R (R Z5571 u48 48) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1698 65),(R Z6590 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2692,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R (R Z5849 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,(R Z7298 u31 31),Z1965,Z1965⟩,Z2903⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1279 121),Z6174,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R (R Z7704 u31 31) u64 64),Z2212,Z2212⟩,(R Z3050 u124 124)⟩,⟨⟨(R u68 Z574 68),(R (R Z5401 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,Z6442,Z1475,Z1475⟩,(R u103 Z2441 103),Z3359⟩,⟨⟨(R u65 Z840 65),(R (R Z5691 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z6646,Z1761,Z1761⟩,(R u53 Z2728 53),Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,Z5978,Z1130,Z1130⟩,⟨(R u103 Z2021 103),Z7431,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z5215 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,Z6238,Z1336,Z1336⟩,⟨Z2241,Z7744,Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z5470 u106 106) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1525 u14 14) u22 22),Z6495,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,Z2602,Z3489⟩,⟨⟨Z935,(R (R (R Z5768 u48 48) u106 106) u112 112),Z935,Z935⟩,⟨Z1818,Z6702,Z1818,Z1818⟩,(R u117 Z2749 117),Z3712⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4344 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,Z6042,Z1165,Z1165⟩,⟨(R u103 Z2066 103),(R Z7488 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5297 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z6306,Z1384,Z1384⟩,⟨Z2299,(R Z7814 u64 64),Z2299,Z2299⟩,Z3211⟩,⟨⟨(R u78 Z688 78),Z5504,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1601 u96 96),(R Z6532 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2663,Z3550⟩,⟨⟨Z970,(R (R Z5789 u48 48) u112 112),Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R Z7008 u31 31) u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2785 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z5825 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,(R Z7239 u31 31),Z1928,Z1928⟩,(R u117 Z2847 117)⟩,⟨⟨Z225,Z4602,Z225,Z225⟩,⟨(R u57 Z1242 57),Z6126,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,Z7682,Z2154,Z2154⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z544 u79 79),Z5382,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6386,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2382,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1712,(R (R Z6600 u31 31) u64 64),Z1712,Z1712⟩,(R Z2714 u124 124),Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1105 86),Z5853,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1972,(R Z7344 u31 31),Z1972,Z1972⟩,Z2907⟩,⟨⟨(R u4 Z339 4),(R (R Z4666 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,Z6190,Z1300,Z1300⟩,⟨Z2221,Z7723,Z2221,Z2221⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z5405 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R Z6458 u31 31),Z1485,Z1485⟩,(R u57 (R u53 Z2518 53) 57),Z3378⟩,⟨⟨(R u65 Z851 65),(R Z5699 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6666,Z1765,Z1765⟩,(R u53 Z2734 53),Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1148,(R Z5994 u31 31),Z1148,Z1148⟩,⟨(R u103 Z2027 103),(R Z7444 u31 31),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z378 68),(R Z5255 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,Z6254,Z1340,Z1340⟩,⟨Z2258,Z7760,Z2258,Z2258⟩,(R Z3181 u64 64)⟩,⟨⟨Z644,Z5479,Z644,Z644⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6506,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,Z2610,Z3496⟩,⟨⟨Z942,(R (R (R Z5772 u48 48) u106 106) u112 112),Z942,Z942⟩,⟨(R u4 Z1828 4),Z6829,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2753,Z3722⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4486 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1178,Z6058,Z1178,Z1178⟩,⟨(R u57 Z2089 57),Z7576,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2949 57)⟩,⟨⟨Z440,Z5313,Z440,Z440⟩,⟨Z1391,Z6322,Z1391,Z1391⟩,⟨Z2320,Z7849,Z2320,Z2320⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1617 32),Z6546,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2668,Z3563⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z7073 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 (R u86 Z2789 86) 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1039 53),(R (R Z5841 u48 48) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1942,Z7253,Z1942,Z1942⟩,Z2878⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z4623 u48 48) u112 112),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1256,Z6142,Z1256,Z1256⟩,⟨Z2162,Z7689,Z2162,Z2162⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5390 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1452,Z6406,Z1452,Z1452⟩,(R (R Z2395 u106 106) u112 112),Z3337⟩,⟨⟨(R u15 Z723 15),(R (R Z5669 u106 106) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1729,Z6614,Z1729,Z1729⟩,(R Z2718 u124 124),Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3874,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1119 86),Z5864,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1976,(R Z7365 u31 31),Z1976,Z1976⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4671 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,Z6210,Z1311,Z1311⟩,⟨Z2228,Z7728,Z2228,Z2228⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z590 68),(R (R Z5424 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,Z6474,Z1497,Z1497⟩,(R u121 (R u117 Z2544 117) 121),Z3415⟩,⟨⟨(R Z887 u22 22),(R Z5756 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1789,Z6682,Z1789,Z1789⟩,(R u117 Z2738 117),Z3675⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4285 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1153 u31 31),Z6010,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z7460 u31 31) u64 64),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z392 1),(R Z5275 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u31 31),Z6274,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2268 u48 48),(R Z7768 u64 64),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3197⟩,⟨⟨(R u78 Z680 78),(R (R Z5490 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u86 Z1544 86),Z6515,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2634,Z3505⟩,⟨⟨Z956,(R (R Z5776 u106 106) u124 124),Z956,Z956⟩,⟨(R u4 Z1836 4),Z6921,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2758 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4560 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1187 32),Z6074,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2121 121),(R (R Z7604 u31 31) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z466 u14 14),(R (R Z5320 u48 48) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1395 32),Z6338,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2330,Z3246⟩,⟨⟨(R u78 Z696 78),Z5558,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6554,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,Z2675,Z3570⟩,⟨⟨(R u4 Z987 4),Z5803,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),Z7123,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2810 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5845 u48 48) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1949,(R Z7286 u64 64),Z1949,Z1949⟩,Z2891⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4652 u48 48) u112 112),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1271 121),Z6158,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z7694,Z2196,Z2196⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5397 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1470 u31 31),Z6422,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u15 Z2417 15),Z3352⟩,⟨⟨(R u1 Z817 1),(R (R Z5687 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,Z6630,Z1738,Z1738⟩,(R u53 Z2724 53),Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3878,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1126 86),Z5962,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2012 103),(R Z7391 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z353 4),Z4680,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1327,Z6222,Z1327,Z1327⟩,⟨Z2235,(R Z7737 u31 31),Z2235,Z2235⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z615 15),(R Z5465 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1501 32),(R Z6490 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2576,Z3422⟩,⟨⟨(R u86 Z901 86),(R Z5762 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u103 Z1803 103),Z6690,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2744 117),Z3696⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4291,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,(R Z6026 u64 64),Z1160,Z1160⟩,⟨(R Z2056 u48 48),Z7481,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5293 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z6294,Z1373,Z1373⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7790 u31 31) u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3206⟩,⟨⟨(R u78 Z684 78),Z5494,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1592,Z6526,Z1592,Z1592⟩,Z2647,Z3539⟩,⟨⟨Z966,(R (R Z5783 u106 106) u124 124),Z966,Z966⟩,⟨(R u68 Z1851 68),(R Z6983 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2781 117),Z3737⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1205 u22 22),Z6090,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2128 121),Z7640,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z493,Z5326,Z493,Z493⟩,⟨(R u32 Z1407 32),Z6354,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2345,Z3259⟩,⟨⟨(R u78 Z701 78),(R (R Z5567 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1663 1),(R Z6570 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2680,Z3577⟩,⟨⟨(R u68 Z1002 68),(R Z5815 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z7142 u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2833 117),Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30051 ok30051)
