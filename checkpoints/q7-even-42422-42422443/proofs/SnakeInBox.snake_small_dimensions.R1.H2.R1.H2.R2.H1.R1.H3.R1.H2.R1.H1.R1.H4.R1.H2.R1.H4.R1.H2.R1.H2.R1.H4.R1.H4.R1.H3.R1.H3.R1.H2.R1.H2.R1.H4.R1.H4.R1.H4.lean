import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s27287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 90117) (lf 90117)) (node (lf 122608365592719) (lf 1026940570868416602) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 1022408384273760268) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 7674638249566820237332) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1253521) (lf 3227993) (lf 1253521) (lf 1253521)) (node (lf 11879653541) (lf 8855247890182446678046) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027648652) (lf 1022418281220735008) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980517101) (lf 7969930271034297679894) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 119855827861509) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 8486340042399976734772) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 134154915709076) (lf 127558583386204) (lf 134154915709076) (lf 134154915709076)) (node (lf 2056419) (lf 7969849211738563002400) (lf 2056419) (lf 2056419))) (node (node (lf 10404224882845061103626) (lf 1144013269854748677) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 9298276008120105762874) (lf 1531963) (lf 1531963)) (node (lf 12913288357382577635358) (lf 8191029986742780477454) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 2089211) (lf 1153025970560024632) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 3422871587) (lf 1080989262411497477) (lf 3422871587) (lf 3422871587)) (node (lf 7047028807) (lf 1022431474152505358) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 8191291198819703324692) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 9298122870339612098590) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 1044959919126413348) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 720660608948895770) (lf 1974511) (lf 1974511))) (node (node (lf 10268876947) (lf 981871589111578654) (lf 10268876947) (lf 10268876947)) (node (lf 31339638579237) (lf 8412697181293080428596) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 6789077436038792790028) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 8560226086891635212320) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797013) (lf 1116994971229945914) (lf 10805797013) (lf 10805797013)) (node (lf 4228341807) (lf 9150621000632472748108) (lf 4228341807) (lf 4228341807)) (node (lf 14967054545) (lf 720654011879129102) (lf 14967054545) (lf 14967054545)) (node (lf 141304358953183) (lf 1153040264614051902) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 1117019160485757030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 6051252714582900473878) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 25840603750411) (lf 3408241) (lf 25840603750411) (lf 25840603750411)) (node (lf 129754184581260) (lf 9297969756748374245422) (lf 129754184581260) (lf 129754184581260)) (node (lf 14027432137) (lf 1022425979412856888) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363505) (lf 6789140497428692369440) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429659287) (lf 1080959577006932014) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296204436) (lf 9298276004821570879540) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384921) (lf 7969786150348663422988) (lf 14564384921) (lf 14564384921)) (node (lf 2040055) (lf 8560226089090658467876) (lf 2040055) (lf 2040055))) (node (node (lf 34636831121431) (lf 1035940073541779532) (lf 34636831121431) (lf 34636831121431)) (node (lf 17114325167) (lf 9372062999808240975958) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 1153029266276384782) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 8560262136579375169606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335877) (lf 3293511) (lf 335877) (lf 335877)) (node (lf 8486285992611741450374) (lf 1135043454465704056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 1022407285701640218) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 6789194535126662774806) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 9150566940944269787182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1044959921273897028) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 792721501521838112) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 981883680853491719) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287270038) (lf 9371909862027747311674) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825607806998102042) (lf 8560262104693537964044) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905641238713) (lf 8191210149419573297200) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614550765582) (lf 1026938371710943318) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 97322144410151951708749891) (lf 9372081021903331885156) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108474179749) (lf 7674539170375017906196) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 140753058463836) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3195163) (lf 90119) (lf 90119)) (node (lf 8191210140627843072142) (lf 1080983766262743130) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217821732469624815622) (lf 1022425976460066828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 1153018271562596372) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646745) (lf 3359067) (lf 1646745) (lf 1646745)) (node (lf 15637815465) (lf 7527109338470707314718) (lf 15637815465) (lf 15637815465)) (node (lf 14966988943) (lf 1022425977802244128) (lf 14966988943) (lf 14966988943)) (node (lf 15906676941) (lf 8560262110191096102934) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 136348502523909) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 9371783757939645825076) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 140753059471464) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 1153025968949411872) (lf 1859763) (lf 1859763))) (node (node (lf 10671579283) (lf 963872583899070522) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124557991190806554) (lf 8855401037858544992332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 6789095451536813932558) (lf 1827031) (lf 1827031)) (node (lf 8389501021) (lf 936849883737489464) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1117018059967332359) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 140754333843470) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 1044916484390486036) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 11879669925) (lf 8486529181489698734110) (lf 11879669925) (lf 11879669925)) (node (lf 1513254010118275088) (lf 1022425978204897318) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16040911023) (lf 7231952423892539605018) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 1116979578067157022) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 9298140896832749518900) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 6125039685380314759180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 999887084515459104) (lf 16443547829) (lf 16443547829))) (node (node (lf 87971266199692) (lf 1135009369739460666) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 14966988961) (lf 1153011674090078222) (lf 14966988961) (lf 14966988961)) (node (lf 9445881521099734106334) (lf 1153043563148984382) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 122887) (lf 3522881) (lf 122887) (lf 122887)) (node (lf 10846892702916925472774) (lf 1144040758115811430) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679563) (lf 1022407285433204758) (lf 1679563) (lf 1679563)) (node (lf 909421) (lf 7010483406417541988374) (lf 909421) (lf 909421))) (node (node (lf 11745239183) (lf 3506545) (lf 11745239183) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 8043618181331607306286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16174948553) (lf 1044959920468590648) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 1153011675298037792) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7895918115861830975622) (lf 1144009971790233646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819308695) (lf 8043699252721969889338) (lf 12819308695) (lf 12819308695)) (node (lf 2040025) (lf 7674674273965792755724) (lf 2040025) (lf 2040025)) (node (lf 16577781975) (lf 1153022670817132582) (lf 16577781975) (lf 16577781975))) (node (node (lf 52231030448159) (lf 1117004866700378188) (lf 52231030448159) (lf 52231030448159)) (node (lf 516145) (lf 9298194960918998990938) (lf 516145) (lf 516145)) (node (lf 1859779) (lf 8560262105793049591822) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 1153049061244076102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3457357) (lf 598033) (lf 598033)) (node (lf 3825541159) (lf 1144050653854679160) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 1022421579353014298) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 7969786155846221561878) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3473789) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 9150611976940543574062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 124807858061382) (lf 14564352197) (lf 14564352197)) (node (lf 811091) (lf 7010591498306157215776) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 1035926877187244037) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 9371927876426256826426) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 1153049057351761932) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136904835801273) (lf 7674737344151785357360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521357582479) (lf 1035945571099918422) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 9372063008604333998182) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 6493974571253223391252) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211535)))) (node (node (node (node (lf 286731) (lf 3490079) (lf 286731) (lf 286731)) (node (lf 2214846481) (lf 1135026961187028997) (lf 2214846481) (lf 2214846481)) (node (lf 14430036163) (lf 140752723214348) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243881) (lf 8560117993903508357140) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 3154468899) (lf 9371783745845017919518) (lf 3154468899) (lf 3154468899)) (node (lf 14966907023) (lf 1022439171941974048) (lf 14966907023) (lf 14966907023)) (node (lf 7584211047) (lf 1153043560464629782) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 810734803271188510) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8486421107193269551156) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 7674485122781442850828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 8560172043696106668064) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 1026922976333217797) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998013082) (lf 8412697194487219961932) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826975) (lf 8191048001141289992206) (lf 1826975) (lf 1826975)) (node (lf 140754468946164) (lf 1153043562746331192) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 1135032459483644004) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 1022408384810631188) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 6789095455934860443670) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1207006482650996740) (lf 3424615) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 15906250917) (lf 9298239963929923944478) (lf 15906250917) (lf 15906250917)) (node (lf 12396716465226405969936) (lf 140752723427366) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 8191237158922709663770) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1134993976576671774) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 9298185932829023305780) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 7231844329804901122060) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1153043561135718432) (lf 8121147495) (lf 8121147495))) (node (node (lf 10335977612) (lf 963882479503720524) (lf 10335977612) (lf 10335977612)) (node (lf 69823216705567) (lf 9371927891819419615318) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248755873) (lf 1153018271159943182) (lf 17248755873) (lf 17248755873)) (node (lf 141304358969585) (lf 1153035866970128452) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1171591) (lf 3195205) (lf 1171591) (lf 1171591)) (node (lf 10847144907794593103878) (lf 1135039055815114757) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 1022424877619511318) (lf 1663171) (lf 1663171)) (node (lf 909355) (lf 720658409925640214) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 9150422825756193669166) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151171) (lf 1130525565012131902) (lf 5839151171) (lf 5839151171)) (node (lf 9445818464107210014928) (lf 7674593220167616217120) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825410071) (lf 918833285130780677) (lf 3825410071) (lf 3825410071)) (node (lf 12819259559) (lf 9150503897146556252218) (lf 12819259559) (lf 12819259559)) (node (lf 16711885001) (lf 1153025967607234572) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 8560262118987189125158) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636696870927) (lf 1135019264605519879) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228259873) (lf 9298276025712291807322) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280644) (lf 1153043559927758862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 140751447752784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (node (lf 7046766629) (lf 6862972508620426952734) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 1022431474957811738) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023323630321834) (lf 7231952421693516349462) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 7583703081) (lf 9298239972726016966702) (lf 7583703081) (lf 7583703081)) (node (lf 14564237461) (lf 124808529150032) (lf 14564237461) (lf 14564237461)) (node (lf 2023669) (lf 7969822190140798730272) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 1080962875676033076) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 9371972912422530613306) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 191321265094732) (lf 5903633721598635327502) (lf 191321265094732) (lf 191321265094732)) (node (lf 9187586568371679461560) (lf 1153040263674527792) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 105014032031895) (lf 1117010364392734806) (lf 105014032031895) (lf 105014032031895)) (node (lf 11953940561512800755716) (lf 9372081028500401651824) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273252903) (lf 8560009907512451268628) (lf 57731273252903) (lf 57731273252903)) (lf 3195157)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 1144034161180262490) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1022407284896333838) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 1153029266679037972) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 3244381) (lf 9597722763) (lf 9597722763)) (node (lf 1400995) (lf 8043744273325080887326) (lf 1400995) (lf 1400995)) (node (lf 1071971074081079438) (lf 1022418281489170468) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7449927727) (lf 7010483408616565243930) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243006692703223812) (lf 918821190502694917) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1466515) (lf 9371864822732938641460) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 8559955859918876213260) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 8560181050895361425440) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698373275) (lf 1080966172666970117) (lf 14698373275) (lf 14698373275)) (node (lf 1024059) (lf 8855464088253328293964) (lf 1024059) (lf 1024059)) (node (lf 14967070879) (lf 7010483402019495477262) (lf 14967070879) (lf 14967070879)) (node (lf 14093884496544902529086) (lf 8191246185913173721150) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3309881) (lf 172037) (lf 172037)) (node (lf 15369281699) (lf 1080990361923141637) (lf 15369281699) (lf 15369281699)) (node (lf 15638012101) (lf 1022424877485293588) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 693636812161368086) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758505101) (lf 3391851) (lf 13758505101) (lf 13758505101)) (node (lf 129754184630436) (lf 6862999539014284247086) (lf 129754184630436) (lf 129754184630436)) (node (lf 16174948553) (lf 124806381666352) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 999883785980575770) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 84023517438318590189256710) (lf 918829990555516974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296319140) (lf 9298194940028278063156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900403601495359512) (lf 7231862344203410636812) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798679) (lf 7010591500505180471332) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454287) (lf 1026932874152804428) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 9150666042126304673878) (lf 17114325179) (lf 17114325179)) (node (lf 140752388292768) (lf 1153022669206519822) (lf 140752388292768) (lf 140752388292768)) (node (lf 17249050865) (lf 7969930297422576746566) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 139271) (lf 3342661) (lf 139271) (lf 139271)) (node (lf 15503532199) (lf 1144046255204073477) (lf 15503532199) (lf 15503532199)) (node (lf 14698504331) (lf 124804636835862) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 6789140491931134230550) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3449251) (lf 5435957263) (lf 5435957263)) (node (lf 131404458762415) (lf 9150503890549486485550) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794259) (lf 1022431477776384068) (lf 1794259) (lf 1794259)) (node (lf 9445818464106941382832) (lf 6789194540624220913696) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5972893717) (lf 963869285229969460) (lf 5972893717) (lf 5972893717)) (node (lf 16577454231) (lf 8486466146488078221370) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825608357357961290) (lf 1153029266142167052) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956300009) (lf 7674674293757002055728) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 52228882882575) (lf 1144026464598868044) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825606689) (lf 9371981942711529554020) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 6493929535256949604372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 999917870841036888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187973) (lf 3408215) (lf 1187973) (lf 1187973)) (node (lf 11342766245) (lf 7527082316872943042590) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697860) (lf 1044959918455324698) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501029) (lf 855766398747000854) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 7527109350565335220276) (lf 16174686383) (lf 16174686383)) (node (lf 118761350267028) (lf 140754334384208) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007219) (lf 1153022670414479392) (lf 2007219) (lf 2007219))) (node (node (lf 50029859659795) (lf 1116991672695062580) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622825) (lf 9371981919621785370682) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 7010438366023221690382) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 1153043562209460272) (lf 1040507) (lf 1040507))) (node (node (lf 122608365592731) (lf 1144031961552699397) (lf 122608365592731) (lf 122608365592731)) (node (lf 13758963909) (lf 1022399588180606988) (lf 13758963909) (lf 13758963909)) (node (lf 131407143297191) (lf 6494001592850987663380) (lf 131407143297191) (lf 131407143297191)) (lf 3326229))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 1035947767908483077) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 56630687883331) (lf 1022413881831981068) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 7969786154746709934100) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1384593) (lf 3277145) (lf 1384593) (lf 1384593)) (node (lf 12416524453) (lf 9150395795362336374814) (lf 12416524453) (lf 12416524453)) (node (lf 14966989003) (lf 1130504672277626912) (lf 14966989003) (lf 14966989003)) (node (lf 16175177933) (lf 8191291199919214952470) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422773267) (lf 125353386082309) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 8855274923874838855732) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 17181728860) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 855771896305139744) (lf 2056403) (lf 2056403))) (node (node (lf 10404368998033136959498) (lf 1144013270325116980) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228341787) (lf 9372062984415078187066) (lf 4228341787) (lf 4228341787)) (node (lf 1576329145188302878) (lf 8559964868217642598414) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 2056411) (lf 7674728341350577111096) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1080989263820882020) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1022435872199081998) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 8560226080294565445652) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 8412697169198452523038) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 140752723410980) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 8191075029336124031002) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 981871589245796382) (lf 12147925139) (lf 12147925139)) (node (lf 3557187621) (lf 8486484157588052852788) (lf 3557187621) (lf 3557187621)) (node (lf 135804116066455) (lf 7674521151578461880332) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 1153035864554209312) (lf 2072821) (lf 2072821))) (node (node (lf 10805797005) (lf 1135009369000722437) (lf 10805797005) (lf 10805797005)) (node (lf 4228341791) (lf 9150666036628746534988) (lf 4228341791) (lf 4228341791)) (node (lf 17248805081) (lf 8191075022739054264334) (lf 17248805081) (lf 17248805081)) (node (lf 141304358953151) (lf 999903577189875774) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 1135033558256893957) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 140752723279892) (lf 6107537483) (lf 6107537483)) (node (lf 9150634525732254580904) (lf 6125039690877872898070) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81604190059559036492267526) (lf 3441009) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 9371756733043346669614) (lf 1433647) (lf 1433647)) (node (lf 132505178579145) (lf 1022431476971077688) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 7231862355198526914592) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546515) (lf 1116988373152940039) (lf 10671546515) (lf 10671546515)) (node (lf 12819308723) (lf 9372062981116543303732) (lf 12819308723) (lf 12819308723)) (node (lf 14564384969) (lf 8560081960708442816524) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 1153035864822644772) (lf 17114783975) (lf 17114783975))) (node (node (lf 52229017165847) (lf 1080976068271767557) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325151) (lf 9372081014206750490710) (lf 17114325151) (lf 17114325151)) (node (lf 811075) (lf 1153030365788028942) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 999907975236386886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598021) (lf 3342663) (lf 598021) (lf 598021)) (node (lf 1384489) (lf 1135043454599921784) (lf 1384489) (lf 1384489)) (node (lf 59929625501773) (lf 1022408385213284378) (lf 59929625501773) (lf 59929625501773)) (node (lf 1958115) (lf 7010555464011580047382) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 3391869) (lf 5436088337) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 9298140893534214635566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 140752723673156) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 8191147090228696973344) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 981883683873701940) (lf 10805780631) (lf 10805780631)) (node (lf 1107986675349635222) (lf 8486484160886587736122) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245001371) (lf 140746884349964) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303956185305) (lf 1153025970023153712) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521357615255) (lf 1026938371845161046) (lf 88521357615255) (lf 88521357615255)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 8559982885914686996500) (lf 130307497435301) (lf 130307497435301)) (lf 3260685)))) (node (node (node (node (lf 155655) (lf 3244315) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 1080983766396960858) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504451858438) (lf 1022431474018287628) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755045) (lf 7010591491709087449108) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646761) (lf 3391835) (lf 1646761) (lf 1646761)) (node (lf 15637881001) (lf 8486340030305348829214) (lf 15637881001) (lf 15637881001)) (node (lf 14966939847) (lf 1022431475360464928) (lf 14966939847) (lf 14966939847)) (node (lf 1941733) (lf 999881586957320214) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 138547525812229) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 7896125296833490157620) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 140754334580840) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7674728328156437577760) (lf 1728691) (lf 1728691))) (node (node (lf 10671579275) (lf 981886979388424197) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276699) (lf 9150548943038434689100) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587351) (lf 7010456380421731205134) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347548) (lf 8191291218610912624696) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1117018060974129252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 1022399588717477908) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 8560289130689348747284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206973497100812292) (lf 3457381) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879669901) (lf 9298185920734395400222) (lf 11879669901) (lf 11879669901)) (node (lf 12396716465226405969936) (lf 1022431475763118118) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2089199) (lf 7674674281662374150170) (lf 2089199) (lf 2089199))) (node (node (lf 1253525) (lf 1134993975837704197) (lf 1253525) (lf 1253525)) (node (lf 3557072917) (lf 9371927873127721943092) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 6493974566855176880140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007221) (lf 1044923081460252704) (lf 2007221) (lf 2007221))) (node (node (lf 87971266199692) (lf 1144016568994218042) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341855) (lf 8855419057754612645974) (lf 8523341855) (lf 8523341855)) (node (lf 17248805025) (lf 1153012773601722382) (lf 17248805025) (lf 17248805025)) (node (lf 9445881521099734106302) (lf 1153049060707205182) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1144040758250029158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 1022408384944848918) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 7231844335302459260950) (lf 893003) (lf 893003))) (node (node (lf 11745222795) (lf 3359091) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 8412553062806469427246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 140752723574840) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 6494001599448057430048) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1253401) (lf 1144009971924451374) (lf 1253401) (lf 1253401)) (node (lf 16577454265) (lf 8412634134196832010298) (lf 16577454265) (lf 16577454265)) (node (lf 1777817) (lf 828739303424589836) (lf 1777817) (lf 1777817)) (node (lf 2023655) (lf 1153025969352065062) (lf 2023655) (lf 2023655))) (node (node (lf 17044242358287) (lf 1117004866834595916) (lf 17044242358287) (lf 17044242358287)) (node (lf 516129) (lf 9150666044325327929434) (lf 516129) (lf 516129)) (node (lf 1859747) (lf 1153040261392826382) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 8560262142076933308496) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 3490125) (lf 598041) (lf 598041)) (node (lf 7046766631) (lf 1144052852273938437) (lf 7046766631) (lf 7046766631)) (node (lf 100344237589254090412032012) (lf 1130507970409906202) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859755) (lf 792716003963699222) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3506557) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 8855473078959908634670) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 1022439174492110918) (lf 14564352149) (lf 14564352149)) (node (lf 811059) (lf 7231952427191074488352) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 1035926879402246196) (lf 12416393365) (lf 12416393365)) (node (lf 3825639449) (lf 8486529196882861523002) (lf 3825639449) (lf 3825639449)) (node (lf 1126020317460381850) (lf 6493920524759159963662) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445854497302812360920) (lf 1153030368069730352) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014166282391) (lf 1080981567239487574) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953832472922519257092) (lf 9372081023002843512934) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003056068993060733092) (lf 6789122476433113088020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244303)))) (node (node (node (node (lf 548875) (lf 3522847) (lf 548875) (lf 548875)) (node (lf 1297054836638023696) (lf 1135026961791287386) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15503777987) (lf 1022398488803180558) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 855765299235373076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812045835) (lf 3539291) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 8043699237328807100446) (lf 3959808043) (lf 3959808043)) (node (lf 16040845455) (lf 1044959918857977888) (lf 16040845455) (lf 16040845455)) (node (lf 8523751535) (lf 1153049058022850582) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 810734803405406238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8855355988668131672116) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1152999579327774732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 1153029267484344352) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111123) (lf 1035930177802911802) (lf 14698111123) (lf 14698111123)) (node (lf 1126002723126591642) (lf 9298140910026889052236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587295) (lf 1153006176531857422) (lf 17114587295) (lf 17114587295)) (node (lf 139105000128748) (lf 1153049060304551992) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 1144039658134208517) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 1022413882368851988) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 7010456384819777716246) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 15906250893) (lf 9372026940224896368670) (lf 15906250893) (lf 15906250893)) (node (lf 1712333) (lf 1022418282294476848) (lf 1712333) (lf 1712333)) (node (lf 62129454063665) (lf 8191291202118238208026) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 1144001175697211422) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 9371972909123995729972) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 7674566187574735667212) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 1153049058693939232) (lf 8121147479) (lf 8121147479))) (node (node (lf 10738630796) (lf 981896877879017548) (lf 10738630796) (lf 10738630796)) (node (lf 69823216607263) (lf 9150611998930776129622) (lf 69823216607263) (lf 69823216607263)) (node (lf 17248690337) (lf 828740402936217614) (lf 17248690337) (lf 17248690337)) (node (lf 17249067257) (lf 140750642446404) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 1135039056419192944) (lf 11342766243) (lf 11342766243)) (node (lf 1794251) (lf 1022425977131155478) (lf 1794251) (lf 1794251)) (node (lf 811083) (lf 8191075027137100775446) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3375481) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155303) (lf 9297996778346138517550) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586627) (lf 1044959920871243838) (lf 6107586627) (lf 6107586627)) (node (lf 9445818464107210014896) (lf 747685505248051232) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972893719) (lf 918833288956182580) (lf 5972893719) (lf 5972893719)) (node (lf 12819259543) (lf 9298077849736501100602) (lf 12819259543) (lf 12819259543)) (node (lf 1794139) (lf 7674728317161321299980) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 1044926379995136038) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52228882915343) (lf 1135019265344110668) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 9372081016405773746266) (lf 466993) (lf 466993)) (node (lf 107598678076773038304280612) (lf 1153049057485979662) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 8560289163674697580624) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3260753) (lf 1253511) (lf 1253511)) (node (lf 3825606697) (lf 9297942726354516951070) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 124804905271322) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 7674674279463350894614) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 7583703057) (lf 9298276001523035996206) (lf 7583703057) (lf 7583703057)) (node (lf 16443449493) (lf 1044959922079203408) (lf 16443449493) (lf 16443449493)) (node (lf 2056437) (lf 828750298540867616) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 1116991671687872517) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 8855473085556978401338) (lf 12416622761) (lf 12416622761)) (node (lf 191323345494106) (lf 6124994650483552600078) (lf 191323345494106) (lf 191323345494106)) (node (lf 9445854497302006923448) (lf 999895880608481328) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122606218076311) (lf 1135024762163740677) (lf 122606218076311) (lf 122606218076311)) (node (lf 13490495683) (lf 9372081032898448162936) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 1153009475469443092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227925)))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1035953265466703877) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1022408384407977998) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 7674737328758622568468) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3342685) (lf 10403029131) (lf 10403029131)) (node (lf 1532075) (lf 8412679154799943008286) (lf 1532075) (lf 1532075)) (node (lf 1071978771065159822) (lf 1022425978070679588) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523735087) (lf 7231844337501482516506) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 918821194462494750) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 8043744285419708792884) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 5903633720499123699724) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 1153030366995988512) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008776339) (lf 1080966174076698682) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389091381) (lf 9150611993433217990732) (lf 8389091381) (lf 8389091381)) (node (lf 17114587351) (lf 7231844330904412749838) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 1153030369009254462) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 303109) (lf 3391803) (lf 303109) (lf 303109)) (node (lf 12148088997) (lf 1080990363332509798) (lf 12148088997) (lf 12148088997)) (node (lf 14564335817) (lf 1022425976996937748) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 8191048005539336503318) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1679501) (lf 3457387) (lf 1679501) (lf 1679501)) (node (lf 1062946280492531852) (lf 7527082325669036064814) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1974481) (lf 1044959919931719728) (lf 1974481) (lf 1974481)) (node (lf 13577312605488510795824) (lf 1153043560733065242) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 963865986829303854) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098979476296319124) (lf 9371981916323250487348) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549304248486395928) (lf 6789194529629104635916) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114800375) (lf 7674674287159932289060) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636831121435) (lf 1026932874287022156) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 9298239994716249522262) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752388227232) (lf 855762000700489742) (lf 140752388227232) (lf 140752388227232)) (node (lf 17249018097) (lf 8191291226307494019142) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 204807) (lf 3162439) (lf 204807) (lf 204807)) (node (lf 11745419427) (lf 1144046255673950320) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 1022439171270885398) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 7231862349700968775702) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 131403519221903) (lf 9298077843139431333934) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 1022435875822960708) (lf 1728707) (lf 1728707)) (node (lf 9445818463007429755056) (lf 7231916398394055458848) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825475609) (lf 963869285364187188) (lf 3825475609) (lf 3825475609)) (node (lf 16577257623) (lf 8855401027962940342330) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357961242) (lf 7969930265536739541004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456473) (lf 8191183127821809025072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52231030431767) (lf 981902375437156438) (lf 52231030431767) (lf 52231030431767)) (node (lf 1441185969377509408) (lf 9298240002412830916708) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 130307766132933) (lf 6789077440436839301140) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 140751984623704) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253509) (lf 3424599) (lf 1253509) (lf 1253509)) (node (lf 11879653543) (lf 7896017198347805163550) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 1022407286104293408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693645) (lf 1153025968278323222) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 98965106622469) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 7896044232040197341236) (lf 132503030849705) (lf 132503030849705)) (node (lf 134154915823764) (lf 1022439175700070488) (lf 134154915823764) (lf 134154915823764)) (node (lf 2023651) (lf 7231979448788838760480) (lf 2023651) (lf 2023651))) (node (node (lf 50029859659787) (lf 1135006070465789957) (lf 50029859659787) (lf 50029859659787)) (node (lf 16711622809) (lf 9150666026733141884986) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938719) (lf 7305586271203111387150) (lf 52232909938719) (lf 52232909938719)) (node (lf 1007707) (lf 1153049059767681072) (lf 1007707) (lf 1007707))) (node (node (lf 105014031999119) (lf 1144031962022789206) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369576645) (lf 1022401787203895308) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 6789194534027151147028) (lf 135805189808295) (lf 135805189808295)) (lf 3162391))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 1035947769988956250) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027664485213765386246) (lf 1022421578413490188) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 792714904452071444) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646737) (lf 3293529) (lf 1646737) (lf 1646737)) (node (lf 15637749925) (lf 9297969747952281223198) (lf 15637749925) (lf 15637749925)) (node (lf 14966988999) (lf 1022421579755667488) (lf 14966988999) (lf 14966988999)) (node (lf 1974509) (lf 8560226081394077073430) (lf 1974509) (lf 1974509))) (node (node (lf 10134659219) (lf 126452897726469) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 9150422829054728552500) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 1044959923018727518) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056371) (lf 8191210140623480274976) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426501148690) (lf 1144013270459334708) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3959840811) (lf 9372080998813587701818) (lf 3959840811) (lf 3959840811)) (node (lf 1827035) (lf 1153003977508569102) (lf 1827035) (lf 1827035)) (node (lf 2056379) (lf 882806688208945208) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 1080989262411497479) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 1044959917650018318) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659657) (lf 1153035863748902932) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13624369291) (lf 3375461) (lf 13624369291) (lf 13624369291)) (node (lf 12550758563) (lf 8855419026968287068190) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 1022413883576811558) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 1153009475872096282) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220755) (lf 1035914782559158277) (lf 1220755) (lf 1220755)) (node (lf 3825639461) (lf 8855419039062914973748) (lf 3825639461) (lf 3825639461)) (node (lf 9076798002144061571270) (lf 8559964867118130970636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 8560262115688654241824) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094669) (lf 1135009369605242938) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 9298239989218691383372) (lf 8523341883) (lf 8523341883)) (node (lf 14967054497) (lf 8560009904213916385294) (lf 14967054497) (lf 14967054497)) (node (lf 141304358887615) (lf 140750239793214) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 25841275035683) (lf 1135033558995271782) (lf 25841275035683) (lf 25841275035683)) (node (lf 6107521091) (lf 1022401787874983958) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579047833768) (lf 6493974572352735019030) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961376916589078724614) (lf 3457393) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189316623) (lf 7527109347266800336942) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948557) (lf 124806918537272) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347121) (lf 7674584212968361459744) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642899) (lf 1135002771930857477) (lf 14429642899) (lf 14429642899)) (node (lf 12416606359) (lf 9372080995515052818484) (lf 12416606359) (lf 12416606359)) (node (lf 16711885015) (lf 1153018271025725452) (lf 16711885015) (lf 16711885015)) (node (lf 17114783959) (lf 1153049058962374692) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636831121423) (lf 1080976069681348684) (lf 34636831121423) (lf 34636831121423)) (node (lf 1144019321196232862) (lf 8486529214475047567450) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876195) (lf 8560226076996030562318) (lf 1876195) (lf 1876195)) (node (lf 3260675) (lf 140750776664134) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204817) (lf 3375437) (lf 204817) (lf 204817)) (node (lf 2751782949) (lf 1144050653720461432) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 1130494776270176282) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958091) (lf 7231916392896497319958) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 8486529190285791756334) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 1022431477910601798) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 8560081971703559094304) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 1026919677798285317) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287171734) (lf 8855419042361449857082) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126021967331868874) (lf 8560289126291302236172) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141303956185273) (lf 8191237171017337569328) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615247) (lf 1035945568885194757) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624713411) (lf 9298240003512342544486) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 6051252713483388846100) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326221)))) (node (node (node (node (lf 548871) (lf 3277083) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 1117012563281772634) (lf 1318945) (lf 1318945)) (node (lf 14430052551) (lf 1022439170599796748) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 7231952420594004721684) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379454317793767374980) (lf 3440987) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8560118009301034123428) (lf 8855274911780210950174) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13624729743) (lf 1022435873407041568) (lf 13624729743) (lf 13624729743)) (node (lf 2072813) (lf 1044917583902113814) (lf 2072813) (lf 2072813))) (node (node (lf 14161207443) (lf 139647037456389) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 8043699249423435006004) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 5903597691702104670220) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 882793494069411872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550660251) (lf 981886982274367546) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078634) (lf 9298122895628379537484) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967038111) (lf 7305604285601620901902) (lf 14967038111) (lf 14967038111)) (node (lf 1153060609606975724) (lf 8560226100085774745656) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1135032458745249797) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1022405086275698708) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 1153049057888632852) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797105876965343236) (lf 3359079) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11476967565) (lf 9298194927933650157598) (lf 11476967565) (lf 11476967565)) (node (lf 1513271052884082704) (lf 1022439172344627238) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 17114718383) (lf 8191210137324945391642) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147957909) (lf 1134993976442454046) (lf 12147957909) (lf 12147957909)) (node (lf 93091568007182266614972436) (lf 8486529193584326639668) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 6789122472035066576908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 140748226527264) (lf 2023543) (lf 2023543))) (node (node (lf 10738679956) (lf 963882476215304197) (lf 10738679956) (lf 10738679956)) (node (lf 34638576082975) (lf 9150566962934502342742) (lf 34638576082975) (lf 34638576082975)) (node (lf 17248755921) (lf 7674638246268285353998) (lf 17248755921) (lf 17248755921)) (node (lf 9408965512754617893054) (lf 8560181070686570725444) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3424579) (lf 319495) (lf 319495)) (node (lf 10847144904496058220550) (lf 1117024657909678192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698520779) (lf 1022413882503069718) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 7305631311597431685142) (lf 909411) (lf 909411))) (node (node (lf 11745353871) (lf 3391859) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 8486340039101441851438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1022431477373730878) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 6789149504627947126816) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 837768495663366196) (lf 1677910037) (lf 1677910037)) (node (lf 12416508055) (lf 8486421110491804434490) (lf 12416508055) (lf 12416508055)) (node (lf 16711885001) (lf 8191183108030599725068) (lf 16711885001) (lf 16711885001)) (node (lf 2023639) (lf 8560226090190170095654) (lf 2023639) (lf 2023639))) (node (node (lf 34636696870935) (lf 1135019264605519877) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228325425) (lf 9298239996915272777818) (lf 4228325425) (lf 4228325425)) (node (lf 1876069) (lf 999877188910809102) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1153040265822011472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3178833) (lf 598057) (lf 598057)) (node (lf 3288670245) (lf 1144052852743716988) (lf 3288670245) (lf 3288670245)) (node (lf 100344827885064449117683724) (lf 1022424877887946778) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056395) (lf 8191147084731138834454) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 3359103) (lf 14026940559) (lf 14026940559)) (node (lf 7583703087) (lf 9150620984139798331438) (lf 7583703087) (lf 7583703087)) (node (lf 14161584277) (lf 1044959921408114758) (lf 14161584277) (lf 14161584277)) (node (lf 679987) (lf 7305739403486046912544) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 1080962874132037637) (lf 14563877013) (lf 14563877013)) (node (lf 8120639541) (lf 8855464078357723643962) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956382669815962) (lf 1153002877996924942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 8191291214212866113584) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326807) (lf 1080981567373705302) (lf 122606352326807) (lf 122606352326807)) (node (lf 97926681079912863791333380) (lf 9298276037806919712880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 7231844334202947633172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260687)))) (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 1319071) (lf 1135026961925505114) (lf 1319071) (lf 1319071)) (node (lf 15503909063) (lf 1022399588314824718) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 8191210134026410508308) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812062219) (lf 3178845) (lf 1812062219) (lf 1812062219)) (node (lf 10994520702000933650442) (lf 9298077834343338311710) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978771065159878) (lf 140752723378208) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584210991) (lf 6493974574551758274586) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 837756401035460638) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 9150503893848021368884) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 6493920523659648335884) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7674737335355692335136) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 1035930175722176519) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9371927886321861476428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 6493974567954688507918) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 1153029269497610302) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342749859) (lf 1144039658604183652) (lf 11342749859) (lf 11342749859)) (node (lf 14027399365) (lf 1022418280415428628) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 7305604289999667413014) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13758472331) (lf 3309929) (lf 13758472331) (lf 13758472331)) (node (lf 15906152589) (lf 9298275992726942973982) (lf 15906152589) (lf 15906152589)) (node (lf 16174948557) (lf 1022425978875985968) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 8560226083593100328986) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830836371475) (lf 1144001175831429150) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 8855473082258443518004) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 720652912367501324) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800679) (lf 6789194542823244169252) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 981896878013235276) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 9298185951520720978006) (lf 12819325103) (lf 12819325103)) (node (lf 140752388292816) (lf 8191183109130111352846) (lf 140752388292816) (lf 140752388292816)) (node (lf 17249067249) (lf 1153043563551637572) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1368199) (lf 3260741) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 1135039055815114759) (lf 11745435815) (lf 11745435815)) (node (lf 1663115) (lf 1022431474689376278) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 8560009908611962896406) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3408249) (lf 2214731791) (lf 2214731791)) (node (lf 97318524477583) (lf 9371783754641110941742) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 140754334236734) (lf 6107586579) (lf 6107586579)) (node (lf 8892402629997261095088) (lf 8560036935707285307424) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 918833289090400308) (lf 2214797333) (lf 2214797333)) (node (lf 12013854871) (lf 9371864826031473524794) (lf 12013854871) (lf 12013854871)) (node (lf 52233044189211) (lf 7969876222341210996748) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466164280) (lf 1153049059096592422) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52231030431771) (lf 1144026463994478597) (lf 52231030431771) (lf 52231030431771)) (node (lf 466977) (lf 9150621013826612281444) (lf 466977) (lf 466977)) (node (lf 107598382910851810972958756) (lf 5903633724897170210836) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227913) (lf 1153043564356943952) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3342673) (lf 1384583) (lf 1384583)) (node (lf 7046832169) (lf 9371729702649489375262) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1022439171539320858) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 8191183113528157863958) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 9372062977818008420398) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 1130531063778312272) (lf 16443285653) (lf 16443285653)) (node (lf 2007267) (lf 8191183119025716002848) (lf 2007267) (lf 2007267))) (node (node (lf 7969822190145161576596) (lf 1116991672560844852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 9150620990736868098106) (lf 12416622745) (lf 12416622745)) (node (lf 191323345494092) (lf 6493929531958414721038) (lf 191323345494092) (lf 191323345494092)) (node (lf 9445854496202495295672) (lf 1044931877553274928) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014032031887) (lf 1135024762768031830) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758931139) (lf 1022395190134030348) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 6493992585651732906004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1035953267547095140) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 1022413881966198798) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 7969885233938512265236) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3162463) (lf 10403045515) (lf 10403045515)) (node (lf 1400971) (lf 8855401012569777553438) (lf 1400971) (lf 1400971)) (node (lf 1071978771065127054) (lf 1022431475628900388) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194343) (lf 7305631313796454940698) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243022085866012676) (lf 963857190602063902) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12550824083) (lf 9298122882434240004148) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 6124994649384040972300) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040053) (lf 7969930276531855818784) (lf 2040053) (lf 2040053))) (node (node (lf 102815008776331) (lf 1080966174210916410) (lf 102815008776331) (lf 102815008776331)) (node (lf 1024053) (lf 9298185946023162839116) (lf 1024053) (lf 1024053)) (node (lf 14967038111) (lf 7305631307199385174030) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544365527102) (lf 8191291221909447508030) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253)) (node (lf 15369314469) (lf 1080990361923141639) (lf 15369314469) (lf 15369314469)) (node (lf 15638077641) (lf 1022431474555158548) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 8559982887014198624278) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 129754184630412) (lf 8043591159733843034158) (lf 129754184630412) (lf 129754184630412)) (node (lf 1712273) (lf 140752723509296) (lf 1712273) (lf 1712273)) (node (lf 13577312605488242360368) (lf 1153049058291286042) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118207768879251) (lf 981880385338818606) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 9150666023434607001652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777879) (lf 7231916387398939181068) (lf 1777879) (lf 1777879)) (node (lf 16712130791) (lf 1153025969217847332) (lf 16712130791) (lf 16712130791))) (node (node (lf 52229017165851) (lf 1035940071326973957) (lf 52229017165851) (lf 52229017165851)) (node (lf 140200551866527) (lf 9372026971011221946454) (lf 140200551866527) (lf 140200551866527)) (node (lf 140751985574048) (lf 8191210130727875624974) (lf 140751985574048) (lf 140751985574048)) (node (lf 1157564759124410608) (lf 8560226107782356140102) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 335879) (lf 3211591) (lf 335879) (lf 335879)) (node (lf 15503515811) (lf 1144046255808168048) (lf 15503515811) (lf 15503515811)) (node (lf 51132727140427) (lf 1044959918186889238) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941731) (lf 7231871356900223533078) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 9150548926545760272430) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 124807723843652) (lf 1728659) (lf 1728659)) (node (lf 974965) (lf 7305703374689027883040) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 981883680853491717) (lf 5972959257) (lf 5972959257)) (node (lf 855785096216887446) (lf 9150548933142830039098) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584825608357357895706) (lf 8560226075896518934540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 1153022671488221232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86441664369572614550798358) (lf 981902375571374166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1597507) (lf 9298276031209849946212) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 7674521155976508391444) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 1153049062452035672) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384581) (lf 3178841) (lf 1384581) (lf 1384581)) (node (lf 12416524455) (lf 8043591150937750011934) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697804) (lf 1022408385615937568) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389501005) (lf 7674737329858134196246) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 112159246352389) (lf 1543675923) (lf 1543675923)) (node (lf 16174686377) (lf 8043618184630142189620) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070428668052) (lf 140752723837016) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023635) (lf 7305766425083811184672) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 1135006071070359604) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280873) (lf 9298239979323086733370) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364451359) (lf 7674521152677973508110) (lf 69825364451359) (lf 69825364451359)) (node (lf 1007675) (lf 855785090444673080) (lf 1007675) (lf 1007675))) (node (node (lf 122606218043535) (lf 1144031962157006934) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369609413) (lf 1022405085738827788) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394310) (lf 7231916391796985692180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211543))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 548869) (lf 548869)) (node (lf 8191210140627843104910) (lf 1035947770123173978) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12027736542807803314182) (lf 1022424876948422668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 8560081965106489327636) (lf 1908841) (lf 1908841))) (node (node (lf 1384601) (lf 3342681) (lf 1384601) (lf 1384601)) (node (lf 12416589993) (lf 9371756724247253647390) (lf 12416589993) (lf 12416589993)) (node (lf 14027382927) (lf 1022424878290599968) (lf 14027382927) (lf 14027382927)) (node (lf 16980484325) (lf 1153035863883120662) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 131950455947269) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 9297996781644673400884) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 140754334498910) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 8560145022098342395936) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501148682) (lf 918836587625283642) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 32439015923739) (lf 8412679180088710447180) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587355) (lf 5903651735997144842254) (lf 17114587355) (lf 17114587355)) (node (lf 2072701) (lf 8191237175415384080440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 1080989263955099748) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 140752723230734) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659625) (lf 8560262109091584475156) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 9298140884738121613342) (lf 12550758539) (lf 12550758539)) (node (lf 1513271052884082760) (lf 1022424878693253158) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1958119) (lf 1153018271965249562) (lf 1958119) (lf 1958119))) (node (node (lf 12147925139) (lf 1080950781048127518) (lf 12147925139) (lf 12147925139)) (node (lf 3825639445) (lf 9150566944242804670516) (lf 3825639445) (lf 3825639445)) (node (lf 8191327264458147414166) (lf 6051252709085342334988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007269) (lf 1153040262600785952) (lf 2007269) (lf 2007269))) (node (node (lf 10805747853) (lf 1135009369000722439) (lf 10805747853) (lf 10805747853)) (node (lf 4228243487) (lf 9298276018015710412876) (lf 4228243487) (lf 4228243487)) (node (lf 17248805073) (lf 1153009475066789902) (lf 17248805073) (lf 17248805073)) (node (lf 141304358756543) (lf 8560289153779092930622) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 1144040757645852677) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107521035) (lf 1022405086409916438) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052578913616040) (lf 6789122477532624715798) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671497359) (lf 3482023) (lf 10671497359) (lf 10671497359)) (node (lf 34637770711055) (lf 7896044228741662457902) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 1130525564609478712) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 8560027928508030550048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429708439) (lf 1135002772669693998) (lf 14429708439) (lf 14429708439)) (node (lf 12819308711) (lf 7896125300132025040954) (lf 12819308711) (lf 12819308711)) (node (lf 1777865) (lf 7231952416195958210572) (lf 1777865) (lf 1777865)) (node (lf 2089207) (lf 1153018272770555942) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165839) (lf 1080976069815566412) (lf 52229017165839) (lf 52229017165839)) (node (lf 516153) (lf 9298185953719744233562) (lf 516153) (lf 516153)) (node (lf 1892579) (lf 1153035863346249742) (lf 1892579) (lf 1892579)) (node (lf 3293443) (lf 8560289158177139441734) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335889) (lf 3440973) (lf 335889) (lf 335889)) (node (lf 3288670247) (lf 1144050653250650119) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162573) (lf 1022413882771505178) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958059) (lf 7674638250666331865110) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3441021) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 8855464071760653877294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 1022435875957178438) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 1153018272367902752) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 1026919677798285319) (lf 14563877015) (lf 14563877015)) (node (lf 1107989973884518550) (lf 9298140900131284402234) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126021967331868826) (lf 1153043559793541132) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141303956054201) (lf 1153029268558086192) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 105014166282395) (lf 1035945570965700694) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161600707) (lf 9298276032309361573990) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 6125039689778361270292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162383)))) (node (node (node (node (lf 155659) (lf 3293467) (lf 155659) (lf 155659)) (node (lf 2214846489) (lf 1117012563415990362) (lf 2214846489) (lf 2214846489)) (node (lf 15503794375) (lf 1044959917515800588) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243913) (lf 7674674278363839266836) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 9297996769550045495326) (lf 1400875) (lf 1400875)) (node (lf 14966939791) (lf 124805307924512) (lf 14966939791) (lf 14966939791)) (node (lf 1941709) (lf 140747555438614) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 783713205641134110) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 8412634130898297126964) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 6493893502061884063756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 8191237162221244547104) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698143899) (lf 981886982408585274) (lf 14698143899) (lf 14698143899)) (node (lf 1126004372998078618) (lf 9371909871923351961676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2089183) (lf 7674539167076483022862) (lf 2089183) (lf 2089183)) (node (lf 1153060609606975724) (lf 999900278654992440) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 10773132748219717271556) (lf 1135032459349426276) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399367) (lf 1022407285298987028) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803301) (lf 5903651740395191353366) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1207006482449645572) (lf 3408231) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879620749) (lf 9150666011339979096094) (lf 11879620749) (lf 11879620749)) (node (lf 1513271052884049936) (lf 1044959919260631078) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1958063) (lf 1153025968546758682) (lf 1958063) (lf 1958063))) (node (node (lf 1482901) (lf 1134993975837704199) (lf 1482901) (lf 1482901)) (node (lf 101716973740197) (lf 8855464075059188760628) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 7010483400919983849484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 8560289137286418513952) (lf 8523817079) (lf 8523817079))) (node (node (lf 10738679948) (lf 963882479369502796) (lf 10738679948) (lf 10738679948)) (node (lf 69823216705583) (lf 9298140915524447191126) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564335777) (lf 8191147080333092323342) (lf 14564335777) (lf 14564335777)) (node (lf 17249067261) (lf 8560226106682844512324) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 10847144907794660253702) (lf 1117024658043895920) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980235) (lf 1022418280549646358) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 7674566193072293806102) (lf 909387) (lf 909387))) (node (node (lf 6420178585566483398790) (lf 3424627) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 8855274920576303972398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 1022439173955239998) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 7231871362397781671968) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797335) (lf 837768495797583924) (lf 2214797335) (lf 2214797335)) (node (lf 16577405079) (lf 8855355991966666555450) (lf 16577405079) (lf 16577405079)) (node (lf 16711884953) (lf 855760901188861964) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 1153035864956862502) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 1135019265209892940) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228325409) (lf 9372026973210245202010) (lf 4228325409) (lf 4228325409)) (node (lf 57731139018789) (lf 140747018567694) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 1044949469739319376) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 1144052852877934716) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 1022425977399590938) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 1153018271696814102) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688721) (lf 9150666020136072118318) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443449541) (lf 140752723689542) (lf 16443449541) (lf 16443449541)) (node (lf 111830139851395718072385586) (lf 7674674284960909033504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 1080962875541815348) (lf 12416458905) (lf 12416458905)) (node (lf 8120639529) (lf 9298185936127558189114) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605901) (lf 5682272792713718054926) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812229816) (lf 1153035865627951152) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87421577519247) (lf 1117010364258517078) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940559313576148996) (lf 9372063014101892137072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 7674566191972782178324) (lf 1892455) (lf 1892455)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (node (lf 1319065) (lf 1144034161046044762) (lf 1319065) (lf 1319065)) (node (lf 8486466154191170060422) (lf 1022405085873045518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 1153025968144105492) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885902347) (lf 3195229) (lf 2885902347) (lf 2885902347)) (node (lf 1433771) (lf 9371864810638310735902) (lf 1433771) (lf 1433771)) (node (lf 999913480043151502) (lf 1022408385884373028) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8523735143) (lf 6789122479731647971354) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182836929063844724740) (lf 837756401169678366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466531) (lf 9298077846437966217268) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 7674512144379207122956) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 7969885240535582031904) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111115) (lf 1035930177937129530) (lf 14698111115) (lf 14698111115)) (node (lf 483381) (lf 8486529206778466173004) (lf 483381) (lf 483381)) (node (lf 17114587355) (lf 6789122473134578204686) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902529118) (lf 891817185998585918) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 106501) (lf 3424565) (lf 106501) (lf 106501)) (node (lf 12148056227) (lf 1144039658738401380) (lf 12148056227) (lf 12148056227)) (node (lf 14564270277) (lf 1022421578950361108) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 7674539171474529533974) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187981) (lf 3359083) (lf 1187981) (lf 1187981)) (node (lf 96768433094796) (lf 9372080983420424912926) (lf 96768433094796) (lf 96768433094796)) (node (lf 1712329) (lf 1022431476434206768) (lf 1712329) (lf 1712329)) (node (lf 13577312605488510992432) (lf 1153035864151556122) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256524826167014998022) (lf 837765197262700590) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 828761849185206420) (lf 9150620987438333214772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549287205854838808) (lf 8560009903114404757516) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8523800663) (lf 1153018272636338212) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022454295) (lf 1026932871938015237) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325087) (lf 9298194958719975735382) (lf 12819325087) (lf 12819325087)) (node (lf 122060287901856) (lf 8560117990604973473806) (lf 122060287901856) (lf 122060287901856)) (node (lf 17249050873) (lf 1153049061109858372) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1630343) (lf 3293509) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 1135039056553410672) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504387) (lf 1022435872735952918) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 1153009475603660822) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3424633) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 7896125293534955274286) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 1022425980218163268) (lf 1761491) (lf 1761491)) (node (lf 9445818464107209818288) (lf 1153012774809681952) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825410069) (lf 963869282075574277) (lf 3825410069) (lf 3825410069)) (node (lf 12819161239) (lf 8043744288718243676218) (lf 12819161239) (lf 12819161239)) (node (lf 51133398278171) (lf 8560172032700990390284) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466033208) (lf 7010591507102250238000) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696838159) (lf 1144026464464650316) (lf 34636696838159) (lf 34636696838159)) (node (lf 401441) (lf 9298194966416557129828) (lf 401441) (lf 401441)) (node (lf 107598678058756990325784612) (lf 6124994653782087483412) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260681) (lf 1153049061915164752) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646727) (lf 3359063) (lf 1646727) (lf 1646727)) (node (lf 7046897705) (lf 6862999530218191224862) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 1130525562596212762) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 8560117995003019984918) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (node (lf 11879702673) (lf 9372080992216517935150) (lf 11879702673) (lf 11879702673)) (node (lf 134154915823812) (lf 140752723771472) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007251) (lf 8560118000500578123808) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1116991671687872519) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9298194943326812946490) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 6789077437138304417806) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 140749300269104) (lf 1024123) (lf 1024123))) (node (node (lf 122606218076303) (lf 1135024762902249558) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369543875) (lf 1022398488668962828) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 7674584206371291693076) (lf 128108608413863) (lf 128108608413863)) (lf 3293461)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 1035953267681312868) (lf 2886000675) (lf 2886000675)) (node (lf 5973286983) (lf 1022425976594284558) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 7969930269934786052116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3277151) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 9150548917749667250206) (lf 11745452195) (lf 11745452195)) (node (lf 1071978770662473870) (lf 1022439172210409508) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114734831) (lf 7674566195271317061658) (lf 17114734831) (lf 17114734831))) (node (node (lf 1243022086067363844) (lf 963857190736281630) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1482805) (lf 9371909858729212428340) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 6493929530858903093260) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 8191291205416773091360) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618172539877081226) (lf 1116994970222804997) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 8855473095452583051340) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 7674566188674247294990) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 1153035866567475262) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1155205) (lf 3506491) (lf 1155205) (lf 1155205)) (node (lf 15369412773) (lf 1080990363466727526) (lf 15369412773) (lf 15369412773)) (node (lf 15638143177) (lf 124804502618132) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 1153006177068728342) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 129753781928076) (lf 9150395804158429397038) (lf 129753781928076) (lf 129753781928076)) (node (lf 16174948497) (lf 140754334122032) (lf 16174948497) (lf 16174948497)) (node (lf 13577312604388730732592) (lf 6493992592248802672672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671562903) (lf 1035923580867362862) (lf 10671562903) (lf 10671562903)) (node (lf 1098977826827436180) (lf 9298239976024551850036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885015) (lf 7674638245168773726220) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 1153029267752779812) (lf 16712130775) (lf 16712130775))) (node (node (lf 18144022421519) (lf 1035940073407561804) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 9298276023513268551766) (lf 12819226783) (lf 12819226783)) (node (lf 827491) (lf 1153025967741452302) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 1153035867104346182) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598023) (lf 3260743) (lf 598023) (lf 598023)) (node (lf 15503581351) (lf 1135043453861691397) (lf 15503581351) (lf 15503581351)) (node (lf 51132727140421) (lf 1022405086678351898) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 747680007689912342) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 9298122879135705120814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 1022439174357893188) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 7674638256163890004000) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 981883683739484212) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270054) (lf 9298122885732774887482) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584816600607743361050) (lf 1153035863212032012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956283625) (lf 855780692398161968) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86441664369572614550798350) (lf 1026938369496236037) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4765294659) (lf 9372063007504822370404) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 8559964871516177481748) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 140752387293276) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646725) (lf 3211609) (lf 1646725) (lf 1646725)) (node (lf 15637749927) (lf 8486313008707584557086) (lf 15637749927) (lf 15637749927)) (node (lf 1062962225558880396) (lf 1022413883174158368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 8560181045397803286550) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 117656804573189) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 8412553066105004310580) (lf 16174686353) (lf 16174686353)) (node (lf 134154513055892) (lf 124809468690524) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023603) (lf 7674701306558673305632) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707979) (lf 1135006071204577332) (lf 50031738707979) (lf 50031738707979)) (node (lf 1116994424494424216) (lf 9372026955618059157562) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364418591) (lf 675618015605342222) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072827) (lf 8191210153817619808312) (lf 2072827) (lf 2072827))) (node (node (lf 122608365592727) (lf 1026940570734198874) (lf 122608365592727) (lf 122608365592727)) (node (lf 8412634141899923931268) (lf 1022407284762116108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 7305703368091958116372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p27287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e425c86d0a2970104022854909f1450601f8045227b13142405139a27a450489a9139073225328a4c6a1097612728a3c6a109761b5a8a2c4cf0af2156a8a1c5790f2d45061ce913ca27f00fc02182bea27b44e44be9135134b0e5c4d25135807e010c89a513b807e010c17c8297057544e638f804100860c341bb833ca26f0994657511380de444c058513585360afa899c69f0f5544c634e85fea25f1a8425d86d0a25b136427f512b8a921daa894c5c50e3618bc2f251278a7e1492455c8c711551f9e02488dd0fce0312892c7810f0a0b5c1e251238d2e17ca3eac8d10faa01ba40ec8750426210c40e50e7895e439c03750ef80de43bc117512182ca0232169c2d304c1447e1bd808ca23b43fc87e876ea23721f43fdc8dd0ff543f60b790fca233014488bc0570931233647288cd0ddd1f5e3eb806ea207084c88187fea22b21fc3f8c8df0fe1444e3ef87d2a22303f409c510f8a9e0232886c05300aa0d9a885c719119f236446786ee910323444405109902a441e46e87e6a20b2204881c8d11031440643787df91be1f7a87fc17121fb03d404650fb93520e5c11f897ea1f310ec3b550f781ee023287ac0b7057943ce1ce839915fd43c62a7876ea1df20843e946f38e061bcc27d47d78fae046445e87f4a1db107c875c53b209701bc8258882a1cf439c3ea50e99102439e46888709047234441150e5946a28dc04650e381da0232870c2ff0119437e25f808ca1bb05cc04650db82a2057c288450186ce0d7c0848165029109b6136822e89f313e437b8500a1b30f9c1f184f6a1af0c7418d844aa1ab1e043a186a50f553fee3c18ffaa1a71dfc7fd487b91b221ea868c173050e03e404650cf90962102459c8c7116543361cc8b409fcb0a843c283151fc9432e39a86970f2d41f6476907ca1931abc33850c78c121ada1c8c2a10f0a0ed41c850c5850e0dfa861c4b5093143062248478a17f10e4046480791ba201a85ed04b00dd3fb63c28feca1770a143224839914220e285cc4cf0a21426e29e909aa16f1a0c36848bb8d261e5a32cc8bb0cb142d634f87a8a16713642b2500f8332403a858c7450f51238e3bb87370f351f263e488e2a01f1e148074fef8f0a3fba857c685098a11f2837c77b088619f483750ad819a126a855c3fd08f142a63c387bc8f9f1dec47687cf20f9429e37c870b09f522263478888a14b0a6c444c0bb05791f3e44487970f9e1b74470878a87771e1415083bb0d5a1eb437f838ca14723bc444507d8ef615742ad864f20f91e763bc879ca14310547f14ffd8f0a3ff284fd0930ce14276350902e91db1ddc47688f10f9e1f24470888b0aba156c32586df0f15426e26b8528a133063483fc3b70f0a41fa7fac7851fe9425e26d84dd006914b63a6814706cd149e29686fd0a4d42563508670a12711542288034a1231de43c5904f0f331de439a86970f31423e2e386a7082a1d24302508d8a7a16da845c27f04f2179a844c5c70b96098245bc8b90f2d22463e788b70cb11f2e3e58890a10f152c046508591ca222a225c44f089600d23c9c7210d161e4a80ed01d1115420e30485f4a10322c4479507f862a0e5283ec6e50f2d41ee2e485cb006921a64638868a0f31adc83bc8e311ca230283acfe9117d41ce26b852aa0e31a3c81747938f0a1e4a837c8f10f92222c47687cf11c215bc3c586df0ab141b6349906b8ef21e62834c78505360e32833c3b720a70a6c18a878520a541962e2868b205d418e3a6814706c1413e82788eca0c3199c15c505f8e1614ba458c8d91161417615f905b81e20c02826c79f209a0b2a82cc0bb057d415e29e8524a0ab0bac15c47978ef21e5a829c18d07294146444904f91de238241ac8c71069413641a88c711e9412e45e87d6a0930c64386810d06c10d0602182790446090219bc3370df20d020c3c7f111be205a0c2c187001e0612823c30f071941163a68148a07f0c341b04fe38e963f8a78bd03f1e2e107478e5043a0863b6413b8ee4a08709cc13a8ef6a083410479284291e39410621584271e4140fe20f84271e2940f6020816b011940ee2e385f90ce140e6395833aa06f015414b829904c140d681786710f06067a819c27b04f20ae2785cf0b1e22108c7904f0b885210947855031891640c420b848507c611e2818c42d085e11e2817c785053619c2816c26704ea3b52815c05504fa0232814c05708660232791cf330d663c8a813c5c70f021d0c3865025887a1d9436486449043237c410502380220004117485b91ba216a260c4c101191e3e3bf86870e421e3a810c4d920131e0c2c29008a03f1abc24f501d8f9223c2105c1470415406e0a385288b331e0c2cc5019861e0cfa80bc7230d1a40563bf87928b33063c2cc900ea02717142f250118e9a1c32807c4d90acd212609781ac8f9b1f34424500d886e1daa805c17d071116563c184df0b2a40262298564a00f08fc802c5c507fa17b2801c78505360e4a800c29b1fff1e1418a838c9077239441d4ffd8d1a3fee391878e9ff310e43224ff78ef2222444587cf0f922384478878b0c921e5a7fac29b07213fce0be82930ab61bb41c44ff18f0a05dc7f7c29b1fdb0c541c948b98cb223c447288b89fd71c4c1b687569fd323bc4764fe7825e0cea7f2c3b507193f8e2e386a904be181231fc7470f5918f631e808b0c7d) (q (ReplayFast.packedGroup 6 0x1f2c86788f70dcd235e34d88d6a3ef1a9c3a484150bf947d632b83888dcf0ec43ce879b0ca21b9c1c451f387661a6c3ce5185861a46128f8c7250f1947be39888cea3db0eb414988c4a3d70ddc3b751e9852e0af28f3c29705c9479614b8670a3c7036c058512b8e7644aa8f0c23f067d477e0979038a3131ca48c4504f8f16413c3cd51b38d4e46ca8eec0990069476e39e8604a3b308fc19b51d7847e179a8eac30f071d23b6476879aa3a71cac09784fca00f1c9c80351d18cde0af28e7c1df1026224a8e6c72b025e13ea8e5c4fb09f21c9c1ff51c989ae13ea8e3d0510ab94716187833aa3871fc43e851c1847e46fe34585eca37b0c3c38651bb8f9623dc3cd4ff78e5e1c3c7fb51b98cf21c543c550478536411a8dbc2a5054f0a9c84b51b5846e0ae282bc749082a135c82b51b3882a1252226c44d0f213fee3c8865f1ff546c634780bb08f93fde7fb85590c96193c3c5904f0f2d46be1d5879aa35b22ac2e851ab8a621d4a288c1b70a2146a610c85bca34f135c27b51a587fe13da8d1c84b07e146868428558a33f0fac42c806ea33b1c442e8519b90ee234a793cf271e36142c72b45e58c6a1792466c8cd11e146661b48338a32f027406751958e3a15343b751938f9223528c8c28b0c81463e388860b0ea946362a4871d0ed5462e150838ca31308fc19c518788a61e428c2c71f0675460e3939012a3030ff426b853d0e4e13da8bfc4b32157112434490aaa2fb15243b9517b8cfa1e2a82cc68920b145e6387916b8cfa15bc8a290510f15458635590b0a28b133c2b784430ab1448e355858f0f51444e6d381c11b0944461448640a1fb110c2ae50598e4e0ff4809504d85260e22818c50b1d25406e1448644a0171cec7f9c6ab0f513d5643d850e892f199424b48ef87c6105a472c60b0ea5237e09981350f7e1f1246ec04f1ea9236601b911291af1de482648d1875a3fca04fc051013d232e2e291608a03443428045e58b8a1792463c057206123163be900a917b17048b548b58e9a406a456c04b222122a62e0912285a7015416948a7850e43f2451c779228909b601d826c91431a3c82c45d18b7e17422f9c5c10be508c601d8230846700ec119422f807608ba1f6c03d07d90fae01e83ea87df00f41f740af806e02ba055c037015502b601b80ac816300dc058413b809604ea09cc04b027104de0258136823700e408d40c38092030a062c0490189092e026824a849b01341264249809a0922128c04d04a1047e01c811e87e300f41f8424f809a093a08ec0390239046601c8118880f013c2034409809e1022202c04f0809102e027840a8f371de43cd45f58b8217d244ec8e5114d1bbe47786ee90ef23bc456487391de21da14ac8bd0529006645e801890ab22f442a4825917a20923f1c8bd0fc51fb645e87ec90bf22f44394853917a217a3e1c8d10f85212e46888529057234441547ff91a21ffa3f9c8d10fe5204e425881290d7228c43548119146204232cc8c70cb1226e46388c487c323641f0489791b2235a41bc8d9106d221e46c88a89087210c44d48599086216243ac843110d218e421887490a3210c43147d991421f62426c8a1116920b6450882c904f228441347c191be1f02419c8df112d20c646f88509013237c40447bf91ba1efa414c8dd11391f6e46e88288ddf232c37743e1909a0f8214ac83105291f66419829480df1f6c03747d38fb201ba3e8c7d300dd1f163e8806e80331f1400c47c78f8e00623e1c7c300311f063e08018a2ef08b42ec48419082212c8adc8f90f3d420e34885c12105222e47888e5111615821c4c77d07111e2e3bb878a8f3f1de43cf455d8ef615722b0c77b0ac115663bd85588ab71dec2ad455f8ef6157a2e9c5bf0ba5175e2df85d68bab16fc2ea45d98b7e176225fc685097d44ce3c09132a263171c8985153896a456a8a0c68322a5429634790a4a16b1a0c8a050b38f0242d2858c781216141160299044a117171484550478f0a411a812c28b2049098602a8260882f015c20b47ab8f021eaa3d4c7810f511eb63c087ac8c7f1e0431f45698f0615a22b3c7830acd0e563c283948adb1e0c2b645658f0615922b5c7830ad51e463c190b28eff1dfc3c8422b8b9608aa302c5c70c0905260298148819f014406745e78b8a179a2f5c5c50bd5180e2e386028c03171c30045ff8b8e17fa2fec5c70bf90906021824087ff01141ff438d8f0a0e321c7c785071d0e4e3c283928bd317142f445ed8b8a17b23c6c77f0f1945963bb9164a2ab010c8aa51298cfe44a289dc6852275422602a90888f7f1efc00c517581c203947774f55883a439a04fc0cf013e0284338411780de045c3f887d29e9f3d543598f4ea2e7374c0dc8ebca2e32bcc1768beca2df105c2e483e70e19138627084e3006945b63358669014e41ea8b5c6970be945a637a86fb0ed5459e38d862f0ed545963bd877917a5458e02b8526a2c3172c3358241057543c638e90f0897f0bfc25f51598e6a1cdc5db501b8b1a406a806c37b22b1179638d900d0bc9457e39f871d0a7e1dba3bac29b03460af23b9c7730de21dd2887c551221d45760b381650edd456e3508449093545661bc808ca2af1d0431d83790ed9455603a802504813a867508e51039636828a9c6a122a312d436b514f8e3a15343b544bf8d4212fc36b514d8d42) (ReplayFast.packedGroup 6 0x16c0268dab069a36e46138c29009e370c02e85fb00be17dc6e983411b520cc46e583710ea225dc1948d6d09da4922198c04d1b56016c1a08da9184e30a40278dc300ba17ec02f85f71ba60d54386926109d60cc202fc04f1b8601346d5805d0bee374c2fd805b1852309c37c8727069a0d046dc8da900be372c93084f3066337049728d6c80bb016c0268dab009e370c0298c29184e0d6c1aa834d1b72017428d851f22be372c3938341066236a402f8dd280bb36e40268dab009e370c4778dc110721c7439383411b520cc46e9805f0b9e372c4b384f300b90cc613f83309073013c6e188ef1b7201346d58c2922de10c421991951b960dc41a085238d16404a1b8cdd31b8236a42f58a28866310cc321405f8e4e1c7451487511b8225dc27a805d865235b202dc04d1b56013c6e18c29184e1cac02d83550a3d016e395804d1b56013c6e18c29184e016c02e816502ce4b8c6dc8dcb0bee1d446e9405d80b60174395804d1b56013c6e180531852309c1ab835b06aa0d34824916f0e1a36e40a485f70bf2096412e8dd30ea2372c275833d0b22010c0469093097a126a02dc05b00ba1cac0268dab009e370c0298c2906ae0d6c1aa8dbf22de097c86a852280b70174395831f009a36ac0278dc30016016c6148c270e9e0cc46b6811b0ff221d4533804f1b86016c02f85030a3614e46e543318e56299c395851f0662457a02ec12f009e370c2198dd30862372c18f804d1b56002c02d805d1ada046c3fb8839069a0dc46dc4a298ea2173c51452e58652173c4b34a6780a60d6c1aa834d0eda17dc8b74943809a36ac0278dc30bee097c6e987510a47299c1d489428a3f147c291870ca5c7022420b83e706b64922970c24106820a142ff52df86360a941c652dd8bda0a1480952db8d1e0afa954c71125514b6607491968d8f1b1c3618670a5af05dc96ac4cf0ac147e633c860b23311fb63f6880c8db7135c8fc46d98db6196c36c52d38d06131436852d182c60522828d0510abd464e3c591930ea54b3e2f98753080214c429252cd882a1d2429251438e6e450a965c74123f94b2634582bca58f128430386b4a58b18543a951fd8f0a47f291dc299053a48ea802c72720094b0e2ce81470a4d4b063aa8897118542c634f90b0a57f488c83552bd8b0e1ea295dc6fd09b61dac95cc43907fd4ade3c08747256b0c3438652b387fa44a2958c60720b14abe3d790d2854f1c2c94982a70725430625990c0a00f1a3c803519991ea23cc45588970ba61d541169198a5474a8c47a52ad847e1a2c15c52ab913a2302918d23111e54aa630a85d0a35b227446a48dba35a236a953c31302460cea92dc2c1057a08dc92d52a589b24732951c89b0d6d1f3e0bb87cea5431bf43b8503f8e820ddc81f529f825e461294ed0750f2d45de1f49176a3af1a2c8eb529b8786052294cc63b2272023294bc2c704911d763b4875d069a17fa085c10d02161c328f2c4490d5e47923e2d2870f894a5607e811a890319048ed864688f7120432f847a903b038c40e84a8a5270c6c1528392a523106c1ef811924e20faa42bc82710ad4a3e2f8824aa51b00cc1ff8727251708e4944c68b0bcd214607188710951102e2f8824b081620be428882ea50f1fec3ed8137049206d416180cea50b1984337847c900b2144402528387be0faa24ec11509f9125e24b849ca5031a943d6527f87d6484642c87e4810f021c908527d8d5619c23f4c7e90fbe02aa93dc301050e0a243b952798de21bf427d52778e8e1ea293ac65b0cca11f2939c7471fe5479634791e4a4e321643fc526f82b2490a3f3c0950fcd41e633a9078a4db022c180505f8e9a051c82f852ca4d71d2c354825f0bfd49a632f866f0571499e34687258e4a40521b2c26f0076012c0a890bc86bb0d9437f835ca4cb0a2c21f87690c8d498e0ac80fd0a1604ea1b8c75106e1498627484ef0e19043e087870ca4bf1a9c3a585fea4bb03f408c525b853a00d292cc75b0c8e131426583ff004e42fa92bc08f015549561138240a4a7177c12052518bc2191a927c11b001e02aa923c06b00d2004400a9246a47b48f4117524d8fc602c2925c34f068a1c32924c3550e19491e05592130231491610e8230a48703fc08c5241915a1ff43f88118a47f01ac0368233023e48f641387f69017024440552178236485c09c523b862600d2405c0c524761fa23ffc101030604e43ff880aa4771f7c05647dd8306201c3ee52398e121bec1b152378502090283cd0790f151fae3f587ff027142fe02290be802f42f4037880110a204ec00b8404a46b109c07190e6a46711248d85231912e1d52917c5791fed48b60808136a457035c06a8edea45302540624d9581c603646ca44ad852e0b8a253c4a700d212b2913c74b0c09093610e824c89c3138429450818e6a1e6484088a891df10b447752258e6a1e648c79223912e23ca910c21d045d487e620921d8656328290dc4010a2540463c283152021486608d92178fe21ff23e3c7d90f8d485634d879e9b33072c6cc52138fc61fd2908c0810601483e17583daa41b446c29c520b8e5e1e6a904c177072547ae3a091eaa40f1cdc3cd520584be0d9a901d101015948060848148a30b0ddc8c251ff91ee23ac3ce879b0c921b743c551fd862a1c328f5c71f23d547ee397904ea3f31cac38646e79126))) (q (q (ReplayFast.packedGroup 6 0xf829bdc28526f54ee614293b888eb10d423a5253850a494a9a1c28326854d5e0b09356a4a30a14928533b88724cea910c2652441232e32e88caa55319cc954530d8cba4c32915c0d9245536560728d94917b1cd445e48ad829a22b2454c73511510b4e13d82d2a62f039c98b53c98f720b9a02dc04900b50dc61e18370a5031d0c94051c18e5247029e3c6af019a0ba245cc5c111721e62052c10f014a067a6dac1bf038636d29e2c3b91ffd178e18985e2a1af112c86b8191072547a617c91e8a78740743cf50dd850e43729c4c2890c8d17ae39385eaa6f710e49bd521181be11841f89211016113b627684f50e194c5e04c86af019d005e027850b002e4c5c0019388a783012c0a987d4a48b09ac2e79244a77f1c6c2f353bd8d420c021f6c06d00ce02c490883eca7771abc24c53b98bc209029dbc6850da94ed60af87510a75003601e884b0faa00341f553b38cce19bc24f40c38372030a830c65b20c1208e035806910454ec602280f308ee02349d7c02707fd4eb605280a30ce1178e188803488eb11d42f183fea1ef058c87b51bd8f0a46f29d5d003205e4ea60ca819120f54e9e075809ea74b0bb435b46818dee1bf43b742e78d02434a007d1070ff60314007813685bf0b9c33382dea7471704348889095eb2bd47f18be88b3f1a1c2cf53a191d222ac2ec518b862a462a9cfc6f906c14c0e07e9302a73b053492e539ba08a147438653998a4205229cbc7df26dd4e5633f85e6a7272184416824ea72303ec08c523da47a046a205c0cf0586102a088d331082d043e088810ea71f11949c6c091271940163449004a71b034c056538b855a19c29c4c80102754e1e10e8248a70b00f421190bca70710c40465333a17a49fe40d82128583118493f9332856f0adc33082c0a7032014204537f9002214c202537d82e24cba9bdc5e10c854cb699683eea6f305cc9a653778866105a9bac5230481177e39585dea6e71bc41a7833aa6e303f40a687f302314cce06f9332a6df024c056536d82aa070c9ae5103829e06dc8818138a6d70a2c046536989b215aa981c14d2605202e069880aa6cf197c24f536583c648029b1c09101a603129b0c62f0cfe1b4a9afc10b02910d661a983590e194c0e08c87ef0ff64c0a9aec0fd26294d6e22f83eaa6b30f7c2868404a6af04140fd8148a6ab0d2c1a1870ca6a70a1481453498fbe20c49a4535189b2159a49ac935126602329a7c50d26314d36145837ea69713ac279924aa69311a41f580130159007600e802301194d1e00d802101190cd619a832f0e19146620e84a883e707cc28c43e587ca0ffa9a2c73f0e7a105a923c04f07be467a411c06d248e08c441188250fc21fd4055800f02314d0e1978240a6830a2c321533f8386483299ec8ef26631a9c2ff45198a324cc2005c7d50016046299dc5e107fd4ce60e592288faf00e43eb53378072056421387d6880f0f7c2f88406a66b07d48cb533388c202b287cc68521f11dfe391877ea663059c900532f807e03bc0465203884603642308091240612aa996c83110b9458635587ac8b37166c8b042db8cfe44ba168c2d105b619c2948c0ff25214cae0f99200a4a310e492851058426441429b45df8bbe0d02994c1670a320522993c21d104e08ba992c14f020206dc8818136a64703fc990c1590232445429b451d8a3a04340a4531f84ca0874119531d85160a0c2f3531b89ae14fc38e84fca633053407e81cf24814c5e42990bd000e101298ac213030e0462061c095018522be44e88aea06740cc169836099670f541eb8cb2a627027483d530d8cd64c32988c37724914be602980552471326697c8c99065630d2610c0d518414c3e7f4879aa61b0afc97d82bca6171acc64550158d1a1bd480a530988c2037c0585307864e055c08d5305829a4c0e07e8136a5ef0f546644ba18c122e8297ac3d51869338697a8ce1084633ca89bd2f7226e3282980c32b24414bfe0738099019d4bf604980aaa5f717142e59236a5f30c9c1928c2ea5ef09c41358c96a5eb10a42128cd8a5e700ec1388429009a43be10e90eea5e34bc43e84c0b81b6038c605524f8faa1f443f087f1249d4bc63f8811ea5df03ac16b8300a5db198c3348494a5d70ccc92452e9994a32ec1338cae994b09d41358ca48a2f10c428b4081810602041bf52e78112022c1bf52e58aaa316288dc139223614da59acb2f0c162cd2971c5c50b8e0a2c321808906fd49262e285cb12cd48360a78138a3af059437d87070a5612142944cfd9a1233f43a88ccaa32b10fc321515f8b8a172c14282408ab7133c2ad50f985fe1b5a465c079010603cc07c88caa1ab17142e39191222220e2426c84d0fa5145e2e385c90a2e105a825c0f30dad33ee21a83fe94cf0bf414586d28bf301042fc4a2999920f6465d49778df61bd421e90f892cf0a0c1204943990231ec1948c2c9073325466583d919791d766758cfb0a16316a2fdc2f90da517e6083809b20f5167e3909014832f065c0c9803486e31aac2cf863e86ab1a4c397906a86631ca48eb405f86fe1d3c906813a80b7012c02d8d8480bb412c29b405b809e01346e18dab00ba17dc2fc85fb00be016c3b5875d0ed9016e6138c29009a36ac0278dc300ba17ec02f85f700b60cc46e5835524c2148a198c04d1b560d346dc805d06ae36fc86a894280b7) (ReplayFast.packedGroup 6 0x1e34a4d86f10cca4af2a6ec5870cb6197c95e86fd0ac9536e1428336965f18343058b2e8d0f1a1ca334b9d974a18545ce54d9819a407aa67c095299d42c63da90b0a9af2ab43068ab0a163162c858521781fa485aa6ac42b00b9174e8d685d2a3b304bc8ec54d387c60ffa8fac83b210a47d2a68c7270a4517ee34286a30bf5533e0e587fea99b1a8424c54cb8d261ad2a3bc69d28ed46ae393905907fa181c8d584f6a13f1a8484f511b82a6446a4efc9652966277a843c72709fe13ec1fd9086825b1cac27b84fb07f204b2a64c4fb09fe151c1ff51f5a3ea1582a63c5bf0cf6530aa62c3ff09fd530e3be869b05261962a60d2a9258a0fa429884f6a58b1c4496254bf897616442dd54bd886e13fa096c12d011952ee1f484fe8ba71c4433d85d2a97314f42c485b4a3e31a348f854ab8d5e52aaa5bc6af23cd2ebe2bf8baea96b0a5c35182f905c152ce26b853d239920fe86788f9107e1f2c26785790f3e52c63278560a95f14f42dc54ad8cde0b8aa55c0cd05c552a629e92cc85530aa41588670a94f13142dd444f816a113c23e52c985364b22a52c60d1151526ea4d878ca9471a1436954a185064182a4fc6750f155276143903ca9371bdc2b254998506418453354978c1a17caa4ac72f1175524e80e9142a8bf171c31e8d08a8731d2ca2f45118afe1442190c3210ba520f6856866f05c919560be877d23da195441e94390ac1524606682089eab3d54479548f8cce0af2a46c67f2025522e30588bca9131a1415e5487835a06cc04d819ea90b0c54a41c19920050c6618b83189e270f5c78944578cde115c22c913f006952060218041067d4fa60b093e8a8ff0ea4a3e466d8d2e19b2475c8eb22f5082e1df820aa7a30efc9e8530fa61e234a8ddc5792376228aa3ec69b20d544c63a59130a8f702e423e526d810a49b23d5c7470f5551e63a383c3226551de31186d4a83f1a0c25a941ea8eb0be4a39c297111148ce25a9232a8e30c3c14d93ab114208dc86b546f878618faa24c0fd029a5122a36c29b278951ae186812906ea0ceaa02c2ed280951a617686950d75519e02280430bd906a610681a8a3df1d1429243bd877a414a53ac3a3074229d283fc62324d506762e091ee83371bec18a83b720fe0674886819b20f551960b290c4a8c7038413a9332a8c319a438650838e72420aa03c591280d517e35385fca8bb178c3864fa78d663e9a38fc7410e3e0ddc3b8545b80aa00d2950c6f7254151661878392a80f12cca0354578e7a17f2a2ac6f90dfe1dc2a29c05500ae1812a06c691281951460cc93dca2034404254544f84460d8aa26c22304c1512e348860d0e6217d2884d1090425512690c8136a88f03fc08d4187830e084aa22c60d0e621d52a21cac723ee2b32a20c60d27494fde1dc93f6a86f1704a1b536988a64da2a1fc3bf24094c7605d92851111462683086d489bf137c38647298e524704198823f23c2462498e8439056e02dc81e4319863200d2a1ec74b0c0550ee1a382e49a8f352422f8d46a873194c46754378e72233a783c3c91e0d49d605d92db24e94f7e18893dea86b1a943a185fea8671aaca0546558efa223444988cf219e19541c454318d1608e415c542f816606ba96dc2170252503a93ac68f0cce49d496d913f04761302a16c58f22c14f7e14c93dea857197c33782bea8171124a05542987d211eaa13c043007e0adaa12c19f020e06caa11c6ad078218faa10c4b3283f112423e541d8062067aa0dc10f033d478639491e0a8330f5c1e48f02a82f3e242308d4aa82b069415f5413846e0afa794c1a506660ada6d0cda11ca2076479454119b6a3bd472381d91b2d36d66da8e75038e35daa07c0bb03653dce74b8ef5039e391a735cf73038639aaa06c60d0d6d502e259849aa8132fb45ed860b17c92f9e30a8be69eaf1cfc2944ee99eae0f5c77452ab8ce6185495492ab0d6d501e22490aca80b1a5435b540380de218c254540184fa09829ffc60917d54ff643b88bea40b1d2c90253fb8c1a2f629fcc05300a208229fbcfff0cce18fa9fad08b0bce3fe42f653f38b22033410348e3875615fc47150ad8d5e42b29f8c3ab0afa1e6a9f7c3ab0afa1e728d0d143099e15e48d088f0a7db1a1436b51b5853246d29f5c16502914fa60828148a7cf02ec10a81aea7cb19e438a85d2a74b1a549d253e38d0a131405d88a108fa08dc2254197a7c2065c2b3856909ce116401a53e189ca115c2b251c7888615bc8e391b8a7bf08dc11553dd861e400a8bbc4c501764a1423d91771141130626384c0a7b74a8c39783d327a94f6634293d785360ae29eac61527a748c41aa52a38d2619cc1aa861525454f46351829705f21a1417083410571431e17690c6a79f12cc919509d8d0a114c84e52378d1e4b6c91b82bca5834b0435b52998ee616bc36c50df8992437a46fc04b11bd22e631c92988cdb1de445c40a58cda029200bc41f002d4c9e1379326a20b0574882535d829e4d72923c41b248d4c560aa9314a57713a495d5259886e496291ac15d246945be02b916e91a31df44685211884648429d2c6752749440e0809102a693036c9a453b588564ed29d8c435276143de02990f6880f1094203530184ca4c02533c68514cd4f360aa8118a797107c941528f82a64a528c7c26b251d44ae398918e8b871ecc89543e18b86)) (q (ReplayFast.packedGroup 6 0x2dee3149456967b010c9a94aef896611ea557c71d20210b46168809e949f11142b04a4d80ae4e0a22cc16526550b3e1678b7b07323fea167cffb059e5444557845917da2cf41d58bcb0afa293c5268aef20de35945d14beda02e0e745f64bef889212cc24c42cf97de543ca368b7a85930b3c32882c8aa1f2fbc3a3950f224520fe39b883eaa23405c5f6906707322deaa86c56f22f53fee80b8bec88b316149a8819916f654347fd935108b206645bd87bd072e499c59e52bd86be07c41b144598b0e4f84a8884d9257a2fb45278a4d0e8e11641ce8b3caa23161c3c8550f8f5e54361cc8beca3eb1d1ca164be38b0e065a2b2c4d90ac92ee6355849e95df1e743cd87990d361cdc5f18aef21422ee21c4c579099e20fc8fa838911e219443cf5461885e105aa2ec7370afe1e7a22cc72b0f0619a422c945c8adb1e0ca30856c91bf10a446f54ff8e6a1e7aa7cc25d244d11c60758300816b137484b844b016a11fa235c4710c9611aaa78c5c70b8a190aa60c3f709fd52c67f490a3099e15e4a589142a94f4f740ca819120f6411c187872b0f0a53a4097833f046e425c9aa5471813600d2826c69b07521e7a26fc78309bd210637686e5075e210482646058e56010c020833c8bff18147e985fe8e531a2c39450b38f6a42ca877c04d21dd42de34f90b6a853133c0be8560a8370da489553e38e6217ce34c85f2a3d31a148f453c381ca500a967c731259d4e9617987d0a6c3182c454448d84be1232954c6a109292f7644d8bdc9e3f3c7c2d685af1e613c7e7ea85b11e3d10462088494a50b0e6410551af8e5e46ba93ac72f074a1e6a918c69b07521e72246c66f091a0ba290cc4c50b79484e05d84c527ce4a140c493e2a30b1a1483086d6a1eb03f40a69218a1a3164424b42ef85de129435d50778d261e7244ec89d22f5401e2bd91449acb1a3c6b24fd388660a143234d65a4ea51c25eec3d30d6d2de639886750c1a464a451c5792786228a5bbc57d1f512dd6397923129292dce35887bc96c7230c458944a96b318343048bdc969b15244cbc71d0edd213638d869f0e76265a310c84d0c412c063558494959b10c420b456588a6165c2b24a8b87d213da4cbc67f0c5e4d848b385e50da243443b649958d0a43d24c9d3ad28352356909939c913b41dca34478b813a067a17dc12b09f1082e105918529e22a2c17d857b294d0bee17d8b7716f21ecc5ba878b169a45e4a53478b85f62ddc5bc87b316ea227446a878b11821c3c5b18b7313262c041b694f9274a1d5456687332846162c5ac499385f61ecc5ba855316c62dcca788993132e52cc3958b590e66530438584dd0e5604bc19f833b290e0a0c2d88217043202341fc84f88f172dd43878b6316e619d417d89951326265c1ce878b160215bca59812f24762d345ac8b6b0c7a02eca0787330c2a16ac2d992c51aca3f4c3aa85350a66037c1b788d8913b1c3c5b18b730cea0bec4c98997113a1f241ce878b160215bc097923b169a2dac05d940f255216cca144b7796c62dcca788a8b0d264fbc837900716992d8e17d94f115164f243da87bb16ee2de45ba872f20422d8c2be94ff27e10bee8c2877f16ee0beca53cb592966529a17dd50d16f20beca788a8b0efe2ddc2bb88e329ff41bca7f550d8b1e0beaa85c72707fa11ec96e84c0a94f0e7458042fb85f649cc5bc536b887a4daa17dc2fb230b40845b142fba9e22a2c2be87950efe2ddc4c9899707563f7c7d4856f078a2d34347900716e61314a5386a30b6a1b5c2a382fb21fd401e1ce8b01025e401c1ce8b0129e22a2c1d5871527b646145ba52af8d1a4abaa84c36d0e261d52a83c45329b154163a08770a9e3405ca788b76a00f401c5b554c191d2239c4558897298153c6a78837116f1540e2a485bca9e353c4a7fd3cf169953c6a7894ff16d61c5445a8b592a0315e48b554ff916a2d6439b859120422d8c2bc917f169a41bc2b788bb1fbe2dcc3dd917916e953c62cc8b62a5871eec8b3483d8e4e179a296c67f08920ff4a78420ba02e2dda104c1470e9a167435780cd077e082c104883d0a5a096c12a905f09c24b0c29480a3081a1c2c17288a706c1417e0b8808d086210ec24b452d877e167482f852d278e10441518318907b033435780f701ea20f2a7ecfe928fd53ee2068496916b14f426b88b4a98353048d58b6aa9f3181c30a905916d54ef626b853f0a51488e9119142a1df099487753a781d64ef49d354f7886e011402880eb21b9236e895860b11b553d61e88f80822f056407f8116a9e71a0c26286d4a9e312d423c4019803220340c050d78d1e0a6c45080bb07fa08e486b847ea9df04bca76c72b067d53ae2bd916aa9d304bca73c72b2389539625a86a1216d432615090c891d71f2c47551518d064542a6ec685052e1a8c17c91b50da61b5c15e82b9087a132c059823b011a425c2a591cca47704bc8e094dd23c20fdc91d54e381fa1f5a956c29705f24ab2a70c4430cb1526617e9498a8bf1714a2f54df8b12415aa3bc67f28ed44f6341913c833719ac0cd45c38e3a170a95ec7af25794d0e11393428f8b01343e251f98e2a47e202fc15300bd46663889198881709ac20554af842a1634a5754dd8d1604bc8e0823f057e47841fb80b30bc5020e04186468ba7182c2e9912aa35b46b4895549b82aa1f5a95ec58729ba) (ReplayFast.packedGroup 6 0x17ec64986cb192917ee1ea8cc90d96332a169c19b0b8e172c1698bd905a640cc97c86fb0cc619a433587090cba0d7c0f585fb078a44fc9d545fb83360be4169c65d05a619ac15c42d38672066c16992fb22be17ea169c04325f2066c37d86630cd21c2432e945720660a0417c908906be0b4c0a394d88bf728a464986630cba1b4c2d986d48673066c37d86f50c0e17ec19c87bb0ed9325e23b83fe97db1c1c37a84fe97bf010c14090e097b309ec17c82608e03171c2e4851b082d0b4e2e385cb05a640cc97c86fb0e121bd497d82af067604149f49357257a45b2367cc970b9e329a19cc5fb0d9e1c2437a83391fce4bea19cc5c717be17ec38485c50dea0ce41ce90e28d9f066c303865d0cc61b3a2fdc6070cba066c33185fb0d9f1b4c36a87070b8a172437a94f3099216b48d245fb97da2f7c36785fb0b8e41540cd86070cba198c36880f9050e066c303865d0cc61b4438387090b8a171c37a839d21c60dd4a40808d087610d48e945fb8336181c32e86630d9e1b4414385c50b8e172c5ec870119de17c465885fb04c11c062e28a37146a03e414386fb0e121c042e386f5085e439486e91d722dd1b3e5f68bdf03361b3c8e2c5c5146e28d433186690e1219741cc93ab16e11b3e2e386cf20ab292c3058a688d9f415436786690e0e171432e85c90dea04bc88f8547299242d423e80f121b9447e38386f509f5415638386f5218a05cc0b584fa97db2f7c32e8377194644e45f64ca3873a26125f6c19b0c0e1eec4bbc6630cba1b444bb80f920192f7e303819b0df6198c2e2865d0b8e1bd45f08a6f14da2fac3058bf317be1b4436991570eda25dc07c911e97bf066c2e28be10b8e2fac30587bb17e52bd60d381a122d92a2e9ff8be08beb1ce42fa48cb887e1202219c1fd2651066e2e285c7033610cc31e91910ed210e42e8c7070dea13da219c19b11960ddc54586fb0b8e1bd457a84330ed61edc2e8860917bd174637a86fb15ea10cc3b587b706ee171c2e88bdf96760e745f545d195ea10cc37a86fb0ed619cc1bb86910ba22f7c35b45d18f6e1c1c37a88c317da221c5a287190ba12fb646188870e0e1bd438a85d097d3039c04644338ece10cc6844af586ee19745f68af497bf1974988866b20a92bd62e28b33073a2f82465ca8b26262f7a219caf52622328c1bb86690b8a19742e385c90c12173c5258a4919c610dc1ff900d119651ea0cdc19b08662fa42e385c90b8a18f437d86f50ede15149bb91c50cc619a441c85a5092947162e285c70c7a1bec37a876f087e16bc86a4be9833610cc2e385c50c7a1d8c383866b0cba1bd427b84390c820a1415c44338b8e17140cd86630cd20a24888945b087a10cc24c4bdfa8be2bd62e38af50c2a18245f44af58b8a171c9fd8bde83371bec37a9383033640543de8af5238a4be40208105247341ec335865d01660afa8e2c6fb0cd61c2432e85c70b960d8491c82d305712bd638486f5067a17142e38d091946332c621832921c5066e37d87090e0217142e385cb0dea066c120834101160d7c1b190152a1e04240a2814322de47143de9003078a34246658cb119de0b0c57a550f80864be483d80b303364c3257ad0e306da17c457a54d9a7560f129e9c5450ee1066e02192f90e121bd40cd833b28ae0a04157901520660584082907b28b645b4a6c82f7011a062c37d86f503424fa49e987bd0a861dc2a6cc6fb0e12171c2e5826106be4af41e2545b81d6516c18050338df619ac384865d0b8e172c819545b8df61c2416b82d506bd515e38486f5067619ac32e82bd034e32ce6598c8107a631fa985cc93261631fa8e2c6fb0dea4e0a0cdc66b0e121bd41c991c5033606849e9cccb07aa32520cdc6f5238a1c243358393020e010c0cd86fb0b96172498987710a8a4fa40ca945b24714c4e80a87bc9517296c9898b7f14ba198c33487090cba4eaa2e8ca8b0ba140ce8199238a70715243b853678e0e1bd49a9c43709f54c4e1cc901517e148be0849312a01717148055173887a53c2391c4d70a7a1c8c27d50e396862ccc3058b3aa187198433386d2a017135c39390109ff710ec8714aaf89ae2aba7fbc53f0ed52fb63db90d296f3133c91749a18c7218ec046478d93422fb402b80510e46125c2d6878d0cb64d9a4d0c05100ae2fb44d084b3092d26864d48bed00ae01440298987134226ac24b84a10b5a2de478f8fdf1ba23a440df856f122e16644c74b79a042263c2bc8ffa934326a471c820b1fee26744c38bed00ae01442988497177216b44c7900b0ade26843878b789ff714f44c44ff780a2015c5f691488a5f135c3a6852e9773114c5dc4ea18d42015c02884492185239639888e49c731a943a1945297db2fb42d185a50b42008c01085910b0a245c4c7819f0a923a84105805100ea01dc4d08e390d422674322860d22e63cca71cc05700a238e2750c05700a21a9c71cc49917de197c4c390d30ade26a25f6c5a30b4a16842bb805700a214c42c485850b1e26244c789ab099e2fb410586a728a6126439e865f1342434c7fb89a897db1ce42bb80230042014402985910b0a163c48b819f131e26ac750869717da1e7c45188f310f614425f6c1c1037638e25eec6a10cbe120c3684bcba15a5184a6c4ba38e1e19d4349872f17460f1c1e492c097471c3c33a86930e5e0d549e98bdd11e9)))) (q (q (ReplayFast.packedGroup 6 0x4b4645842918da320413b8cc9185a0cec62b803902ae31fc98586d508fa03940738099006a03ec66b8c8d0c421d3c3eb8a3d19a62892310c437191631fc072930b192610a402285c7197a14fc2a788ef011a322413c804f194e188266bcc8119261bec37a85310ea21dc465e4cc998da3204649812d0df61bd427891c5191a1dc43a88cbd055e06ba65ec6630cba4c2c36a82ce98db324c09692eb0cd231b25f4c051008a19a42e2865d0b9210dc0b983ff17d211f2096c051008a1c1c2e285c9086a03b41ff8cbd050649240468173025932f66408277090e3224210804f0b8a172421a83ff08b6314c5fe8c9509e230b419d8157196631fa64ac5c50b9210d41ff845b18a62ff438386f5191a13ec8e28c5f012602bc3f088812769309e2908c27192932c66298435192e2ff463f80dd0b8a17241ff845b09e2412c6168c8102ae02c43f087f3023e0c7c8af8942984f0b4c61385af0cc619a42e385a50a7a32464778494984f0b4c6138c910b92171421c8cc907fd324621c8c90984f0b4c65d8c2722d232440458cb125ce45a432e86630da233f41678cf71a121acca2d8cbc992319a438385c50cba172437a83ff192213ea65dccd705a532460d3847c95eb10dc65d480b829a485a290c2d30e0e17142e48cdb15ea322421683ff08b61484629848517fa324440581d9188e1c04643d1cd261914862e285c9085a0ffc22d8057017a198c33487070dea322c24d8517191a109c64384fb0bf2148462f4c878cd2197423e4af585a6335c16980bd15ea321c05d8c5699bb1f8c0554cdb99b60b4a57ac1a715e9336e66b86690802198c05e849899b30534a714cd798a610d42e285c907fe1974a1047ff8aaa14343ff4cc98df617142e386f50b6613142d7863d23221dba65dc3ff0cd246c264bc5c50b8e1b348884c87817a2bd2636d1b118af1c1c2e285c90dea4d4c1ff4af58cd2171432e85c908fa0ffc03b9367024a2bd2290c0d9017a198c33485c711de126c254852110da33243f34c538b8a172421a8c9698a333fc674850d18b11d763ae8c510a0e14246294c5199ce143462b4c3982c64d92603c0530212469228cc7630c790b4e2e885190ba245cc16986690cc6126a2b5c7ed03050b4e2e882d319be14662d18ce285a74b8c66c82d301c61462169c2d318a2336c0289055187232ec63691030a3315ac64342d3a5c6336402890551872174466e8041020a41ec0478099180e0b4c06f80ad0fca218c28c8cd7086310c438052e38ba245ce2d68ce28ad7337482a8c390cd21c1c33587090cba069c0d082150ad611fc6369015072645cc16992bd19c616ac66f855507322d2295ecb9316a605f454a51dd80a2477290fc5f10415478e082907a8867041421951d7825e4c328e9c14f042547160288cbaa35b171c2e49460a34b172c2e4803f28e1422613d82d5211145ce2d98ce2a2df0b5c99a516d81ba4bf289cc4650161446604880aaa1c30cac08d5055822a2fb2825c28b0ed245ca7f3c0e30425336e28185c70b9214242868cdb159a335a677c04d04d61f4219dc7090dea0cec97d4c1d81aa038460e4af580822bd2669c60b0c120b3a664ccc9036e06e460a4ccb8c0a260a664cc470396305a65dc0410b96172404e81070069312e6258c5d0be2314a653cca7191132ce06e88d899631c1c8e64ca798fa17c46494b098cf21c549d091b89453335c2e78c9a92ef11a446c48b9a22a14ea19cc43f051253c2091d01502450b4e603846519b1066e3ef91e2824725dc0918a6f033617e4514812f1689066e45c812314de25dc01f82d30672066c33187090cba1bd4584837306ea0cfc86f82af0da92c26924921f168922e645c82d30516171c2e28643087e2f7c66592e29173048c537897705a6066c331865d16121d9445c80f120952c2609182d306ee2d149888339243e048c1698377168a29bc4bb85f9145319ac3848393130b0e5c5c2412392ee0b4c0cd866b0e1226140918377034a0e4c369c39d07322c22091c5c50b8e1b4c14592e30c8601dc09146d38cc61c1c32e86f51452329c14386d50da616b427b4ca782d619ac384837f0732048c4d581a50725048e01f80b3024641ea514c16b145204bc1bf4a298cc617142e4808b050e53cc1ff498585a62fb4514898517bf17142e3828b19dd28a616987070dea26143b484fa930b25dc01f83390336198c384865d0dea0e741cc8985067e0abc36986d5197616cc1eb8c92930b198c33487090cba2c244c293aa92ef2f7c1698a2912ee332411683690672171c1cc91c5041632c45c14bdf85a628a44bb8cb31992066c8f48333063e0ce42e38b8515ee0e84653937b17bd329e6208cd306920f1462e81b528912f7e1698cb31992066c32e866b057a0dd45378bdf06661c1c37a8ca699df10e43214ccb8e0e474a664c66b0cba0afa659c2d30cd6197492482be92ef066c1698a2926220ddc659866b0cba0aec6648977170a0e5c5a24cc985a6066c33186690cba22e4366911892ef0b4c1bb865d0cd64c440cd82bb19461eec32e913912ed32ce17f8bd8996346b49f24ca7887e13f245cc37b117128a616987090cd60e4c19c819b0cd219740cc82bf227e28a49d48d01215e29bc50c856f13b128a62e285c700864c449d4807726810b4e1698a2919652f66335865d057528a616983390336) (q (ReplayFast.packedGroup 6 0xfc04c907b00160fa438386f5024a13fa005ccbb0016198c2fd82d3024e19a4090820d0b8e20e429e85a31921002e32e85190ece0b4c09384f118ae19a423e84c704c2002c28b804f083a0cea130c5fb024e0b4c331866b0b8e172c13192e917d250ec130433b82420cec0aa8c0319b231e46038c5c8017131c321841d009e049c0b9865d0bf614643b382d309e2315c334847d02420cec0aa845b086e011405c902b1842300c66c800b18ce301c6264643898e049c0b9865d0bf614643b382d309e2315c334847d02420cec0aa845b086e01142e38517017240ac652800b0a7a23bc65a451786760b4c0938437024233b428b8701184d002e01c84290d6612c443887f30015131e09381730cba17ec28c82d309e2315c334847d086e01142e38cb719e609d405c902b195601343218421098e3392321c12105a6049c27887670cba315c334847d067605546018cd918e2301c62a4519824e0b4c28c876917bd14661698127024210dc10685c50b8e146431e876321a914662fd82d3024e10dc33185c50cba171c35886d70ec6190c03a85188ecf17ec09080e301c232da28cc1210bf60b4c09384f118ae116c28c8871094e164a28cc65d05a6049c2788c570cd211f4090833b02aa011433187f30ece146424c47678fe61974169812709e2315c334847d02420cec0aa80450cc6145c24d851981324e4483d433b85a6049c2e3833b098f14f4477433b85a6049c2788c5708b6048461f8c3b098e30f42fd8c3301c2107428c84b110de20cc2ba87870cba198c1ec83d1186a30dc621833b0ece1b543de87a725d914662fd82d3024e13c461985c50b8e1ac43598c430a323102263c1210bf60b4c09384f11866131c620904b07b230d2263c2d3024e13c462b8c2b186a131c49f4c2b8bf60b4c09384f118660f64090493f884217ec169812709e230cc13a8c5317ee048402780e118ae116c1068045127e304c02888d90356053c9178c2a927f0b4c09384f1086e05cc022902b186217c45fb85fb1866315c22d86630cd6171c05e938d058a0b8c3f0893f105602348c78283043a30ba2fdc65d05a6049c2788c570cd217ec259847c984f34149b68c5c8bf703c41698c53024e10dc02286630cd217eca7b911721b91b2621090bc8bf70b4c09386c9024205542e282af09e2326408f87f318a610dc2e38c2d184e181c2fd9110985b0f546614c2782424bdc169812709e2315c22d842910a11b26169812709e203c421b8121008a1b2402990dd25e91b2609082d3024e13c461592f50242053c169812709e2314c61e80f118ae116c21b804529ee43746098057037e30ec20e86c898434ba41579136982f03ac8b74c0381fe1f5a5fec28b217d2f66285853695eb014c8f14a3d884e12a48748536824f0b4c0938707239a314c9864943836e04b240ec0e101b6300a02ec50b00b9049e1698127103a011433485c50b9246c41ff8c5700ee250a512c04f009a32a24a1c1252471236e38888da824f022c03a8126903b1c1c2e285cb239a09023f3c7e71029030e0dc910901851fde0718c208d93207461e46218cc619a406782010929164e65b83d91985049e02287070b8a19742e486f507fe13ec227812520f5048661381210b62049c0d38707190d148604c809d0361102e08081cd223504b6080911a824f16c488f4121984e148416987070dea305c09681210676049c65884fa86771d945ef412785a6309c2908c17024204b421c812729e21d8c88f4127990230b40ab85c90b8a10e41ff8051008a19a432e85cb04fe0a1463e8c7b128611f404c803501f6046c99387f6824317142e4812d08720ffc02880450cd219742e584f1191a0cec645847d084e039c04c803501f604140908127188e42fc8af815304c609fc1448c7b18fa31fc01d821d01ca1f1219dc5c90b8a04b42788c8d08720ffc22d85c718a61b242439025192e2ff43208c89190231fc131804f083e057c659412d80a204b421a80ed0676102ca4e84f119263254640440b825a1c1c37a85ad09f50cee6298620825b324c0968c7b04e200ec02880450cd619746458429067613c4646840b18fe4c2c07285932782311c082907b01320aea2c9c0e500a201144388c8f024a12c483d846501322ff2205c33b1916014402285cb0b92289406f8bfd013200d40829033067601442e485cb008a322c51280df17fa026401a8105188e13c4646812d18f6422463e821d01d6471464984290cd61c242e38287207a10b46448ca70a16102c2db85930402048c6428395074a082a512c12d18f6422463e821d01d60cec2788c8d238a324c645842904e200ec02880450b9617245128bfd013200d407d8105188e054c3e24a25815206ba19dcc93191610a4616833b17fa037c5128a3d02ae056464094f7191928f60968c7b211231f410e804d192609c401d80450fa21fc451e924318bd28f68448c7d01d601442e585c9013a48bc01a8c4701f61f12512c33b0c4304b45ec433b985a17142e4833b02b22bd4646433b80a217242e58045013200d407d8c2d1916324c0968c7b04e20cec0728c7f211231f410e923d185a0cac63d433b992604b463d8271191610a419d80510b92172c0228099006a03ec3eb8c2c86771c1c37a804f00963224623842d0e0213ea096cc9300a2011433186690b8a19742e385cb0b92) (ReplayFast.packedGroup 6 0x135c98d833b09fe0dfc37c9062803f15dc00f82e505d6508c06683bf280e123420389d714b628d428c867708fa105c524849727661a44250914b278e1ae4532824316c51276117808d0402127426380cd0082007c0228577091a101c28b8519082e2f2c24b865f229614a486985ad09f114a62948579140a28245068a1319a62e8a294c9eb13ce27bc4fa860d17451466935914b0c8d101e1df8043008a1c9c20385ed04be19849e3451793c215e44ff42e5819a1abc1df82e505be19bc12f8bca891b033435783bf09764524856848d082d137e4d785791365131e1df801f0aee541c20b825f052e4f1a24ec201077e08bc046874d028e0104022833b09ae4c6c27f837f273d081610a820488fb296c3048a48880f033400f8043008a105c5e591490cbe519c2f4871b0c890b563a6872b061a137a100c2010aee461a100c577284608bc04682d5080e0804169c041008a0b4a100c2010afa15ec4fd44718e421a1a203c5772846285c490857f13b60e8ca118a17214228144908045142611c4506918b131a0ec41cd879912be23cc18686052382101a238c041008a4c6a16ac22f011a15dca1183b505aa263450b89210afe276c2388399142511c60208722880f225ca0d89fe86771cac186948085ab0ed4117808d0aee508c16a857d122a0cec10043a3852e1a3489f433b80821c8c1cc892c85ab01040228577284624cc2bd89fb05a714f427c422f8aee508c029805100ae08bc80f8453046228641df89350af614bc4fe426180aa014c38586fd06cd08c602a80510cde1994174422f80ae015402880530aee1abc80f845327660ba41df852f045e15fc2be89dc845f247c2bc8922840324d44908579123906a6880938c82ff10b4a69416d85aa09ec238413d864a08ba09cc3ab07462b5209bc7472245048609281208247002c1f48bec824300fc2e585c923b9046e00583e90ba1044e2848101039e446a02cc0690016036c06a812100b2302c5fa82612112303c600848718120f7c2f8811317f2046c5fd8101036e048c20488052419048e2438c090a1a1224606411b8016121c60483df238a12245fb8c0d038614349c088ac8227036c02c81211816098460780d517ea42246008487181217c408d8051245e044a08dc00b0b8a171c021811b1439044e02c80db024203545fa90891802302c1308c0f090e30242f8805100161bec383866b0e1217142e38bfb022601040b0839304160e0c60281fb26ae12242928c0d1ff606f41408aa90237173c5ff41138352016609080e301a201643fb80510132422465581230236044c19d813882370abc64e85f9260230f2089c0e300b2048400582af193a046c2e78cf30fee014401f809920f603443838709022604dc09cc3cb199904de1448099007e1bec38385c70b920b5c067862104024ddc814816d0a51048e071805902420abc64e87f7211232ac10e8051007e026483d80fb00ca019c068881f104a1fd4091928718a9048e01f81368237038c09082af00b232743fb908919560874028803f013241ec07d80650236207c41287f50246315409bcaf521c230f2091c06500ce0344943411b843a019c11840598016035402c8123183e0f7c0908261184a0abc60c85cf007e01a4068811b00a604dc21d8167011a0fbc13d884f1836216c2034137807e016409082af01aa3064091811b00a6307c0058261184a01a406883e90e0e1bd425b8137183609ec0468161093a304a09bc00b07be173c99684068237035460f84b701aa305400583df0242098461285cf00d2046c611850b265a101208dc0d50016048403380d10236306c20385f110c220b4126411b80aa046a093c06500d204e2091c12101a246b4217848500ae002c1f487070dea048c38084f6824700fc37d87070a52046e86e903280b3016437a800b07d201442fc870709fd01660938051007e026483d80fb0242422413082af00b20194033800b007a121c0918ced18ba32bc65083df15ea0874620813702361fbc3fa87bf104a408a09bcc41055e4872091c121055e098404c8051007e41ec07d81270912121c09b80d1024606f409e4123a112002c37d86630cd61c242e38c6318c231146378407043a0cec2f888610f5a0e54634820b105a048c1d7918e827b048415782610132014401f907b01f6049c2448487026e1c2437a86fb0e0e15b4844806701a2002c1f4866305a60cec3d6817f0246033c161813d0d9e28a420385f1272504f6243848900a200fc04c907b0df61c1c2e28aa30af22a6c292813d05ea3fea19dc1fb05ae033a169c00b0b8a171c6248c4b0b9e4b945e2417f8132014401f907b091208340a18204826f1c2437a86fb0e0e15b4090908900b20344005803d0cd617142e38cad193e31d462d8ceb1a0a087409b83df0b9e17c42038aa9178a21740fd87c1072a05fc5b54261887a325a09bc1b50376033c16b8cce824f049c0db81c3091231d2093c1210132014401f907b055e03ec093908900ca01a40058489090e04dc6568ca907be143409cd37f027104de07d8065026e0484034806710061ff440088271012214c13082d319d6326c2aa821d030a0e5c11742d38262002c1ef8405080e14343ae8d050876325a130c00b18ea4d64637412798e606dc098806500d2002c244848718a233a409c83df26fd048640e8c1d00a2))) (q (q (ReplayFast.packedGroup 6 0xec01e87150bb115763428905007a002c382900302ee06342af855d124a133c2be89e52162291a4ebc9cf140615bc9e789bc939f272451c803d0016427494249c9938a26f44e79021140527164eb820b13920e6c4e2896893af24141ce899b12d1273e4e4820b0cea00dc01e856f088611bc4328869214623a4a8686df0e2e157c4b4817727b92726482803b007a0e6c4b493cf137a15bc584897d143527165019451250926fe1ce839915f12686980832b104a1fd440e401b803626824dcc01b17c526ce00d8a4c935f006ca85484d80362132104c01b0411269600d92129337006c6b2498d8036417a4c1c01b21ad25f600d923a92eb006ca6e496f8036421a4afc01b213d0c6600d83188983006c26041978036065a4acc01b21bd254e00d90f68bc7006c2f1494d803643724a4c01b24b5250600d91b6854f006c15344e18036138249fc01b201924ce00d910e925b006c88e4921803643fa453c01b114d247600d90928897006c22549158036425a488c01b20f5239e00d902a806b006c01a408d80360232469c15300b9228e38394bb00151c1600d8705063a0c6c14d909e913b006ca534873a226075c0e28e5690c3054c2858a3c90bb19f444e485381b6474a1c4c7370711213e01d90ee90831cdc45147018ce61c0241cc7852191207e34d88408ddf1c44377481d829a4a52404c0ff260d01e622a807885430ed4150480584ca4e1a269c4d3149d165e2cb8bb88fef1caca3547c18e5646f23d3c72b254d1d9e39592b68ebb1cac92947238e5647e2390c72b233119561d686548a231cdc28847018d22431a22bc65f08ad1bee38893da8ddf1cbc9ea46db8f764a6200bc153002d029633480a48d9f00f492346b98dee4aea356c01b087e0a2487f403f88c200343f080ad0012004c01f43c187821ab48f3468780364f74395812f032a406411b9096816b006c1fe80b48cd719ac1ca435f86ce0d7c08693ea8c8f3a3c6e781bf1e59190e26b853f0625188602b80530e7e14fc83946058cb6197c24c45fb87520eac48745f982ba056c3ab45e98b7a069c27c45d18926123c33841ff83fe052219ec72b067914760b2851d2495145e18685168b97006c9b545198a1a440a28bc74d0db5030e06a80c287df0f7c20d83ee8a0307b49cd43cd87be4d6a19fc1c704250cee26b873f224d0c4e38e84fa85a7108c2148fac8197405c57b40a78e7e1c747fb407f80fe3c241e68ef880ff0f64a7a407d8e560c4c19f407b8212078c61c92d9013a3f942ca819e80f30a8c06580a6808b19fc31793be8087006c0299120808318ac368403f807a1184211919e80370cec020801b0a3200fc28b404180820baca13404180fe00fc169804500f201f4180801b00f6010402184c706fe29841b68f35065637ea263c73b0f66448a169c39d003714644c183711222006c0228079019e14644c186ab0b1e502c4a982d3098e3fca169c2d312b200fc4be851913061ecc4ba902112be15ec8bc44c78a321d1c4c1407f80fe14044a6803f073225f2238c4cf0abd01fe1ce803f0a02269201fd14b08e214640228079007e01f403f877f0f5e1ee44a48a3514ca296c18086470d2a0bb430a92ab098e3dd46a1846913ad1466a138519008a01e403e83008adb1cac80c45198a32405c342913f06760a6c4d2897c8a5f1284a3445198a321ac4022807900fa0c04a1345198a5e146416989ea8a33011429789410d36146426f9021141114be19d83990d0a44fc14d839d1299146619d8519216a0e744a945298d3a2dea28cc33b138a25bc347839b226a266a280c6852269127634986b68747012c66c4045a296011215dc71d0a921eec3b540458746140424e82bb0f2a01f403f85190a5244ec3de8647008a14bc2b78b790ad9011601f80451f6e35a42348fe08adb15b43058615147647dc4f5456d9446278430694df143914a602180450a51146602180450a520e8c28082bb2276408428c8a091746284a297ca2f0c2a294a280c50107462982280d13b05a627bc24e82bb059e1a4c26f90211419137e221856f2341127601f8045093a2bbc4e4449d8576010c02284df098e26e423885eb0e4e12744e78607138a1c3c349872f0082011427c82d309fe14c44d784d90ea6488c4d944df807e011457787110b7e0aec39785010a6214f426f88d3258a44ec4e244df935e0aec3bc8fe910e640844d984df099e42e43cd90cb0dde04c41cf89bf06064812280c041008a13e2150c2a107220c54850825f0e964f1c28045298e4e46fa28cca090c2a27fa15dc47d0576275c263c03f008a2bba15dc47d2276296c03e914b00fe1464238864714ca131c297926b14921a442948a350e2219dc01f8043052e1a3415d82eb06da4b02297c47d0676260a294c47d22962994398926b1491146623e8041008a14644c1872b0a5244b450b45298a3211f489d8a5b22962994536870f098e01ec03c807d00fe110c2b7950d11ce238444b90a30a521b9400f85588a53260c3958041008a1d4c3aa853106d213f43858cca8a3311f428bc39d14d9131e03d80790086011403e807f0c0e18542f590e4893b010c02287270cfe17b2246c5bf221511f62c7942283a7074c0e58e52880f368c0e78d7085cb1bc437e84fe845f3a646cc8e48840303349d993c6803f08bc0468045008208041df849d003e) (ReplayFast.packedGroup 6 0xdcc02149e78b5a279609781b3239a13e438584db086a11dc8f083fe8d93013c36449e181fa1424990490b82b210ac08f890b0fea002466e49db825e276c0d949df8d660bac6af916d10d5276e097872b23be0cdc38591cd09fe152c11d83312761272606e89c893af04bc395868926fa47324eac30d23bd273e2d891cc93934bf407f87e10fe604724e2cdf10746395238dc68b0e36404a4e1c45f252126f6049842307be0b024dbcef507a63b8a4d7cf4904ce3d724d6c26b04ee3b324cfced504d23bda4ccc32706563ce24c8d27107dd262e0b389b28e931d2429549819c663a640df8d8a92f725ec0e881bb039a35c24bdc22f037206dc6bc41d3880e074c0db81bd1b01101e4bd81d3080d25ee6c38e2f03b23a8a4b9c14f029a37a246ac8d5015525b670783d31c0111864b684611ac6117c6ac446188c211947d9496d9f62357c2348fd092d309bc1398f3692cb108c1d1477b85261dea1fac3f50069213630692ce8f631ec442649578e56171c3a592b4924b16e42da816f01ee172a486c2970b8a1a2c33848958ae2226444a884b100e0fac00981828df31be438584f6921700e4927490781da01440b985ca920b03f499f490382164b420e9c1b903a523fe6cf8ed1058a3b7a47dc15702b6375229dc4270a752326075808c915f22bc68b80dd1c0122be06f80e51a2922967c784651f152246029805506b9221e02a827f011921de25e84b7011921ae7538eb70d663af2433c03d007600dc69c48659c7606fc6c8482f8886531a407c72f2a1120363dd874106ee2d323f4c4430ac11f661bb94e88ef71a54448433d850a0a2c19e476f97960efc337891d04b64f1a064c0c905ee12b239dd45314811c16311948c8287097c0a146df816606c2344d4bd09f518b610a81b28beb0a1c14182b68bab037c9b745c387264a4c384831d12bd0ba608081cb03050a8e34593be853f07b49f441438d4e489c20980cd077e0ba4151829f063200d40a1943e8abf0ebc90a455d8d2e53fa236d15325fe507a202c4432a1a15bc828439b96be0e5c58e437d873a29da16dd0171541051e0a382958e9a4ef20c0c279289902e69b180910fd1029e12c862d2261018e80b8bc280c34f7414d830f23c21a2c11f9414808b1deca7040078c5e1b42000c46d0bea000445740058e7e151496140018736001c00286390c761eec000804511fa12ec2a489010b7a085c04640458f7615244809219042e3a840464005800a241c1cc839d133222744b64007873600140038045144219e438288a51fd2170c52c879907320e7c8008998808b0e6c00280070f76539400089b70cf21c144528fe90b86029c4ea89ad0d2e450a003c0010a92001c4e188fd0f7644a4022862f22ce24043b983fb24f20a0c81e40078a921c6c1fe90590d124acc96e84f90c6a241c095808d017226ba002c39b000219d42a4871d000a2294382839d000e018447d895107fa1a248028239016a13da030d1cd025e1c2c8f04007920625948e683990d0e2642002c39b0d6200f401b8039000e00143d985c300c2464421c8e191ab215747b381a71e25001600093cf13aa26dc3048004800f3fa43488001000e170c82c89d50e6a4fc48a18905116a26b2003c0010c0e00142638006800b1a4400240618e3a15243d9873b0edd001e8bf89d4800b21dc7f48007000a018c0308735228651fc45e88a9080a20bc12440018eee19f422185d510ca0b6c34893a30cfa17544328fe90ade21a44748399293e1b7422190a30dbe157c2ac8001073a0df426387d88003001400180010afa51fc0c0829510191f664fc94b313010df6221856f0cfa175443290a310d223a4a4f86df0abe0e641ce8867110e1c1443588c9000a000c000900709be060440787d9280a181c2e1890d146625f44c042db8cfa175443388870e0a2194851839d12161eec1be91450af20b6a1bec5490f76277c48091290c5e459c1fd80a70ee649e447f895706fa40f2485c907144225f44b642db898e28cc16d8a58915f11b481088ae92131d0415d4901899646a2457c8af073a2572457c901073222744c545f588da24241cc839d133e22744b9446da02e11b22ebc7b70efd157601b803b007a3cfc1578d5888db297c2a4846c897f132c17f86d888db297c2638a6b073612fc528846d13e6162419d84010bae28b4304855d115e22a22ebc90b007a002c4be897b155e0e5c4d1446d898e29ac1cd84bf14a24084508871d0d2e1de42e08037007a140c2bc84cf228623d447888ab10d222cc44d90850aba28b48bf868b139a110c33b865908da158414784a102ee17d430393bf202608e447785d7128a530c7f789a28baf05dc485803d00161abc2eb89a302fa24ac06690d08baf400c2eb902e8beb05dc485803d001617d412186b7280a0bac4a294ab0d5e24ac0be89a3200640bc94985d7863a24722aec6730ab912fe8108a11098e29ac34b8735121600ec01e87bb097e1a1416d912f228e28b4303801b05f225141d4892513e615e43cf88f51156175c38c91eb12f5249638e873f0b12457484d4919a95a4eea16dc62f05b5241682c89188bab00dc01e84430ade11ba2aec03b007a18242ea439b8736405c521439b938a26f433e803713ae00f44e78a03088611bc43388870e0a286c43290a3139228e4482855d12fa082c1cd89688e0b)) (q (ReplayFast.packedGroup 6 0x1aa4a2943f387ae0f4c77c43c9a4a213fa1c1c5b10365035e06b8d9e823b04bc8e684f90e16045e92894ec8227191471c808c80db39cc1ec8e4e80230bac097831f08ea0044036886b0226045c3598e2501fe04743fa87e313bd045e18f8d69139238b2089c47500220bac036886b13aa0f240b7812f063e03bc08986b304ea389401c80ff023a1fd441283831d0e053408b83f3050626cc4698fbe87e7389439594ed10463d0a08bc1130d6604bc03684751c4a0e0c743804b007209d400882eb10d60c7c7e6842b05e6045a1c1c31f02261acc097806d08ea389400882eb10d603fc08e87f5104a0f2407789d500a60fcc22c82830692262c4eb91d51f3e3efc37e834d07063d3c301921e88b338942f18f4287e733e4395812f114605bc8e6927909f21c2c26e84d70a024b441a681e9267a125a089c3c901de11d400882eb00da21ac4ea816f025e0c7c71680ff023a1fd4412885502260fcc7eb80e51fc23a4c485828313663f2420e83cd07463edc133843708b1242e716872b29da3d14411c70b26021a2422cc8e71e9d0fce089831f025e11d40368e2d00220bac43580ff023a1fd442a8825079203bc4ea805307e63f8422c882305064df44c584371f920f347db48239c5a3d142f1d301069a3d3a22cc41913d50fce23a806d1fad044e18f812f08ea01b4716801105d621ac07f811d0ff221d41e480ef13aa05bc8e684f90e1653b4141842d02263f5c7ee8fc91d2605642138bd8822727548e68053069a18b2036c459079216c409783c913aa0fcc077806d04ea1acc008816f08ea473427c870b29da0a0c21685e3022600e40a6939d0fea208c7dc88d385e61b22411d39d0ff221d40a6842b0b5614dc28585091f75044e077812f239a1c2ca76828302de13e42168de11c3e279c2d581131c41178e4ea83c902de03bc09784f9239a1c2ca768283085a09d4359801108ea377471b8e811cfa00e40ac842b24de013c3f893a480db01b422cc011025e06c2036c3c90b6227541e4801108b2208c1f980ef01ca05bc09791cd09f21c2c26d84dd29da0a0c21688d3121601b413389cf0bc63d424e7c0fd0b564c8428585091f8d242e07e804b07464cdc20e8fc091a710b40728e3d1d1203fc73f804f139d10b602b842d0119208e1f9812f1bbe208c2d88e269047378c21381130b5638aa22cc01108ea04bc18f8eb51c4603fc08e87f50fc611648b68d5c88b30bcc23a89d507920fcc74280ef02de16c40978e23239a49e427c8fcb09b6137426b84590746099c7a685e3816627fa22cc419083e239c99e8fbc87e716c40b791cd09ba135c136c215029100464ea83c902de11d4097872b0346228c008826d0d6609d47128d5f19f203744fd8e870746235420c84210c2e02447df88231b8e015c7a180e905060232136c72b11460c7c6b48e2d01ba3f5c7f08d0b08ca02c43f087f3103a27ec7494011879216c41f980110d660f2413681a308ea04bc8e6927909f2136c26e84d705e609d418f8459273a0e8c3fa842b08421f8c6ad8fb90156015c99e808f0bc51166740890b1a450fce00882750d660f24136847505d616c409781a31a2e00dc6ee88af239a49e427c8e1f09b6137426b842b27821f84055808f13fe4cf44694011879216c44ea8475079200440728a0904da068c097831f239a27e426d84dd0fea1f8c1f9804b01fa11646b089cf85e24cda22cc0e511aa02c40478465094627fc1d182671ea50fce072845884db30e426b89ce802328240d1816f025e1cac18f8cf51aba3f3c50280dd1d0a4e7446a87f5011e004404887e3104a09b46e280b11e8201440748469050602347d784190d120fcc1d184dd0bc6099c7a64a0983460bac09788af1a3238a4711846501621f9443185b1025e389c21384a8940b1cac09788a313f7145c61c43c988ea0f241eb8f228adb06fc71b410b8f024a6c3d1810a87930f2409781b288b3349489c8e8c8793275423a845907ae27ec359812f02e6151c2d18f1f0792393c50281b503b2367c02880e7011a461c141807d0ada521a502c12f140a37ba1e4c4750d6627541a483c91dfd27ee4fd8e55025e37c49ce87f5104a05cc2a385a31e5e28240ec8da500a2039c04688e705063b549808ec6941304bc6f88a05863e5122501c28329d927ee1a48f0693cb1cac09788a30f46043c19a84d927ee0f0ca43445988ea275409794b324f216dc8e684f909b613744f286b3109211640d948d393ce22bc68b8e1f1bba234c70d4459813611644ff933d14060f5c4fd4a0387ae37ba4fdce4f1e2a410478e80fd0a164c824f2c12f13ca06ca0fbc1f70f15279623a89fb239a137426d812f09f216dc93c94b313aa212404d89ff267a11641eb89e493ff01542f149fb81c2039479049f9823e20740ac8e8893eb03f409d418782aa061c08f49f388420e8a469c0370096234a2f1c5e3006a088ca7649ef8d560d2431f49e78856108470e49e5a05a3c9478c841f138918b69ef80b3122911d609789d513ca11dc0d880f702de0bac31685af254a473427c870b09b6137421a94ed050611d49a38775033d11de2d7812f239a13e426d843508ee0cc41ff49e593aa279c4f28173025e06cc079843b11ce27ac4f789f304ea0bcc1eb8ed71cae26841d18ec908420a0c4d98f1a93e70f5c79949ef825e279c1eb8df293d7) (ReplayFast.packedGroup 6 0x391419e8edf273a12943fc88430aea26fc1de83bb25fd273e1f4800b0f020abc15582b31393179c1f2927c938b393c6f78ec513423b42429c1c310a526b66ab86b31aa50cc66958edb1c8a3c2c1988ede9317271420e8f18930337a43598df091a712844e286b3104523266fd86b31c21216676c86b31ded09c67398f8d1f063cec6a48f890096053c212827101b625da42bc91d0ce121463c083e50ce21e941ae45019e160e8c72743f1809a01246b9400d8846038c22f800d0846117c428436b82a20dac4c0403f9a4e3b0c06f803e849b00fc22f8d2907e234dc304824c846712847858e511caa1404119426f84de09dc763461f8096187a2e7c4a11e163bcc6968ef711a63b0477584650fc2173c8d146bf90ce128435f8f0b00de1f5442c87e11192267c4c58857007e349a4cfcd35007e3c3242bc857131734c49c78d9a9303128423d8e511a3639547208e4b08ca173c58748578b9e117c1f8427b80aa09ec04642339c82390c725821d0b9e117c119885707e125ce193832b1cb124860268e5e91ab37ac1928de491a73bcc696938f1b2d23267958da5271e34da45cc3d51b69140672083251c8d029613180a50a01228e2488f6a90e74cac75347f39dce36c40df8e6e8f5b3b9c0db8e6e8eb706fc98146bd90e636fc78481bf1cf518b621c817f090114861d185210c3f01246b8460381be034c6e3452180724bc21fec0e307f914064d6899e88ef0f5469d433182a200fa188c61f0c3218445ea427d8b9e4842130cd5f2232371a0fbc30d29d906a698480ab0122370208bc3d51bf503a602888c8814b0154046401f92f626040e281c11add004607483310e5604bc45186b103ee004407b847711a606c42fa816f0b5e473427c87030e16136c21a89fb29da33ec046826108e6014445c830105b20aa2008c1f701d20cc4008812f063e007c8e684f904fa1c2c26d84d703620474a7691df187208dc0b78219085a06a4052875b022e4c7446a898b07fe1fd403b87e324ae2452052c12f003e473438594ed046e06a408e84f903ee477c0b786b101d20cc413e8219085a08540d89279254a1cac1808fe5014a4eea0d4c0510a42245200fc1f7002204bc0b882190a8e16c42d2801f1c1224b41e489b300a601443f98d450346140200fc1f70b4a16c42a3821902e203a4198812f0d62242c188892113660c04028801f1faa3f7c6e88d671392037c23281a8862304bc05d82af139d07de0748331002204bc18f81b3017602dc13e81f7087616b42a589db13d6239c1888877139e0abc3014311802204bc11d890b1e6e39bc7a389a11c1109f605980bb025e473427c84db09ba27fc1ff80770c5907de09781ad0366405c358827d00a222742a585470a9211d411d811d121601f483086ff0622178c2dd902103ed178e02881ad0f7a168c4dc87ad03ea521a13ec12f036602dc05d81ad01d20cc4008831f04fa16ec0f986bd139e0abc2f146bd825e004418f890b0bc509f62a485470a9604bc0d980b7017606b40748331202e004439586b10f7a168c3c0827d139e023401394c90e16477c4f2826084fb0c7c131823b12160cdc19e827d13d61af46ec8e011c0e37e46fa897325e5275677383d51eb9273e39594ed066e1c2c0b984ff89fe1a249d7808c939327247eb84211f7d2726214841d1f911ffe0e787fe917303dc0748011025e0c7c2d784f9086a22e410b85b3079210b402a89c91c0637647038d6b1bfe37e4069826b002d27264c587ef0ff63dc473792631ed522e600885b31a891d6e68a8d431a7e35043ad898b0852056430f88b891ab034c06f8dac8fe723543f087f3273a39ba4c5d39d023e0564734492d861a0472485c281050e0cda3adc75b1a2923566d88f6f271e3dda3adcd0f1a8634fc68f80d90eb5234e8ef85af0e164732457c8af01b6038c69f48af9a56037c76f46bd8d7a3b947228ecb1d7e0e8c10e8617247d1afe45788d511a51af60aa8187023e1afc3f888170d79235606f80d91a19234e69980d31b3d22be06d80e301aa3442435c5550ae121867528da70396395a411cedf1dca39143adc42907451afe0df81c31b5d1af66ba833f1cd90f3e73083cf1cc5153e0ad814f1bb511d602880e70119042e3c0814902161d1c82443fd81aa371a19ed22b1b2a36b208bce051c0234542328116823b04bc50191de822f380c70088af1bb221846ff40e9802204bc358811d0c861afc0d981b11872045c3b4843f0ec6153c3ad91d9066e477c142870b0c820cf4356808d01a203a47048e6f1a8a23540488db0867b01c423a84590601045e09786bf03661cac8e684f924f21af4385843907fa0cf48ef9191022e1d9449680f508b249ea35fc12f0e5602ec05b86bd0ed210fc2a791d9066e477c142870b011a13fc01392b88d7b04bc8e684f90e16136c99d94ec8793085c10c808c823b04bc358811d0792499418691e08d531afc32486bc8ccf3d7477383cf1ec5180e02885e39b623b9c7048e6f01aa06fc0c345019ed638247538e6f269e3de21e4c12f0e56477c19b870b079100464ea83770021045e09791cd09f21c2c26d84dd087253b48f0933b0c8202ec444868f0cce514c4a440118022275435881170a02499427491c08a030044358811c822f0c34008812f0e561ac408b84fe88eb04bc395802728a6199c44494c488b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2044739379286a14f42d6843728460f0a006c0bb00190196071804b029e4e1493f400d80ca029404c80e70b5a152c2a3847504c601bc06b81a505ca40848b08c1703ea4cd416e83bb033e03ec006811300da070c7b683d31f15044e1ea8f591c1e038498a400d8782044c08b83d71cd6003473241178386045c7c3800d1f1d045e071813d08460e8c1ec8116827b0f4c7b2411381c60f0410993151036044c026804b1bad044e071938507160f6470640d780de16b41e8811301ae0f940db81bd1d05035e3ca80d7027a01b60368e66827b053c109881510520f547558f8b067a3e22089c0a50b5a152403783d10a8e152c23a826300ca06b42798113027a0f54411413d829e06dc0e18eb1001a3ae2089c6b10d561e0423a826301ae014404c81ad024a24441569269092a46fc089821d051a18f42098035043604f41eb8e60827b056c10988171036208409e800d12424e1209ec13d1cb508761e182dd079d044e23a82630f2a012c0a78213102a206c414938507aa3e1c754833d1f09035e07080e307aa3d62037c0a5202e151c2a5847504c6039c2d6806500220f4403781a501ae08a44438285138a153c089821d084637b476189a11d9d044e77589651bd5035e27480e5094a3b646f48327162e51b44df406f87a202942a485470a9614f42d68065035a13cc275812501ae13a4355878100a211d404c8911055a49a424a91bf04c6039c358854f0096044c0da8f7325fe05441618257110e18f42f78413006a086c2c1803d084601bc3e98863105a12a4125845f1da5160e78781cf1d35095e02582631e161404146825705ba105c1ee8583007a117c8cf45839e1e076c77d411380a21e5435881130c7a104c2ed454f9c8a0f4c72341139e162164280811306c90ab615a82ad046a215a1b2ce450d663952089c04b02a2044c44f8365007a117ca0145019dc21acc79540d789d201a407284a51db63b847228ee31d2a04040e780d687a302942a3854b08ea0bd41e1c37125fd0d967878f0d1d360cf62aa8582822705449c283651d85035e2aa8894814b151c03283c30a7a152c2d685e3014a22e40d283c1067a004410988170fe21aac24d849708a210dc3a180d702250e2e6fe8dfb1bf209a49c2411387820e2c1de811312da0f5446443bda9a20d02089d39d0a9d029603283c30b5a178c2a585490149035e05b8b3d24d102960d280d704521ac405b80a5110e044c14289c5077a0f4c7758e4708460f421dec1a51db63b6421183bc8453140411445e38b5a14f405985e303590fc602583f08bc71aac24d849708a210dc02b85e28bef071c6b745e389e613ac2edc319204d14861ea83d71eb11406785904311a61402274cedf07a63bba1e1c0f10786152c13d835c886f1aac24d849708a2105a1e1c6b101e216b42a487a50f4614f42a5827b11aa0f0c24d43e59d66070c71b43d1834a0ef429043c388a20e2e0888496867b038419e422f845e25ec6c381d71c5d08a64c08dee80cb02ec03240d781ae0cf2032c4ef086e13c42a4801100ca14f42a585ad0b4602cc114928111de06b41c583c307a206d41f4800b0d620abc86282ab0566406c2f383ff07ca00c481a931707aa50421e1c04b029e07040df81c31f3238547ce8dbd083a03f4071847504c61f5a1c5c5a30452152421b84ef00ca152c00886b107860e2c1e8c3d1079d0f0e29e85a304521524278843709de01942d680b70a960044358838b07860f462fb837e8787053c1e880e10f210e2e94083e900161e0415782ab0566406c4e442298a9213c4274843709de01942d180b3016e1ebc2a583e900161e0400886b10f4a1e8c38681ad021e0e2c42783430452178c31f83c30f1a22e41cb8912845300cc113928d045253242ed82b88c7f0e2c0cb863e87a30f440bf88ef13661a2c11e862721160a321e8c3d1022d213e1f4800b055e431413d82ab0566214446a85e6904739d40de8e3087a34e7407e87ef262a1fec07188ad1ed214347b643cf879e0f641e88ee88f23084c40b87f1273a045c1ec83d11c15153e4b9811e878305542a740658a921ac403282eb0a7a16b42d183c124a21e4494088ef20c249a424a47918166168c17583e9001613bc27484f10f021e8c38681ad24d20e2c08787910c7f0f0c0cf43c18a9213a427780650a96168c17583e900161e0400883c106fe4d542fbd4a10c7d0f062a484f1086e019429e854b0b5a168c05b86b1014a0f0494088ef10460f4c8ba43c1886e152427884e909de019429e85ad0b464a343d782eb07d2002c3c086b10f4a1e8c38681ad0716043c2f180d707820d44a37933d290e17dc4dc8e4f1b3e3c7c47f81d9121d208e2fb8f151c9e37bc4f98f208bef1acc4c540d781ca035a032c4370a920044358806504c6152c1bf80b7014b098c08980a480cb13bc21b84f10a92004435880650a7a152c2d6884f1bd2391476f8823273a0e8c928934d0fea107475f8ed9104a3b74194817f11de17342fb931f1d95213e07882af109e23561448112909f0acc15583e900161e044e44521874637aa1dec21d1baa25cc47d8520843b05441d18de511aa213c6f340d1908615d2032c43709e2152435880d100ca16b41de92510a96044c44382891d9637a4722833d1d7e087407e939d01324a1c3f743bd8b5a13bc21b84f10022168c4e78de91dc2) (q (ReplayFast.packedGroup 6 0x1a8c17bc2f927d9033606686af05ee479a152c655136d08ae152831b04550e561ca87090cd5127e33191ad093d197e32f86650da11bde5ee94cc84af095c7b146cf8072470c40446bf84d209cc7a34225844a1d721cac71d25960c544a083948d6705fc11e842c8adb15b41cc837c879750647af83cb1dc118ce2fa82b706670ccc1bf46318c6618c4046466781260254689411191ce044221ac4f9086a472a330c439110d196e18690388cab0f5c1ea8f5a83a33a946d381d11e1118fe1eb83cb1ec511de1eb847685a70b4c3f69338846b08d411541c19f52070474846278c2a1c8230fc4cf0fd1187638a904e85831a2c16046179fb63a3c2858fc48c1f03f4a4d447f8dfa13da1fac68f01d2222423f829d05320fd22fbc43508fd17b6357890c8bcf1d7c3ac870c8107021404144818c0e42021b5c36b0901178e18b83628bbb069427c45db8e1e47ea2e7c693292615822c1c3d507964c3c3ab456d951e0e5c542454f870e233a29dc6f70dfa1daa291c01b0ed5148614c8034821751543a0871f02151406925950489df1a1484a44eb8cbe199436b417382e64312274ce311b1206fc74b44a5887e10ec36c447980a2015c24b447584ba00d2226c2fd05fe023221bc3a5075229c2203c7790e6a233486541d78ce64b020e3cda1038e3a2c0df8dcc839b101c0eb81cd03a236120ebcd9303ae38fa203cdbf1cf6072c75743f187e2367472681cb1d390fc61f88d8d037e38d21f8c1b9036e35ea0e9c1d3080e21940e185f687cb4d8c6d843dda9ae2ad21e8cfa51d1e075c6e7433f81aa0cfa1e7c70f20f10d7e385835e879b037c89c41d382ee074a1e3c15d0a750f0e20d83cc8783163ca1943bd829a27d21ddc76926f10a8e31b82a287471cc439141d59ec63a9c0ea8f788717082c3048b6e838f070c0e38d7e84af095c7cf4139874e04e21c1c17f09290dae142822a80ff01fc33342e98b3a125a001c00324190b4e04a82e881af035c1694365a0da41d424e435d82fe189c47743519f3a3e9c7b0433d9a8e11942348f828663196c33082e0847b08f405242f785ee0bd404642a3847a0a8a172d29d0d7500262c7800924e503b6076919685a72e845cd42d187a63e4a160c2390bd90ad606c80e51b610ab606e80df1edd02ae0918727021e029411c80aa851b36dc0df8e7684fb39bc0e08f6284f7035406d8d1284df09bc7bd42718d1e0af2137cf470be23daa12bc6b31f55087610e8257037215b212bcd8f036e35f2126c4cf0ca9092e1f989d48467123c168422f837236fa114c8610452364c0df8e3e845306e40db8d84843b393c6cf81cb1d3d086e3d68ea683eb19743348478837b34ac1e98d2c83573b841e98ef2827b1484274411389b24f8422694c482170d041b140fb85560acc33840e98cbe4742073c65b291d02ae48a80aa81af18543068b96819f117c36740098b620022055c727298200d200ec01d268e067a052c7272511027615a938a811f1ac459786151659002604780090b4627ba047c5a3011d02669ba87270481023e047800902ce14f494d8125021206b2047c08f024a00240b3853d06e20522047c08f049500360068327064a37da047c37100120fa400584ef02ce14f4085406f96b22f9c5eb406d84162d7c8418b6e801b3cec1958e0e801300442a48009001a05cc141837e801b168c006403f80560262006c0090a920044358822f001a4a0401f83bd06b900fe21f90ba801b08bc004800d0a921e0400887a50f4607d427984eb024a14f42d68547014a0d048aa81af261a1c3411392550c7e4b841318281050a00b4047809d082e01bc1f8803f019e01b4114881710321f7c3ea80ab007a04f2067c06f022613a442c850106ca1acc0a88d3712ee3c42052c7a30f4a1e0435885c50e1a089c0d785230bba0a1432293ad1c7218fa050c4f1036501be0de81aa807f029406b8fbd08363eba004c5a300221524006800902e6431415b4009801a0adc2a4800d01ce14f42a585ad0a8e03ec117803f0d624a0431e800907aa09c2004d42b10ce1ac4940863d00de03ac07480a104f6098c0da8b01082e0f74004814f02b6348472c8e7104fa39da004c0e30d6218f4109881710321f7c00480a50846128c0588d5680131f54026804b001234741608e5c80df4a0421b403f845e1ac4073854901f64a0431e85ad1e1601bc00685470a96004401f8eff078e3bba01fc867043a086c075836b04f600fc119804b019e267c3ea87d10fa621c4418882d095209342328d30819f037c1e38d2e814303ac07482f5019e00b405084171601092e1729160845f13c40fa406d80da053c0ad8e610d6639da09ec9ad1a7903ee07d800d056d03ee00685ad03ea13ac27985470a7a039c2a486b1271203ec09e81ae845322e4109421d8c3e173c1b586be84373bac77b8ec104fa34b20fac00d070506f607088ae835722bc07280dd1a6504f660b8436822f00b4a0e4113a08622bc1988ed881f750d41a8902681cf039c2a492810e4e1ac434593f506b9039e39380e709e246fa073c7a30f4a1c9c2e2800d0a921e0435881ab237e1a2c1fb92610bce4eb418c80751c723fe206bc41d05a5029630b861d0c1e2f5200fc01f045d0266017819e8103137426c948680df1ac431e826f06223bda036c14f02b639ca006c5a30a92004400692e702e6) (ReplayFast.packedGroup 6 0x240e5988b210ade2c3a450c24b10130d2431f40038d0a000a3d0c20d04950f0e192922084c3373c6e083c31b8d06a630182610c0606a2260c71d0e824534404422792060a6c450822705362284852828101761e8410b83c9098224361fc847a8f43405c14d88a1214a0a0405d8785281e04ac260847b07f213c4276844d0b6e16f43d087410f79064618e81912005240e14d80bb130648da47fd017174d23ee00882ce91d7132c87c465f919a15ec54b4005800a0aec32f817f0b120cea32fc71d0a8a469a15dcea1057618e431d87bb079223aa15dc8fb0f76131432f90af057615240d3927891f71eec475c4c52a05234e21f808d0516536a126c57b0499158ea43856303591e4e0299162882750e402b84128ddf234c5c786ef074a0ea44758b468ddf23345c686ef24ce2c2a377c8cd171a23543db8b8b0f722e244698b8f06da1bbc5c38793072e2d1a475cfe515ad2356466877f1719234e46692af1719233646689b1073a227458548cd87322d1a457c73f0e3a135c2704593915e164c55948c9873e3ffa42cc737228615e42678f5490a31c4c1b6885881bf0ad406f92ff1a8914862908cd315d61854576452195d22144573429d853a148245dc15301fa49020fac70f232506ee0fa81ba91730e7c83448618cfa21840308b0c913f15e453d4593913e164a457c89f153a15fc2bc8aa4913f15f42bf8baa91173ea478481c31cf5219e314873d0575219633f86310da1104648e84110069218e1ce8b0c90c319f433c8b908cd71cbc33544e387320e745814079816601e220ac6a723664b3420a94f909c624720a1c59108a2050a375c29323da1bac02243cf85da18341e7483995c60bb45e647d589ae47ba001c00310c11eb600187ac8bcf000c2f340fb800603ea277c00309dd1f06001935e8467000c119409d800602723d1c00312051476001851c8a2f000c28b45d1800617423b3c00310710aa600182a88e47000c92542d580060b52386c00326951c1e00193a68def000c4c946f58006257a36bc00327591b1e00191e489db000c27646bf80061f02087c003021d0cd600183348cd3000c9aa466380061b1a28fc0030a3d197600191fc8be7000c3b345cf80064b2a2e4c00324c1171e0019010813f000c04f45c5800641222e1c00320e11386001870c8963000c5574145828a1382204c3df08110d7e1af84b08b272f3c2bd8bbc803f4fa400f45598d2e182c96745018e620dbc309875480171a1414d800a89632f0c2bd8bd283eb1e6c8f9920b03e9127e5508579154d06ee0dd879a892b0bb41ed44318e62183439185f288471e8c1acc73106b10f664ff93de86bf15f45d743598d22525a19cd26b04150c46001850083eb1cdc56e41bb8e5e1cdc54f412380060d62090c39f0375046e2bc85ce81af1bdc24b40b981a602e202cc6fd06bd00f62b7906f11761b7422186e511d61562005c7850b85000e0018123034e475a001c03d0236000c25d800b07d2197486085ad0b4219a4383800b0b8a172437a853d299201642348c110242127a02cc86501ae517a01ec11b000616b468140038236171c2e483d9007a000c00583e903ea046c33186690cba01646498c8b08be035c36885a30929035e43285c70b8a035c5cc8cd3173d01669768059007a000c005811b0b46222c331865d0da2002c1f48ce103ea21942e285c71a1233dc06b8865001617142e3845f09622e645cf887119a6212c9418cec807b000c005811b10ca00f433186690b8a19742e383390c7a10fc36b88630d624d04a7885a304c609fc1888c8b18fa108c258804d10e21f5435f843109290c4608d85c70b920c441ecc53d15990c46432811b087e53c413f82630b8e171431e833926821ac44318003001600f44338a250b26117c258887110961f541f5815b07be3302001c11b0b8e17246478cf100b20f64680889f19fe4bb456684310a0631640a781c30426053c005842300b221942e285c71036000c42f8311095d227e2d18d0287b321942e285c7067210fc65c934107b23312258c45f0961225607c843b1299222e22f8cf691130a0c15c48678016106c2118ce490cb152408d486380b2322c0728c7e88ef1abc48c41bd88ee06f235fc6bf1902054462346bf829e056c62744eba51e49c49e544e989d653320e8c91509f5071635f89ae837707440e281bb1b25072e07382b701d2419412041b989d206e46cb81cb1c8d06e60dc81b71aed0d9e1b38360851b0a3477b486180560084014829d12bd13f637884fc90b31cbc95f87568d9309ac36448578d360b3240cc53721d212ba270c52700ae1382001c04b102a20643fd80030fa919c680a867090a3183430a8ae48ce30a6c34680e701d219c2427c4d909f5208e59a82ce9043416496390aa800f19fc0034809927e455c878808c8c6b18d41fd871a8b9f133c2e747ed899e222a3f4c5c10d32011223ac71d0ee1104e3a594392662104c23a47d38a9216da3d6c71d122a4b2a3d2c70f16861c5c5f944078b82101a3d1d19b28891e46037940889fb1bf427e466b85da19dc30683648c5718ac335476f896616ea05ad005235608e405a476b84724e523a1c72f28f902d634780b48e474ff4a0647218262486a1b3d40106cd1c7e21494028287050c3b74709860a0e2222cc74b08b2050a335c40f2871195606c94028637))) (q (q (ReplayFast.packedGroup 6 0x5dc00a8f71002639bc9148db1086606b2018c0151ee214f4018404d80f6125a018c0151ee216947bc85af1ede004c7378f7700a632fc61c8ea70aaa00c470480ff009a4b44017810d032e019c0ea812306921cac7ae8137064e01a658d857f1655019e0098e6f021a32fc0338a7d0e561c8c3d34067873a1dfc553404d836a07a46d882b5012a15ac06240318026019c7374015802639bc00a8e0900620134033c21527d101360098e6f002a382401885310a0601342da80670a6e106421589531ef60a140d382b680cf004c7378cbf03423ddc7538f790aaa0584082887d10fe20cc2b885730f0e019c82281a71a8a11a47b384ed0a2e0d4c18a81d50ad9019e41488070a063ddc2aa80131cde06d40f581850b020e947b1404d802639bc00a8e09006206847538f77053e16a42818f6f084e069c29b8d4510fe11941569396806314c477385b90b7a0274488890f07ca3b9c0098e6f0a6216e400a8e0902c204149f4932b03fe07f47538f631b62030c1638f47069a01fa00ac531002639bc0348165002a3b9c2dc85bd013a24444879315220a03fc056401580d214c40098e6f00a601347bc85b5124a3dec21580310a064c8c29b8ea7110a21fc1a481e3105a1fc41a68f631e8e09ac08c801504924a5c16180ed1b6100c67bd842b01ee3ddc0098e6f18723a9c93780ff0aaa4c8c3f78507100e3dac2178031036a07a40c180951b6100c60b292d100620d3c088404d802639bc0348039197e16a40f6851d1ede109c06d8ea724de03fc99187ef0fe2140c3ed834925a200bc1a68f47009a019c3eb8cef04ca3dec3ae8f3680cf3d1c65f806701be0ad416183310922201412785d11e6e089413740699eba01a4193811e822b135c21a40db802639bc2c48c3880d314c43f8881700d23b9c2dc8911039d01a67ae80db1a8a1fe443a93b51ef61fd441280131cde058c0778069087a04b2034c069002639bc7ae87f910ea4ed47bd87f510be00e42988cbf1ede16d421381ed0a6e140c61c92d11d4e00c408a805b217a07144b483570bbe0d6c2e241159eee12447b584a9009e270c367845b1ece4cec4b440699eba036c6a280ef002639bc0b18f770ff221d49da8f7b0fea20943f787db022a14c403485370a0630e475381271ede16d415a849103da4bfc7b592d10586270c017865b1ece4ee43308f37100a3d1a093c0ef002639bc0b1843d12a6221c1428f4707863cda06dc7f910ea4ed43f888170fea2094093819b00d2036c06985371dce36c42d484871ef2141c7b5419b9ef6004c73781cf03363b9a0e7c09d0425066e21e816301ee04b64a98887050a3d1c79b83292441049e3fc88750fea1f8c2988f77002639bc7b785bd0b6a109c23281630a6e1754056c50310e5004e0098127025a3ddc0e78f71033638247b784271d4e069c6a282ad0126119488080ac839f066c7048f77025a3a9c08081271ede16947bc81cf0aaa12240d38d44833704b47538f77029a04040938f6f02321fbc883819b1ee216d421393210a163dac2488db1056a4ce20cdc14d025a3a9c08081190ff2210c0938f6f02e216947bc81cf0aaa4c6443584890a06143422d845f1a8a3dac7b380ef085a0d74359412d8342382407e814d024e068c6a28f6f1eee086c08c41278b523de42d78f710a1204b40cd8e0911760764093419b825a121c2d48f790b5e3dc428481531eee36c40d08ea70aaa533a096c5a91ef216bc7b88f6b083e278470481a10b523de42d78f711ed6107c4f08e09033614240968ea68337073c0d08ea680273b9c04e801305a616847b88485078e3dac704850b1175004e773809d1eee3de42dc85bb0026123c6d885151ece0b7470481a51a8a214c234819b102d0b760a7809d24ba1fbc3fd82dd115914562478db105ba13c428a8e090fde1fec48242dd8a1a0b7228ac4f1273a3822247c14f013a0cfc40a9107091e4d8c6a2448f81aa06949b68e0885a73b9c0a7809d1eee3dbc2dd8fe7102a205c3fd87df05a63a9c2478db1271e35140d293051c11123e451809d029e3ddc7f3881b10be038c25484651a8a06949ae8e0885a73b9c7b780e32649004e7bb8ee71d4e16847bc8555002614641698f6b024f121c6d840138202053c06a8db1090e3dac28687ff0026049a244c2ad012611943ee80ac878f0f1c6a281a51d4e12147b5841f084b142c4a143e58a0644121e3c15d013a036c1098815220e12241f242dd890e3daa0fcc1f9101239ba0fcc2dd034a13c46a28f67078e205c429863f03f23de21e3cf7708d21f7c9a4938d084a36c44838f7a85bb382404e930284fb3dc404e81ef1b62035488241c380664ee204ec09d1a8a1e840da820d11421fcc73781c31ef212247b788a30a2a012c13e84f305ba05ac7bb846511b2098c2478f7b249a220c097837f07761d3c1e38f7085bb0b747bb448f84d60d1c7a342dd914239bc70480fd013a351410687f303863de42448f6f279a086e3fa87e3079902764508e6f03863de410687f304fa06d465f931725fe123c16e8f470436099404e8f3684372284737820d04361fcc0d28e0901fa070c7bc84891ede228c28a804b2935228e20e88a29223038c06a8f6f091236c2450c20d1141243e20f84851ed5145607184891edd13ce65f815d02b6053c0aa8f711eba39bc70493e9069e0d14279851509c1) (ReplayFast.packedGroup 6 0x38a08cd17913b104463dd87b901ba290452285850b123a843878a0713d254044e0410982121edc0888a3f148a00441ce896a8223015c02a8110822b015c02a8a4b02231a9c8ed410988f2015c02a8109021b1a9c91341098aee015c0288a3f1482163c3028a4b0e5e52544798897021242a4522410982121c94a84896a82131ee451f86150b3e287a076c9d922f22862071c05700a6292c4fe84d70e9103861b681b881bf14f43c940dd80ae015434e922681b7015c028805307e1019e358807100ea0b0c1768066819f49e48e484f90a4a1c9c0bf40c38b6a16e40d08114816347dc847827f0f26050443b8414815f1ed4056c215297d027692a85e6812b1b4c4c240838da62d1200fc01f035901ae4df8b1680cb25fc1cc894e80bf3c0c0d18d4e80b7017c582906712f2017c5828227162a019402d806a80cb2d0c02f946d1609016e02f8b0500ca2c9c541857d20de016a035d017168101962c2805f201e2c1202fd017219901762a582fa80b72a0c8f990cb157e0a8459b404d84e609dc35b403b9e1208bc7574039a11e47dc0418886806f110c08d40318e3a153434484f90a762ff434040258de211fa00ac0311b4e00940d38d6d00a6361400a831f103a1fd442a80571b8601546d5802700ee26846d4823f01760ffc13085af09f100560188da7004a068c0d38d6d002a36e402a8dab00a636144d08da922aa1dfc01b90fb1fea0d0c80140378062369c01281a70346373c6b680551b56014c6c289a11b5245543bf80bb073a25fc4aa856f12c61c9c9a885a5109d00960188da700ae370c68980250342364c6e78667006e370420d83df08d20fac42587e1015d00de012812f00a636140188da7004a06846c98101002a36e402b8dc300e601d404a84f11b96142c02f40259a26015c6e180551b56014c6c280251ada26846d48037007245549dc878f1ba617c4a1e896b073a291201cc0531b0a01546d58d6d134236a4038802700ea01dc614831f103a1fd43f1803907fe47c4008845b0162180c06e847300260aa4361830114ae0e6416c9047133900e66b680531b0a01546d589a11b5200546dc832f23c100de0298d8500aa36ac4d080311b4e00dc18f8038806f014c6c280551b5626846d4803722a900e602b8dc31b82106c0298d85029a344c00a881d0fde1fd43fc885b0fc6215443a81a90b5e372c28584eb0a7210242e983ee806f37040298d85029a03f402b8dc30b9a264408c4031841a00e40188da90076344c13d81b3006e45542e680531b0a053c02b8dc300aa36ac02d804d1b8217842788dd31b9609ac28594d4809b015c6e18095006e016c1ef83ef10621f4402683ec807700c46d482af07ae004a018c0531b0a01546d580311b8200ec02e89a11ad9017602b8dc300a636140d2809509e2364c2128dca807700c46e080551b56099401d80531b0a053c02b8dc300b609ec4d08d6d012a13c402e8dca806301546d5826500a636140a780571b86016c20d80311a2609ec46c804d88d2373a018c0551b56099410680531b0a01346b681a5045200c40328dc680630834029804d1ada06941148d9300ae370c20d80551b56099401d8d85029e01d402d8031100620044168827217a201492280e10586374c00986cd20b5013602a8dab00a626846c2403980aa36ac0298d85025e35b401c827b01c2004c15789a11b5100e618f80531b0a04bc6b6881d0fea1fc401c814f041a00546dc80571b8601546d5805b0d92374c0268da9065e01ac3e882670026024e15781b280d7015c6e1807300ea30a420d841d083e37046e38dcb0bc249642e4404d863e014c6c2812f1ada20743fa882500aa48846d5401580a636140358015012601346b640958836107c6e084f11b95024e097801500d6014c02b895b0e9a135c29e852a802b0c946d48015055e01ee1e98012802b00541938d6c802b344c03580531b0a054402b8dc31b9e0f546d381a11b2600540808dd102761ff43ef83cd0b52371a035c0531b0a015c6e1850d1ba2142c6e580551b5609a40a8805b00d6371c20e85a51b9e369c1fe860f1ada13c40678dc080d7014c6c280571b8614346e8850b0b42372a033c3010025013687a83bc8063053c916401581261ffa009c0131cde00540a5804d1ee205740ac8ee71c12041413680131cde00540268f7102ba3b9c0af8f5d02b23824082834900623a9c0a58cbf00ce16a40f693990a3a3dbc7b584f5034e3d9c4de8d4480cf013400a8f710062057477381d5042a00c400a804d1ee2057c7ae80131cde52cc1a2838f0efe15b2026c015009a3b9c0ad8f5d002639bc0aa8e09197e1c32026c2150b4a013429e803103aa3ddc7538f790aaa00540a580131cde0524086856700cd013600a80131cde14f49f483491c12055c7ae4031802a004c737803100d63b9c0d08e0902b23dc40f9851b0b5e0132035c0310a06004c737801500d613cc29e827c8063004c7378109002a052c61c932b02923b9c2dc85bb02b607e47ae4015802639bc00a8f7100623b9c03d8ea703e616ec04a81f103f201fa04ac0131cde00547b8807b1d4e059c29e920080f700c4773809d002a3dc403d85a11ef202546d880ad1dce004c73781fb0c7d02b600a8f71002639bc0188177035a14f49f4409581aa1f9c19f407b80623b9c04e8f6f1fce205488380e30b76)) (q (ReplayFast.packedGroup 6 0x5dc9fc839f001e0e5c4b1926707322852007c02300a2014c00a8f2d1d1e03540a78213001e2052011c021000e015c02985ad0a4e011c011839724ce256a023c7372375008e1cc89f68043001c039807100a2014c03a8077008e00842d385b300ce008c0e38935040606344d58399023d019e2598006804700844ec9021143215bc08f402180ae01442cb804701b6001c2d385b30f5e0084355946e8043008c010805100a6067c0e98917073224c2023c137008d01960328067072e26a2033c39d00c9011e00384bb01c2049c52e402780ae014c30b4007808e001c08c8067004e049c0238119000e009c9e7806701ba0446008839d12a9037602380070232019c013847901ba15dc01e80ed873a038a033c02700ce03843bf894700ae014423c80dd2776162450a844113ee052408d40e18efe29ba06ec58508f1009e06e8a5700ae014401340dd94ba11e42c88589124e27b4471814b11e1036e3a383b90221009e30290d2800f011c01380db01ba0454076807300e2015c028805300ea01dca6684530462001c82985fb143224d42b783d0800f014402b94cd0462114c0708007135624dc34d83b3122e0ba426f8988800f014402b94cd046211e42bb807300e201d403b812d074a001c49a8a6905d245e44fe411581ba009c08a805700a23a84a6689d904620ea449c4115804e011c076c7472265001e0288057299a08c44a5845314323a844ec867d0cde110423c85770d421ddc2948007022a03b451b86990e2a18844fe8739099e4514447888d0cb2233c1498303071a26aa06ec027008e3e7c06e8e1700ae3e6c20e8051002a0364358815710e212ba0abc05326e239ea06ec027008e3e7c02b8f9b083a014400a80d900a639ec358815701ba3e542788fa10a16054c40c415781b212ac436886f220e1f7c99c938d1d5e06946a840dd88be3e9206dc027008e0b9c0288057299a08c406d805100ae533411880d7002a3e7c06c80571f3601547a580531cf6251c03a80dd1122291412380171f421da41dd919523820c3427891e081b7251c1d483a701b629ba09dc94b074a24da096c3b1075a252a076c5bf0b82287a013c05700a2009c2bb849681b751e44984027804e011c23c80db025a163c076412d808e009c06d805100ae533422980d71d4218bc08c89d9143228dc310871522d627f208cc58f08f1036e23c82e70b1e29ba013c04700a20e7c02b802708f25334220845305ce036c5318a15241623c484285910b1224c44fb92d502ee04ea06dc39f1d42014402b94cd08a61a84096805100ae53342298ea1073e482c38780d70c0e1cbc47988970eaa055c4da88f1210a110435084790f2a1ac42c880db25aa05dc08c415786d241bc1b6839912c653a44c7412d941e272c83790cb0f361cb439d40279d42015c294839f008e009c028807701ae533431784410cde114c1ff82e70c4204b42a481518bd21182096c9d3138226d44dd88d521961c5433c84cf11e2101c336908506060e1496a9209130d046617b8fef0789044618a910c8213400448b40e38022258a070ca19131e0ebc49e404788f2038c0848119008e044407082cf0f72298a070c047022211e40718109023215dc86588f1210a23cc44b85ab00e6015c028805300ea16142c885890c0a04b452b8a15126227dca6684410cde4b540bb817d135251641bf80e112fd04b639287b912e20db4895859f144d044603a80e30bde11e4084811900ee1ac432280470aee432c47a88ab11e61cd43bc85ab00e6015c02885850b221624302812d141e27c44948a63099e1c9402d837f0b3e28ac3398609091a1c641908110825b11e42c485910b0a01d407185ef0212046403b86b10c8a011c2bb90cb11ea226c45986970b56168ca52944b0c1a04b4a0686a90c9619dc339815113ee167c4f14151883a014c0a880d9095221bc419857523423cac74681bf124504b602b805500a20bac23b812d02a20b1480b894682a301440298d830a163722096c2ed1275011e23c80e3021204643c3879516e611e407181090aee432c02380db8aee16142c489ed13ba3a8483789b0808f11e40718109023215dc8658697008e137c2c28a0f02a20e644c7404788f21614023844100ae0144a66812c808f11e40718109023215dc86588f1210a23cc3bc85ab00ae01440ab815b279e271c4e594cd0e1e19bc4da88fd008e014402984cf25aa05dc06d817b02fa05e410e8403094e21c44c3819d0f860c1ca2c895482b7249c750891a82af015c02890d082a30544030830f074628020a8c39d12c504662bb90cb11e21edc3dd811914ae052e84285770b0a162450589ed228a04b69e789c6823317bc3a780010aee432c478908511ea226c45986970b82011c08c8585142a04b445488bd0b2216249e7893113ee274c26784030cee01142218561280a087c04b817d02f21f1a096c577219623c42c28a15210a04b44e984430c4227dc96a814982ee1644498813b82fa3fbc4d4412d8c124ac451841198aee0e742c2801112c600f49e78954821311e408481190f661edc52e8a6f024f0044651411988f204642c7811fa02e29ba08cc4790b1e1e1c23c81090f7904460288053051904263dc87b50f7629bc076ca690aee16142c48ea1143204644fe40e388f2168c2bb81090f721ed43dd811114d229bc2c28ea101da) (ReplayFast.packedGroup 6 0x1dea0f9c79503e502c62c480b080630214018426182b214da0a1c0ed0285094e34883ce84670ea4335413b817604ea118c4930465060639382308117022c0c0409984f20262127c71111c909261d58436848f1e1433841eb853207aa0ffc78503fd08fe0b58632846703ac1194235832a0072118c3fb029a5232011c68f004617dc8d8422f9f023e843a88faa83031c9c1fd93750bd502660c0834104460fec31280988453162c3a2909a819f135c06742278a6213e2079c0f30029014e1448052844b1cfc9e9421b8a8a16da109c691258108263398626812b1a142a585470b5a04b436a4083812a020a101c445088e1efa04bc57b2851006604b801884031624a5441ff89ba0c7427041f988921d9a0f9c1f100d229f20f8c57d113d07b6a43810f0359078e27d86b909f1038e38b870f11f6016a057c5470029017e0f881ed158e078c0f98acf27922b4c38780e315aa1ed434f807500be2b140fc8ac929d602bc53841f9825e1cac2c392a50a8e044a02fc12f0d0a1cac262915125a602eca07844f0212017c0af40e383c607cc56793c915a61c3c0f881ed158e07e45388599159254040718ac483f3078c0f98acf27922b4c38781f10e5607b456387330afe46bc47a88f31156225c03a812f159619e48bb8ac522f22b2495285310a8e152c3ab8113025a0f4c2d1801283e700440f8c1f115aa2ae4957839d15a507c60f89021159107c60f98ad30d1a07cc56990d3279207c20f9c1ed158e15e40f18ab90e2645ac0f941f183da2b1c2bc81e30f2a2ae41b687130e9e2b3c3de8b750c2a167c56541ed83f2078c0f88acf03da2e8c30685030c0e510a0f6c1e303e22b3c3878ad50b16135c29e91ef080207b40fec42303f7537c10541f189ae078c8588ad50e5e07c48048215159229c42be93f120de07ce9e78ac483e3162425d908c83db078c1b685f31571078e0fc81e3042a2b440f88ac70a8a078c2c881ed0b7107c656884c715aa078c2c882150b322b242bc8549279e16e456287bb007a2b3a0f1cad1098e0f1456a81e314e207c4563857f03e6405c5698fa903db1eec567839d03d907ce2c281f283f3405c56941f394e2131c56a81f1158e15fc56493cf158a175c569906f11c507c62c484c7078a2b540f18a7103e21e0c668857d159107c62638ad503c61c7426b853f06760a54a54840106221204105412389ae048a0f6c0111571048e38e8123052907ae129823483d3082c389944483c704e421b40c98d5e032202fc299282500b601680290166017a0ecc6a5286a3f4c913408f811e016a0eac5890a49074e35882ed0a410746a1281ae838f071c1b141cf84aa12b20e3d03703020afa0e2c30d0e564fa49b987c0837f025c1498291003106a610790db07b5010634e84c90081067e25f8067294503860708184833b151c0cdc54b0029065e1fb801c800f001c4694031800e00c205ac0070169061600382268307001c260417b800e0a720a1c0070285059e003841082cb001c432400b800e002a0b1c0071129057e00381d082b7001c3d640cd800e03320abc0070729053600386308297001ca4e4149800e148a09dc00707e904b6003844c8157001c0554127800e0f2208fc00710ed04660038bfc822b001c3434111800e2272084c0070d5903f600385ca8037001c00d40ed800e0822071c00713490386003899a81bf001c3d840dd800e263206dc00712e9034e003896e818b001c37a4091800e0c62046c00708ad01de003872880eb001c4be4073800e065a038c00712b1019e003894c80cb001c997405f800e252202bc0071281015600382a680a7001c85f4051800e24fa023c007126500d600388a6804f001c48e4023800e112a010c007122900760038034802b001c046400f8d260b92003c0070976003c80b80150732295a00ad017001e0e040088064801f405c00780151fde019200ad3dd00222672007d017002a003c00e80070966008401180df00a9008e2b780df1199008606f89f6803b003c0bb8021000e00740cc84bb0966008c50a8a57006e274a011c02301da282a011c56f0222271a00ec0152042008439b8177000e01cc038807500ee007410a93f9073e12ec25980230af2133c3cd88f1210a158422189d30732261a011c98f14160e5c07140158b2216140078023000e169c039807100ea01dc00e8ffd00ce162425d801513ba27dc2b788cc802b014c00385a70b52014400a86bd0b4201c402b80751e4e06fc1eb8e6f076a0c02011c0070b4e01cc038807500ee011c00e89231ffa24c42b784b31235003e003800f0b42169c011805f004e162448f405f8b22003a011c00f000e16a4007800700a2014c2d38646801f0144029800f038e003c010800700ae014c2d785270b66008c7ef857d00ab40844ee402380ae014c2bf8e8b1f86142c7ec400f800e015c029800f041a0684011805503ce16bc29385b3004e247a02ac05700a2014c02f8e131f4639e47cb8dbb0122034c07e814d0a1a1fac06240238042036c0c6839f0f2a015c02a83a9040204ea007c021001e008c06dc39f074a0422011c00f0046248c023c199122e0e64498868d072e1c944894023801e05dc01180df123d008e010800710821a4c25d8926801f05dc010800700ae014c9fc818f031a0e7c007878d131e149c4c488410d2612ec4ce400f831e)))) (q (q (q (ReplayFast.packedGroup 6 0x54e0a98537222a207212dc25b0bc509260ca900281d30924074427f8e6a09fa154c20b29be2d7a153c5c10d2e011214ec6070c160ce2149c3a70929084e3988212851b3f7c7ea845f1f690a161d283a900bd09c619e94171f09084e306821284db06d42bf857d051909a610a884884b30ce402f424d80ee1ef2114d017156904de03b813683e70ec40be87088187162406184b32971076e04b901d28b9072653e83ab20ee1e640f994df1645034e01080d302560494057c727003a00841fb84f725ba02ba0e0c1c903823cc20e4c1db0392395a023c047062507f609784f883f7436420b41cb860a1c4c46740e3831650ba058c69505dd01dea3687b50f5e1ecc2c780770162038c0e58b81002214f43ea8b0708021c4c1b681fc839751b42c780b10f661ebc3da807701c619d4a11805f05da004429e87d508020e7402d843103f5038e3c08b7d0a2e138a058c0770f6a1ebc3c080b10732145c1cb8b3e81630e640e587af00ee02c43398677072e2cc48c08b1681631ecc3d7946d06e2163c03b80e303964084123824d072e0bb402d940d045214f4058424d8d2a0a4c1d0874711862304458889710760e5c02d8a85118a135c114853d0dc22134058c0b11671072e03b87810a2d038e3c085172846093203bc58f28460dc43da87af0f66038c03b81cb049b0e5c1cc8ac0839709341cb83990d2a2a1458e9021165209649e781cb162d09663398677166245fc58b424d859e09641cc8ab1167e40845dd83050e262f34399824c84b30e64578407780ee0e640714077802217cc18680e30b1e508c1b8874728da1ed43d787b30f022eec26c86ab285a4f3c5d282590cf609b403b8bda84b32bc455885f309b22f34355812f05260c343a387810886025c44791df04da53b43f4834700ee07645f241cb888609a2071c37128da1ed43d787b3039600445468b7d16b6038c8108b6529d609620e5d46d0b1e0dc43da87af0f66072c2718b7c84b34f3c5a741cb83962e041ce805a8397508c02f8747285a0a14810829d04e21ccc2bd82a903964f3c15341cb8d2a0bb4389836d073a072c5b7917f16a619dc96086070c1a082c92f834704b203dc7ad42a9a846017c3a3942d20420a742bd87330d2a0bb41e082a70e260db41ce8b530cee4b04303860d0416497ca1c8357068e09642078db5024e3bd2153cb0715f2038c8b5429d96ce0e7457e428586fa2a3a138cb5f073a2bea068c3cd08ca03443f2424796520e5c5b3423f86da2ca211ac6b124d9079e16a81c483af0dcc1ba8014839718540eb4143828642b2090ce1706563cf201dc1210075070e09693ec8293135c2e341298b821a5c39a854f0cb1043e3dd81490ee5042e0e1933a81ef449497782d70d0a1c1a074c13914ea2a42073c2df262e0b8204ec3571ffd023e14d8fed034602742a4808e813b0a6c96482b7013a4d0c1c9810b034203dc13880e901ce0e0c27c410b81ee16da04ec0f70b6e02749ee81a129cd027614d94890216023c15b827101ce4b241a0810f050a1d6404e829d03420152087d2a128aa0c4c0d08392821716d407bc08f021e042c07b85b30ee503de08580f70bea05bc25b80148217043c047878502525154457808f021e04a414d82b7259251541c9818d03ce042a094c08f0bea0dec08f410f856e0a6ca44808f25920a1421e86410e7a043c2dc809d0e160e4c0c6808f056e0a1408785b90eca072ca738129023d072e3c2808f25920adc142843d05365224320873d021e16e43af809d0e161d94073834103960dac1b1851f03cf4fa40d9409d850a1e1435f809c821f10f41428126811f08fc0f394e70536023c37f839328da522412387bd021d088e0f1865f1729079e15b92c906820a6c047948901ce088c0f3828524a23f4c46584fc83cf51b414d9489048e1ef4009808f0dfe0e4c1c6823f2592092c15383d303ce3e447f2874d0e96074c8108592844751b414d9489048e1ef411f808f0dfe0e4c087c1a10495023e11f946d056e0a6ca44824701ce4b24047810f068217fc31e82a8821f08fca74408f8536522407392c9056e1e14303808f0bfe17f41a082230e564f7435f810f07ce08d2047c23f0536522496482ad29d2023a156c24705365224964839d0f210aa63de82a6847f0a6c96482b726860e342fa8785069608fc0b782a906fd08fe11f81b28553045419a408f811e208a153c2d100250a763b1862d09f10a661af849f156d078e377857f0af22a4a0a4c7bb0576052414c87610c5e078a14cc7bb053205263dd829d02d61eec0a48901034e006c861948882931c740b587bb01ea052214fc685057d0a6629d831282931d040a44145853205144844299853215243dd829d8b7a132c264805082bb057487642998a921eec5a6917d24f218ec14c812b00e10a6614e87bb22fa18e414c9502853b15243dd8b4d24f245f4366950301ea05a400d4299824e18ec36d41458c7218ec0934029805200bc3a68144851b2a6480b828c814f18ac0538126851b0d7c5d88399073a2d5c08881f284ff18241b240df81be016a13ec37f218a222213dcf011c92142c77e4279842a16342dc42778f6a42da139d1cf25a909be1449219024e02ec21c913c84db1cac09794ed05620abc37b81b084d3025c4478893219e1baa133c685228d027e350809e804702ec01142658efa) (ReplayFast.packedGroup 6 0xc1ce871d00aa2c648338a7907563f942e784b11fde13340bb810880ab0e7400280f300aa000c3c4856f20ce0514592895d12c20c5c2a4871d0e9e1e1453e83ab1fca0c543a085cf096207247f78abd049213b40d28021163601a447a88f702ee0bb416087371136204402c800f06ca2c8405884650946117c30c90eb1aa90156079814500061c74321854924f213ec85381ff099a015c02a838d032a06341cf80ab82ee0e74002878900061e147f281090ade0c5c5928b1b157a0bb439b83650c0e104c0558b2304fe2c82084cb0d163225443778abb14f2078c58992310e6e52c434d82ed023623d44798845001e0d9432b883510f606a421488d7059a09ac02440f38fb2000a046c11100050166107813303b90016a428003800a000c26c8075025e1cac3448113254a1fdc2d281b3281e02dc49684fe800700140978011026e1cac1cc800316ca1a14a5987f7061a24b432d94ed00e208dc00386890e061bf405a82c50dae00b40c5869d0d460ab402c4003811a001403a8011073252cc0018b6d16b61c54a8093cf044d000e00287f7025e1cac001868909f6001c09680710b5e16b4125823b01e5000e00287030005001e3428075025e1cac09691b5263a00b405a815f2992042405b84ff000e08ec8c44109836606c410a8116811b0014008813707322dfc0469021067615bc11380bb25b6131489e931d07f204b2046c137073200140088b7f101a2e0ca598b610e6601d45b887150cf246e447488e11156428c8bb822702120cec9528531011a07d2084d4b316c2110c23894eb02ee09a454840ed8b5a1dc2020c69d0d0a1cf431487bb021e01040cf876c811b1a143c186070c16082c34e89570e9644c427284e70bfa09740bd808d2075037e3c187f703cd000e00180b5825e136c26e83d9004100f61bb91de800b001409b86d2800b00142718399016a017c34a839d07da4f3c113856f088600f48d085770afa2bec53b821501be128410d94df00b6094c10540df85da1a5433a86bb10ba22fc36e94fc816b0e641ce83ed279e089c2b78443000a138c23e80830d2600f48d0857d15f603b453b400581be020c1cc839d07da02d402d800505762bec113857920de432c433820a816b037c0418399073a0fb4387872f021229dc2be93f111ea23cc83788ab112e2be405a90f30cf245da084c399073a04249e78af88213085406f80830e1e0e641ce83ed2a022bec25d85912119037e1cc839d07da40841b890b115f6037c53b810929d6089a084c0770d3e1a1405d84c504ee454422781d1021209ba06fc2dd0e1e037a1fec4bb06350fd614d868b054641749eb43c38dd21b9445b43858022016c358839d0785002e0058b5d07320e12005d0671fca51b45e08a9f07ea002ca288bad070a01849ee80e1176605dc8e386ee80172b74a368bc10d362a7c1fa8385290a2eb40c286ef0cfa15bc01e82cf0f9e002a1fad48504d90fc61f88fdd1f563a4c2058ebc87e33f248188fdc84270bb410943eda0422bf216ec7170e2a2bfa113d021026e2d5416e8b4907da2d441f886ef16f21e241fa8a89026e2d5416e83ed16a21c3c39789bf27e20c3409788f511e6477ca7691e11156225c1b4822d169617643ab83e9044d0fd616e8215137e1cac18687f7025e212408e94ed23c206cc0c58237016e008427f43f185ba52cc4df43ed87da05145a743ef937e0b721f6c2dd002226fa19dc321062e0e645b44317862e04445954317873a0c820e1c19502b5051e2ce814682d312ec2de4009834e04bc0d084f10b4a05a410a93510a8e3fbc2d7847b0b6216941e783170b5e11ec2d88009038611844df82ee83871a7c0e14317810609b42308ebb137e0f22111c22305310ade2a4871d0b1a469c19d842d054605fa079d061056e4614a4c94a3087a03ca024c0490ca900be0398317046e49a4a768f290ad100ae015802f07b10aa680b82a88737405c1cd4247a02e091a11fd017047d01ae80b806a8533405c14c4083a02e020a1f5d01712050f9e80b883887cb405c24f43dfa02e1e921afd01706bd0f7680b879087a3405c54543cfa02e15b21e6d01707b90e2e80b838a80db405c036406fa02e01ba1e4d01725790f1e80b8b9c8787405c8b843c1a02e45621ded01722c90ee680b892e876b405c495424da02e09321d9d01712890ebe80b8a50875b405c5f043a7a02e27421d1d01715c50e8680b8ac0872b405c56f4393a02e29ca1c2d017177d0e0e80b8b808703405c5af437da02e2c1a1bdd017134d0dd680b89a286e7405c5e8436ba02e2a9a1b3d01716cd0d8e80b8bc886bb405c59f435ba02e2ada1abd017151d0d4e80b8aac869f405c5794349a02e2fca1a2d01715610cfe80b8bb6867b405c5c24339a02e2faa19ad01717750cc680b8bda865f405c578432ba02e2ea2194d01717e10c9680b8b7c8643405c5e9431da02e2f3218cd01717c90c4680b8a54861f405c5a24307a02e2a12180d01716390bee80b8b2885ef405c59c42efa02e2e92174d01715b50b9e80b8a9485cb405c5c942dfa02e2c5a16ed01716a50b6680b89cc85af405c5e342d5a02e2aaa169d01716610b4680b8bb4858f405c5b740d99b7e03647cf42c58dbe008202cc30d0e560f14074940106ce335402c8722857f0c5ca2741eb862e07aa15ac0770b350ab636086c50dad)) (q (ReplayFast.packedGroup 6 0x68470b831f042e049c2a394b308323e840fe8c39085a39ec7cd850b02a5008e01181a1200200bc8108031007d008e0048f0907aa3e0401a802f034a041c0b58d51218a044c3a08023029603e4a814023801243147d280850046453c03580fd08ca3e7a01ad2df204200fc0048f0907aa3e0401a81632a0605ca01ac5910b7100c60da81a303ca00c46a8402f9c2e00240178121064e0a0415882411f02011c01a92e70e821792023c009005e024c090402f80120bac0018cd5005e03c40d1809b05660aac78483d523ea3e04187828701a60084169804702e6016c2dc85bd2546120c331835c805f40046a881b31f4a4f3c810800305f601ac23291f5042a3e7c18783cf0b522dda004c02f00e618fc784816f001217d408f4009800601cc31f8f09005e354402580090b69012e2d48fa501a23e7a018c0b91b7d00be017872b063e18fc78480730026000c10a80ef00123e840b78cd5034e385c0d181591f4a3abca2380ff0ff2210c03d85751f5214742d48e7b1f3e012c072842708be4cdc7ca826304ea046421683f0805f01cc31f8f090012000c01881a703463abc853838f20420df4017817d042a0f3a018c0730c7e3c240b781a702420a0c032803106fd01ee2aa857280e701ec7c0402f85f60e5c7fa836680130864004854700cd002604785b1042a002409d85a50b5e05c401783bb00e603742a892e680e71b641e790210106004c0748fa904ae15f41f3839916c900be04782150432002409d85a50b6216bc0b880e701d23ea4017812711ce0a2ca4c93df04ae14f40398592805f3ea42a1843f094a00bc12b859281cf05c4047854701bb0a5c10a8219024e239c07385f4811f037410a800902760f1404794730b6216942d7806b010640841e7853d06860d2c1368d070b920a3206ec2190291023e10a82190b4a0a1c07b80dc801316943c2808f053603d403385430aa24b9c0048fe503ee064493682370562031209dd1f50f0216942d8813b050e0a0c83087a90de21bf433441498a8e075a09dc547024d048e19483a9065d01ae035839707dd044e96f81c302ad0426046835a820b0a0c19940f38e9617f2069c0b70166034a060c12f0e5651d4342829705f2015401682b90fee02d411d84fe811b02341a2946d01820d5a070c123049903060088397060d02c628b8306811b1d1c04640ab80ea0c1a046c58f216501a6034808b8b1214f426b873f03aa1034020821b06f2049a034c589052a14f426b873f03aa1c743b88313234e058404584b300d1022e2c4829509ae14f418981050e3a469c39f877103aa103410d8127051218dc09d817e80d305fc31b811e808312f4028401d8382222a002c68b00c206448c1823d01160fdc093801d032a50ba001c00302220e74002800301c202344308fe501621e548338fef02ee0c5412488b903220a6c02087850eee016c431895d14fa2af4387872f0d361d0c47a88f311e223dc459889b112e1f24408917b01e601a458d811308ba042405581dd03be134428283c3017e03043ab875305220dbc46f4113957a51a4592868500aa13bc06281eb033a07ac25d805b02ee056c0ee81490262044c78e415b8d4212ec397820d07aa16dc3aa848b0c0e53e4591922507d61c9c3b54149897605dc0ee81310a16044c2db848b1e29044e34282170342068c053827d24f2071a055c39d000a02c400190671fca1e547f78177011a010402d80e110c62af4387831511721d0c47887c922f629f447a88b311e6225c07988f7102201a458d80590492064414d8785021207740ef8131017e05242988113042e06840d192790156522414f8685018a431415f4149873a0234002800320ce29f47f28abd0162010402d831511721d0c47b88110f2a03847f7817710c61c3c47a88b311e6225c47887c922f603cc0348191049204240ef80bf1636016443d889b0e5e25743ab87530a1e0dbc30388dd082651045914113894225744b0805b0b6e16f412686b10d0a13bc35080c509163c5ca7c90e70a022c8a084c4a100b61cbc4ae8961041a0f542c187550a62181c2de8413049a2c8c3588613246903ce3a6900b07d6135ca6f85890ab22c8a046c0031fca02c43ca90671fde05dc18a88b901c20a6c02080050f0a0e74046805b0e1e1cbc0798abb14f21d0c2be88f511e623c447688b31136225c84287890226158422084ef049a2c4c084852f2971044e26684cf0dde1d348058b0f29be16242ac8b1081e71c3c33e856f080a176c84884cd0afa07c41008a7e8163000ca3680e11fde05dc088800500060c5c8338fe500820e7402d8b1907be2b0c543950d0ade1014a7588e911c2133458f88b3214614f43a6900b21fa15dc82b852521c62cec20093e280af12e4a7d405585fe2652020c00328da4a7c001818500ae01540028003073a0a6c0208b0d163229e4464857d23fe1f2c7f8907c8083000c2588057073a0104543800500060c5c2a48b1f29d61c540588b32808319f4001829b00ae0154002839d1192010453e84b100d22c6c07987370c3a2c82079c54901630a8c31a812701623f9418a83f5049208e40ad40b18f7605a2020c39d0006015c14d88c90e3a0104837814903e1010602b871d00060e743cc80b127e241b453f8041150102c637286dd1fe2101202bd067000501560798003030a03cc0a28789000a) (ReplayFast.packedGroup 6 0x1a4114872f011a0ee41da845b22fe0b5438881870f2e23d4479889b112e03ec96286150ce614d429987552996127402693c280c30b6c0348229011a063c47a88f311e2226c842806120420dac14c855b25aa134c325864f0ca6110c22382e701fe1c4416a882102e103fe084877900d208a4397835706d6133c1dc83b5119e026e18583090f8622642ba4061a90a0b6c0c7811500c20634478908506d64b5422182e70236026c0b180ff01ae231c97f8bee80c30c544798897021201a4114872f028e5424183806102e5045604681930f0a065408a8956832b063c478908505b652140c2836b0c3e0b9a0c7c10900d208a4397818f06ae0654865879706a61a6c1508392832b02340c9d4850531063e0c6810900d249d4114418d811a062e8108298830f15dc9a8829880d34084034418387c641ca08dc09b03f101a6034811a8303537c1a9417b82120e7c1d2900106ad046e1b582db021205ec1738443028a046c0088177060e3fbc1cb83568043057c0108125032e13da0bdc17b06ae4a7c0c2417b86d60b6c26781090e6e023414c83a50f3623cc0bd929f060d05ee08482db0e6e1de4182848d22fe0b520b9c20905a9014e1f1934508e900be029802e815b02b401740e18d620382060c0c1005d05c6296802e80af015c017405580aa00ba0b7c3fd005d001e003802e82db0ab4017416b8d6205b20a2c145005d043e087802e82d30a7c01740a7814e00ba04fc09f005d0596133802e806300c40174095812a00ba01cc6b10071058e236802e82c323ac017415b830600ba0acc165005d055e954802e82ab0c6c0174153a91200ba0a6c14d005d052e277802e8293528c017412d825a00ba0a3c6b1079904ee382802e826b44c4017401b803600ba098d1e9005d048e35883c682434ab401740db81b600ba089d477005d0316062802e821b52d40174107a7a200ba082d07f005d03fea0f802e81fb51d401740fba46600ba038c071005d03e69ec802e81ef4edc01740f594ce00ba043c6b1010d03c68a3802e81df450401740e98c4600ba073c6b1049903963dd802e81bf1b2c01740dd8d4600ba06bc6a1005d034634f802e818f1a7401740b98d0a00ba04dc683005d024e33f802e811f0be40174085896a00ba03ec4bb005d01ee17e802e80eb130c0174073899200ba035c6d5005d019e368802e80a712ec10b82190d420594029817f09d1014e350816500a605fc06b40658342169493c404b869e2b8457491c715b101261d881da808f0bd40e74043806a0f9201ec16b020900d63ca826c806302240c0402f800600bc0188325072e52cc1ae4031806200bc258824c806300d401782b5005e010c01e827900620b3c1a2835d065246bc1cb832506da1cbc38988f3112e1d5480594df07b9010e017854523d60d7402183970649010e258802e806b52cc0174031a0420c740178031065215f41a2803504f200f629e802e806b408418e8031065215f41a2802f028e0932018c2b5005f00bc01a831d0062063c1a24031806a0c7401883350afe1594194403580620cd42bc857b006a0ca2018c031064a00f41cb835c807b00c40179021007a0ca41b886ab0e8e1e04395830d0dee4a7c167824d0f561a2c34791df29de0cc41778369068e08b40ec85d3063100f6810831d00620c940178177066a0e941c48303060a0d7401e802f02ee00c419283a5066a408418e82cf00ce482a018c02f0062066418e4031a8da0ca40188345066a1cdc2bd802f02ee019c9f84031831a00be0178137065100be19a802f0af215fc18e8599068900be9b483350e6e0c740238043005e0efc1db832f064a413447a839706ba01949e782ef298e01d4198402f863a011c02183350e6e0d14025806b005e10047f1810d065e090c82680490fd900be1a2804b008e010c19a803111e2421496a84430092090c017810c8093110c17784410d4e0d1402587950092170c1e2404984be319436340318062481c19a402f808e0cd426787370a1e144c0998135026217bc018804b107e0ebc18882ef096601ec253887110da20ac024802f25aa1f2c47b904d0f3e0cbc1288651072208844628324805f0ebc188865704060914110832f118a00ba024c4270e6e012491a807304e6204c327915a80f73acc248821d0b563ada039c049246a077a035c31d00960cd401883190aba019e478908525aa019622193cf05dd012e0be8fef0649011e01883350e6e21e443d908511e61574826879f06320cbc327839108b24b54192817d0689010e01883350e6e011c2c88043042a04c41038fa91e0a42e4063824d0a6216dc25b805107aa3dfa023c031066a0d1402393e91fea0c940be81f318d63ab41c4835d06061cac28e9038808f0d140238ff50649011e018833502fa07cc1ae903f049a3aba021c591040900c63ca83a5006100d61b883448063048c017c391064900760048023005e00c401a81a520020074a4382af00f900760d28e17063e33540c980df1cf6512435e801d262e158c07d4035805e06cc09780228063008c0978e17036a00240178f0907aa3e0414381b301e200c403380431f4239ec45d850b0eb614247cd8dbf09223ea2018c023036a00bc784831f006239ec0f78dbf01aa061a018c155103a202c3f888171fce3e7c21d842f1f42142c7cd402f8012008c0d0890b01ea))) (q (q (ReplayFast.packedGroup 6 0x342a4801a804b0094a59872b042a006410b82192042010c05c80db02720f147d28cd5007a071404f8fa9039a019406b86f6804b02e4012801501e1009603e80b9042a006410c804302aa04e41e28fa51f423e7c66a8427013e36fc06c80250a0612bc438886f11021f7c130938f1c2e069c6a84025843202e410a815519aa027c00d821702ca431401784f90df200949f48360809b017c1cb83a080974f3c16f40438b1e01dc026403d80d6006200dc2170036043a01cc1bd027a11941eb81aa80630394006c111001900562a3854b0259003614d93c50019004e3a684d701121504095814109f2060c8e5400d8006002e006800b0e5e521414d90991fca0064009947f27e20e8a009c18500260034a42800b05360c5480187850296110400a88f3112e0a6c7ff839f062a092484c8191008600c411f82fb101e181c002841305ae48941b1403191e242144798897062a400c0bb829b1ffe0e7c124819125aa0c041b6880f0c0e001420982d1244a0cfa005d067000652141b9800d003215f402588f1210a3fbc0bb8013290a0dcc00c857d030a23fc22192d50016005629e807d0b1216dc0d080ce801b000c1a4829b002602e40c88785002a419c7ff803d001a0d1c973827d00ba00c40c2810b000a4a344b3400d862a400c01c818506560c3c1b6829b001a03e40a9824b054a069403385a709f204f41f4810b08c6001407b83ad018e236c19c400d862a400c14d8fe5030a0cac1878055017206443c28057034a0abc006854b02ea0274018c22b01890036157807b06560db409680710062151c2de800d075a13e406f846308be236c0bf94390671015e03d830f06da01540b481b3045a04ac0968071006202642a385bd075a037c2e98135067100f614d8003030a0cac7ff839f062a400c1a4830f06da1c4c00980550172068c10b8775007a05a413e807b025a211c1168071006222ac13883ad07d219ec2ec4015a0ce000ca42832106920c3c1b6818506560a6c00980b900720c547ff9003073e05dc87e88930f9a005401ec20d241e1dd200ac013000600e40c2832b290a0c8418a900302ee43f4447886911561e1414d805501723f9404f8349061e0db4389801500ae151c2a5806704fa04b4152401580aa054c0b481b300f608b4095803d002a01c46d98f891a9600c423392030bb20eb202bc185065652141908443015217741f4805708d611bc07c84a10cf616f41d680df0009019e2d1806680af061419594850642110c1f4810b08de001433d83ac807352142bb82990f0a064405c829b018a01f402a8fe503d6027c02b81272119004e048839d0122061414d9485012642647f28fff1fde00641cf8177011a1cbc1aa88f3112e004ca848607000a048a009c29b1ffe0e7c0498185290a3f9484c80191fde05dc046835511e6225c39780912a12024c7f2818500260c5412481910c0e104c303800503a5004e33b829b1ffe0e7ca428fe5213200647f78177011a0d5447a889b0e5e0c5412480e703224a8c0098365281a021c11a86070072104c1b140398c0e00dc00282d1007201ba046c373070a0d3c2be923111ea226c04640a7800a0b5a049d46d012206141a4832b0cee024c19c871328da3f94065836d0425024ea368185065619dc04883490e26064418a8fe50492032c1b6869505da537c20980630c0e1ccc9604091a90a000c02d818505be51b417d830f1fca3fbc1d08177046600dc17b94df06010016393928b00090236073869306e623fc01b867700161aec25094b880970c54834839f1fca0a6c84c81bb030a0c54834839f2416400c0bb8fe50536426400c9483201647cc025406b86be00d4111856f067501a6387871306f9010625b804080cf01a43328161017201f42de816500ce01ec21f819a80d30a6c3c2814a80c300a42928167081a07ac093401980060062026c0d124ed0066084806904521cbc026801902f641aa00cc01900c20d5c3c280b100d208a41b6806106ae23cc44b801900d208a480582d522560602030c397003252cc183404d8032042434d8697072642841a94019821201a4114872f0ef20b6c030817700321924326869b0d261a5c1c9835307220414935835705aa181c388818f11ea23cc4558897233a1d4c1f4853120420dac26781cb03fa0c1a00cc04d05ce01840bb82db011a061c9b4836b099e024c16a801908aa1144048806b072e02aa049c10900d208a4397879711e623d40bb87790b7e1c4433d88cf008a0c0c1c3806ba0060d5a00cc01901f60b6c02682e7021201a4114872f011a01840bb81870f2e4da41b5807d099e110c479889710f623d441a83b9076a1c9c049806b0802143c289853102024364053874b020a03a409d811307264cc41f482eb0752090c1f081bf059501ae03e80d700d61262053d37711de460a035c09300d208a408481ad025604bc053830701d6203c303806a814f00c4049814d002a20f4140806a803303ec16d804d05ce042403482290e5e02340308177030e1e5c9b4836b00fa035c479889711ea0ee41da80a70432085c1a980ff0a62006416a8727006205640fd85ab02ad006622184cf11661de4388867b26c2522ca1b8129054e100c1108103003103fe03e80d700d208a40848859049e100416a81570b56056207dc06102ee00447f783ce809b01840bb82db0212) (ReplayFast.packedGroup 6 0x1f42c480610b6d005e0038016803b00040a24017802e00141cb801c8023038c393868b230608f494580d301420082005c57d0015001e00280112042001a008c7f7025e00440398071025a08ec08e9061066e429c07a828b0129001e01387f7025e009400880b90e5600f400385470d121bcc0af8081058a00b40b6801a804f1fdc0088085017600240034023826e0ef200fc1370789007609b833c802f04dc187400f80f6015a006c001008600340b783c4801301d448640058536000402a800d017200c40ad4001800600240088005000216541cb82fa80130014004800ba0420d9a002c0770002003c00c80050012002c2c4869327de23d4459857d0756005c0be8ebb1d5a31dc07040178a7a135c3a6850329be07541548401081a0d6445483830c0e0e2c04580530e35002e00785530012000408b800b0a7a039c061400b8012001434980110886003c00c857d27de23c484281770ac2002c02684cd0aa600042a2803f0d5e16240148f570f16009c0a08047023e126a005c00f0032001434993ef0cee23d444d8001280a181c38e808b0449002601580018022003c00c800507561a4c004800b0f3a23d444d800103220c547f2948304920614801802f02ee19dc00b94050c0e007420983630e02029a00ec6930f3a23c4842874108861584266871d0cb9005e1ca80370745002e3ca818a800300043038011001e006400283ab0d26408401a879d11ea226c005804d280a19dc03b400b802200240008607000a1a4c00780190756408401a879d11ea226c3a093cf005e19dc24e94cb05d60bcc17883d307ae1284005801d0b6e16f43b2875f19063bc401c81ed27d2069472381b9002e1244776401d87761d8c1f9400b8012152400480010c0e085c10c80050d26003c00c83ab204200d43ce88f511364f3c01786772996128424e83d30e82002c2d581510232265a005c0050d26003c00c83ab0f3a23d444d8607005e19dca6584a10e8216d43b2875f198e22943d18d4d04b602cc0d3815e800300140089021001e006400e80090e9e00443a0800b009a49ac000800507820a5c349800f00320eac81080350f3a23e43e688f7102223d4459839706f60e041b38259099e170401193cf005e19dc38e8037008a05dc0bc801f0a921dc41b4834707b60bac17982f10d5e01e406482e300a202f420c863503c201b4099821f0f89008e004874100160e5c12c8381000a0044026926b0782003c00c9021006a01dc810839706ce133c1bd874f24d60004002800f00321d0433b871d006e15248c6801f000a1a4c007801907561e7447c87cd0e821dc41b483db05d60a5c357804106a20b84a5b85ab069a124413d401f8d260eac3ce88f310f608441eb81b70a220d94289861102b9002e0089021000a1e54007801905860f1400e82c30d2600641d580350f3a23e43e6839707020d9c9e7802f0e3a00dc0bb85490ee20da4149820d035e4bfc00f4009802200143ca800b001e00641d58693204200d43ce88f3112e008c0048607101e00761be830105f605f401b804a8013001400887950016039c011872f0d26003c00c83ab204200d43ce88f310f6002493583c50736091c26794390e420072004c00501ce003c00c83ab00221e5400580230df61a4c81080350f3a23cc44b8009078a00ec1be830105f60bdc024860d05a6110468585ec80770e5c1b681e88047016c1cb83828013003c00c80050022039c8108035075633540118fa900123eac037868b046200ec0e685a528ca4fa411781b11c2e016c1578998803b1a9c0078019000a0eac0048fa9003a07340b584910c01001600881370106000ca368315001e06140069485200600bc258833b02ee110c031829925aa223c44d946d1fca032c33b831504920644a028607000a104c1e8404f872e082a007c065011a164410a800f0a9216dc2508089005e19dc0279469117e01647f4947f0dc6099439b800300ce419c1c0404f8022000c1d0839700d5003e10a859101120164349802f0cee0dc42cc8011000606d407394af0b7216ec29884a10016091c1cd88590e6e15e4267804f001e021c17683b280b3419c02c408d8b32004400193cf005e110c17d9067072e0d9a044c4b30ede1f4c07340878d26450c2bc867711e621ec47a889b0e6e16e479885bb0a62128428790b9001e1ad4210814f28c501ee833828480ef4f3c017406ba0ce017a033c53d042a52bc06785b701ce04ac25e82b680831d0402080ec80cb0efc10a806503121644a488143027e12dc0664065877e08549f94059826e0044041402f800600bc09b832a80af0eac00c40338e4e08540d680e3035e04ac09280b7029a4a2c057402f8006019403382e9005e0b7c09080c0805f00cc1138057003200bc02c86ee80cf00bc377873700ae00642bf8033044e157c478883b210a1a6c1d382d920420b941e4804911a247b426984470135019601786ef00ae0064019822700220b7c02cc1f320420b9202bc033044e0e5c16f87f7125a0044038803d8e5608542cc812f000e038c05a86888067419c0198145001900ce00c83ab005e1bbc2bf907711ee2044478908511ea226c41a8693074e0b648108fe505ca0ba47f882ed00b24b5432b864b0596215ca02946904d602fc38f402fa9660b7c1cb8227005712c40064025806600aa00dc219004a)) (q (ReplayFast.packedGroup 4 0x17e406a933280230df400b872f00260134a3f88f3112e203c30382150021004e00080b90055002e0008007002e039401283830e5e0df41b393f111e6225c4078feb0c0e14c4005805f011e0a7401082c680174f3c00081b50586007c00b869b000e00941be80e507061cbc1b393f111e6225c7f58531101e181c47a83ab01720db40348023005e110c01381770016004c16385bf0c16123433d804f06461964063813501e60a3c1a0817f1e720ae402e90c48027000405c94d1004220f411e83fb055e049c0d7400b8002005c00583ab06fa03941c1836d099e155c1c08fa31efa004c2d590c50795009e00b872f08864fc447988971fd6203c215860711e2421441b800b06da4b542b086ed09aa4c84196822d014a0b1c30582a8804b000400b800701ca0e5c02d82fb004e00640be857d0dce00941d0881f0ac2110c03b40258002005c00c857d02fa1b9c06e80fd026200bc0598443012e158418084cd0a7a0092013c0010172005c1d28027241623d4478908500520134015c3bf0262041c0478297021a50c412a80d28053000400b8029005e02149f391b102ee110440f85608053000405c8017088620bc16988b500664b5c1804027802e15e445a83008043000405c872729a208f494583fb01a6008409382bd014606ba012c0010e9a) (ReplayFast.packedGroup 3 0x40840048003000a002c00080d7000240840038003000a007400d8009001e00449a6807f015a0032008c0012042000c00480050291002e00080ee8013000400a800b0002003c004400b8002003c0968001204201cc0058001003616f2007c54b0006003c8108004801f000410b807d0b79002e0018004801302ec004812c800b00149e780010016006400380b9004a0df4072838306da005c397806906f60dd41b38023005e110c009800f009a1a6ca3f885111ea23cc47c8835112e1f3440786070856004416385bf0c1619ec30d804f0cb204d4147824306820ae417583db0592))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27287 : (runProg 6 (evenMask 217) (s27287,get4 s27287 0) p27287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h86 h91 h96 h103 h106 h112
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z751,Z4628,Z751,Z751⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2662,Z7112,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z168 68),Z3727,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),Z4948,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1976 u110 110),Z6306,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2781 117),Z7278,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3942,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),Z5335,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6694 u110 110),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2939 121),Z7456,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4309,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1447,Z5584,Z1447,Z1447⟩,⟨(R Z2424 u48 48),Z6914,(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7704 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z825 1),Z4677,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1828 4),Z6078,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,Z7160,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z214 65),Z3756,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),Z5027,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,Z6394,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7303 u110 110),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u106 Z470 106),Z4090,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1290,Z5391,Z1290,Z1290⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨(R u121 Z2977 121),Z7477,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4412,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1555 32),Z5699,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2485 112),(R Z6942 u110 110),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3243,(R Z7790 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z914,Z4700,Z914,Z914⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨Z2715,Z7188,Z2715,Z2715⟩⟩,⟨⟨Z295,Z3827,Z295,Z295⟩,⟨(R (R u86 Z1128 86) u94 94),Z5206,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u112 Z2067 112),Z6506,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2894,Z7400,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z529 91),Z4238,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1340 u94 94),Z5415,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2272 106),Z6824,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7555,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z711,Z4496,Z711,Z711⟩,⟨(R u91 Z1597 91),Z5815,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,Z7825,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3649,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z966,Z4722,Z966,Z966⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z7227,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1177,Z5289,Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z6622,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R Z7430 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4283,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1390 91),Z5558,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2321,Z6876,Z2321,Z2321⟩,⟨Z3093,Z7657,Z3093,Z3093⟩⟩,⟨⟨Z730,Z4598,Z730,Z730⟩,⟨Z1680,Z5862,Z1680,Z1680⟩,⟨Z2602,Z7062,Z2602,Z2602⟩,⟨Z3375,(R (R Z7851 u64 64) u110 110),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z756,Z4634,Z756,Z756⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨Z2667,(R Z7117 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z172 68),Z3733,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),Z4967,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2012 103),Z6322,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2785 117),Z7285,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3962,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),Z5339,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,(R Z6710 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R Z7460 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4388,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1473,Z5676,Z1473,Z1473⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6921,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨(R u30 Z3178 30),(R Z7719 u110 110),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4683,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R Z6100 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2697,(R Z7168 u110 110),Z2697,Z2697⟩⟩,⟨⟨Z228,Z3778,Z228,Z228⟩,⟨(R u86 Z1103 86),Z5042,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6422,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u117 Z2845 117),Z7345,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4112,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1302,Z5395,Z1302,Z1302⟩,⟨Z2238,Z6780,Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R Z7483 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4416,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 Z1562 32),Z5707,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2489 112),(R Z6958 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3258,(R Z7795 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3619,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z938 u27 27),Z4706,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6178,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2721 53),Z7193,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3831,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1150,Z5227,Z1150,Z1150⟩,⟨(R u112 Z2073 112),Z6526,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2902,(R Z7410 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z541,Z4250,Z541,Z541⟩,⟨(R u91 Z1373 91),Z5524,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6833,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 Z3039 121),(R Z7587 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z715,Z4502,Z715,Z715⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5830,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7029,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R Z7832 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z978 4),Z4728,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z6258,Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z7233,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,Z5300,Z1181,Z1181⟩,⟨(R u106 Z2164 106),(R Z6638 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2926 57),Z7435,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4293,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5565,Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R Z6883 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3098,Z7667,Z3098,Z3098⟩⟩,⟨⟨Z736,Z4604,Z736,Z736⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨Z2609,Z7070,Z2609,Z2609⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3465,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z766 32),Z4641,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u103 Z1802 103),(R Z6026 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2673,Z7126,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z176 1),Z3739,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1036 53),Z4978,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2021 103),Z6338,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2807 53),(R Z7291 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4058,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6725,Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z7466,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4397,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1497 u94 94),Z5681,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 (R u103 Z2436 103) 112),Z6929,(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7731 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u22 22),Z4688,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1853 68),Z6118,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z7177,Z2704,Z2704⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3787,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1115 86),Z5052,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2056 u48 48),(R Z6446 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2859,Z7374,Z2859,Z2859⟩⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,⟨Z1317,Z5406,Z1317,Z1317⟩,⟨Z2242,Z6785,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7487 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4480,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1569,Z5795,Z1569,Z1569⟩,⟨(R u112 Z2499 112),(R Z6981 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3295,(R Z7807 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z943 u27 27),Z4713,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6202,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2729 53),(R Z7198 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1158,Z5232,Z1158,Z1158⟩,⟨(R u57 Z2097 57),Z6592,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2906,Z7417,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z554 4),Z4265,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1378 91),Z5529,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2285 112),(R Z6855 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3072,Z7625,Z3072,Z3072⟩⟩,⟨⟨Z719,Z4507,Z719,Z719⟩,⟨(R u32 Z1614 32),Z5835,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2581,(R Z7035 u64 64),Z2581,Z2581⟩,⟨Z3351,(R (R Z7839 u64 64) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),Z4923,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1950,Z6270,Z1950,Z1950⟩,⟨(R u117 Z2752 117),Z7240,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1200 32),Z5308,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2177 106),(R Z6658 u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2930 121),Z7439,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4300,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u27 27),Z5576,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6902,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3102,(R Z7681 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z743,Z4612,Z743,Z743⟩,⟨(R Z1738 u42 42),Z5871,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2623,Z7080,Z2623,Z2623⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4648,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨Z2679,(R Z7151 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),Z3745,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5021,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2026 103),Z6358,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2819 53),Z7298,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4073,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5362,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,Z6746,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7472,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4405,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5694,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u103 Z2442 103),Z6937,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨(R Z3233 u64 64),Z7779,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3586,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z897 86),Z4693,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1860 68),Z6138,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,(R Z7184 u110 110),Z2709,Z2709⟩⟩,⟨⟨(R u78 Z269 78),Z3803,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5194,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2062 103),(R Z6478 u110 110),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2882,(R Z7392 u110 110),Z2882,Z2882⟩⟩,⟨⟨Z515,Z4208,Z515,Z515⟩,⟨(R Z1336 u94 94),Z5410,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2266 u42 42),Z6798,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3013 57),Z7513,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z707,Z4490,Z707,Z707⟩,⟨(R u91 Z1592 91),Z5811,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6991 u64 64),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨(R u112 Z3304 112),Z7818,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z952 91),Z4717,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1917 117),(R Z6218 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z7204,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1164,Z5255,Z1164,Z1164⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6606,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2910,Z7423,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z561 4),Z4278,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1386 91),Z5554,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2316,(R Z6862 u64 64),Z2316,Z2316⟩,⟨Z3083,Z7637,Z3083,Z3083⟩⟩,⟨⟨Z723,Z4512,Z723,Z723⟩,⟨(R u32 Z1623 32),Z5856,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,Z7041,Z2585,Z2585⟩,⟨Z3357,(R Z7843 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z999 68),Z4940,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1971 u110 110),Z6286,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2758 53),(R Z7261 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u86 Z1212 86),Z5328,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6672 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2934 121),(R Z7443 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z612,Z4304,Z612,Z612⟩,⟨(R u91 Z1429 91),Z5580,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2413,Z6908,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7686 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z747,Z4617,Z747,Z747⟩,⟨(R u106 Z1749 106),Z5962,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2658,Z7095,Z2658,Z2658⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z753,Z4629,Z753,Z753⟩,⟨Z1779,Z5982,Z1779,Z1779⟩,⟨Z2663,Z7113,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z169 68),Z3729,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),Z4949,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2005 103),Z6308,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2782 117),Z7280,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3950,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1235,Z5336,Z1235,Z1235⟩,⟨Z2189,(R (R Z6698 u64 64) u110 110),Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R Z7457 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4310,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u30 Z1450 30),Z5585,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2425 u39 39) u48 48),Z6915,(R (R Z2425 u39 39) u48 48),(R (R Z2425 u39 39) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7706,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4678,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z6082,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z7161,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),Z5030,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2042,(R Z6398 u64 64),Z2042,Z2042⟩,⟨(R u117 Z2836 117),Z7304,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4092,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u30 Z1293 30),Z5392,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2235,Z6758,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7478 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4413,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1556 32),Z5702,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 Z2486 112),Z6943,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3244,(R Z7791 u110 110),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,Z4701,Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z6166 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2716,Z7189,Z2716,Z2716⟩⟩,⟨⟨Z302,Z3828,Z302,Z302⟩,⟨Z1129,Z5207,Z1129,Z1129⟩,⟨Z2068,Z6510,Z2068,Z2068⟩,⟨Z2895,Z7403,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z531 91),Z4243,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1368 91),Z5416,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2273 112),Z6827,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3036 121),(R Z7556 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z712,Z4497,Z712,Z712⟩,⟨(R u91 Z1598 91),Z5816,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,(R Z7827 u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3651,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z970,Z4724,Z970,Z970⟩,⟨Z1938,Z6242,Z1938,Z1938⟩,⟨(R u117 Z2742 117),Z7229,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3874,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1178,Z5290,Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R Z6626 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z7431,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4284,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1391 91),Z5561,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2336,(R (R Z6880 u64 64) u110 110),Z2336,Z2336⟩,⟨Z3095,(R Z7659 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z732,Z4600,Z732,Z732⟩,⟨(R u65 Z1689 65),Z5863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z7066,Z2605,Z2605⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z757,Z4636,Z757,Z757⟩,⟨(R Z1790 u39 39),Z6006,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2668,Z7119,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z173 68),Z3735,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),Z4974,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2014 103),Z6326,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7287 u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3966,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),Z5354,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R Z6712 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7462,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4389,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1485,Z5677,Z1485,Z1485⟩,⟨(R u112 Z2433 112),Z6923,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3179 u64 64),Z7720,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z4684,Z859,Z859⟩,⟨(R u4 Z1838 4),Z6102,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,Z7170,Z2698,Z2698⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3780,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1105 86),Z5045,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2053 u39 39),Z6426,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7347,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4113,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u30 Z1305 30),Z5396,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2239,Z6781,Z2239,Z2239⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7484 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4420,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1563 32),Z5792,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 Z2490 112),(R Z6970 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3259,(R Z7796 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨(R u117 Z1903 117),Z6182,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),Z7194,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3833,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1151,Z5229,Z1151,Z1151⟩,⟨(R u112 Z2076 112),(R Z6530 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2903,Z7411,Z2903,Z2903⟩⟩,⟨⟨Z546,Z4252,Z546,Z546⟩,⟨(R u91 Z1374 91),Z5526,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6835 u110 110),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7604 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z716,Z4504,Z716,Z716⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5832,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,Z7835,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3677,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),Z4729,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1946,Z6260,Z1946,Z1946⟩,⟨(R u117 Z2748 117),(R Z7234 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨(R u106 Z2166 106),Z6642,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2927 57),Z7436,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4296,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1406 32),Z5572,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2346 u110 110),Z6889,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3099,(R Z7672 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z737,Z4606,Z737,Z737⟩,⟨(R Z1734 u42 42),Z5868,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2610,Z7071,Z2610,Z2610⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z780 u14 14) u48 48),Z4642,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u103 Z1803 103),Z6030,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2675,(R Z7141 u110 110),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z180 1),Z3741,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),Z4994,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2023 103),Z6342,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2808 53),(R Z7292 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z436,Z4060,Z436,Z436⟩,⟨(R u121 Z1271 121),Z5359,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,(R Z6730 u64 64),Z2215,Z2215⟩,⟨(R u57 Z2950 57),(R Z7467 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4402,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1498 u94 94),Z5685,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2437 112),(R Z6931 u64 64),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7732 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z888,Z4689,Z888,Z888⟩,⟨(R u68 Z1854 68),Z6122,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,Z7179,Z2705,Z2705⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3789,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1118 86),Z5053,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6450,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z2878,Z7385,Z2878,Z2878⟩⟩,⟨⟨Z500,Z4118,Z500,Z500⟩,⟨Z1328,Z5407,Z1328,Z1328⟩,⟨Z2250,Z6787,Z2250,Z2250⟩,⟨(R u57 Z3002 57),(R Z7488 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4482,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1573,Z5804,Z1573,Z1573⟩,⟨(R u112 Z2500 112),(R Z6988 u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u112 Z3296 112),(R (R Z7814 u64 64) u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z945 91),Z4714,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6206,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2731 53),Z7199,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1160,Z5233,Z1160,Z1160⟩,⟨(R u57 Z2100 57),Z6594,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2907,(R Z7419 u110 110),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z555 4),Z4266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1379 91),Z5530,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2295,Z6857,Z2295,Z2295⟩,⟨(R Z3073 u64 64),(R Z7628 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z720,Z4508,Z720,Z720⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5837,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2582,(R Z7036 u64 64),Z2582,Z2582⟩,⟨Z3352,Z7840,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z987 4),Z4935,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,(R Z6278 u110 110),Z1951,Z1951⟩,⟨(R u53 Z2754 53),Z7242,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1202 32),Z5310,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2178 106),Z6666,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2931 121),(R Z7440 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4301,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1422 91),Z5577,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6904,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3103,(R Z7682 u110 110),Z3103,Z3103⟩⟩,⟨⟨Z744,Z4613,Z744,Z744⟩,⟨(R u106 Z1740 106),Z5872,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2634,(R Z7081 u64 64),Z2634,Z2634⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z4673,Z811,Z811⟩,⟨(R u4 Z1822 4),Z6050,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,Z7152,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z206 65),Z3749,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5023,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2027 103),Z6374,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2821 53),Z7299,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4076,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1279 121),Z5382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6749,Z2224,Z2224⟩,⟨(R u121 Z2974 121),(R Z7473 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z637,Z4406,Z637,Z637⟩,⟨(R u30 Z1507 30),Z5695,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u103 Z2444 103),Z6938,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3234 u64 64),(R Z7781 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z901 86),Z4694,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1862 68),Z6142,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,Z7185,Z2710,Z2710⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3806,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1125 86),Z5196,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6486,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R Z2883 u64 64),(R Z7396 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4220,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1337 u94 94),Z5411,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6818,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3026 121),Z7516,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z708,Z4492,Z708,Z708⟩,⟨Z1594,Z5812,Z1594,Z1594⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7005 u110 110),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨(R u112 Z3307 112),Z7820,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z954 91),Z4718,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1924,Z6222,Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z7207,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3862,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1165,Z5256,Z1165,Z1165⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6610,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2911,Z7426,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z563 4),Z4280,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1387 91),Z5555,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2318,Z6869,Z2318,Z2318⟩,⟨Z3086,Z7640,Z3086,Z3086⟩⟩,⟨⟨Z724,Z4590,Z724,Z724⟩,⟨(R (R u32 Z1631 32) u64 64),Z5858,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2598,Z7042,Z2598,Z2598⟩,⟨Z3359,(R (R Z7845 u64 64) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),Z4943,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1972 u110 110),Z6294,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2759 53),(R Z7264 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,Z3910,Z387,Z387⟩,⟨Z1215,Z5331,Z1215,Z1215⟩,⟨(R (R u106 Z2185 106) u110 110),Z6678,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2936 121),Z7453,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z614,Z4305,Z614,Z614⟩,⟨(R u91 Z1430 91),Z5581,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,Z6910,Z2414,Z2414⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7687 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z748,Z4618,Z748,Z748⟩,⟨(R u106 Z1752 106),Z5966,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2659,Z7107,Z2659,Z2659⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,Z4630,Z754,Z754⟩,⟨(R Z1787 u39 39),Z5994,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,(R Z7114 u110 110),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z170 68),Z3730,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),Z4950,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2008 103),Z6314,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7281,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3954,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5337,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z6702,Z2193,Z2193⟩,⟨(R u121 Z2941 121),Z7458,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z622 u14 14),Z4312,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u30 Z1452 30),Z5586,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R Z6916 u64 64),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7708 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4679,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),Z6094,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2695,(R Z7162 u64 64),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z219 65),Z3775,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),Z5032,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,Z6402,Z2046,Z2046⟩,⟨(R u117 Z2843 117),(R Z7306 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4101,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u30 Z1299 30),Z5393,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2236,Z6762,Z2236,Z2236⟩,⟨(R u121 Z2979 121),Z7481,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4414,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1557 32),Z5703,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2487 112),Z6944,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3246,(R (R Z7793 u64 64) u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3614,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z918,Z4704,Z918,Z918⟩,⟨(R u53 Z1888 53),Z6170,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2717,Z7190,Z2717,Z2717⟩⟩,⟨⟨(R Z303 u39 39),Z3829,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1135,Z5223,Z1135,Z1135⟩,⟨(R u112 Z2070 112),(R Z6518 u110 110),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2900,Z7405,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z535 91),Z4245,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1370 91),Z5417,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2274 112),(R Z6828 u64 64),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3037 121),(R Z7566 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z713,Z4498,Z713,Z713⟩,⟨(R Z1603 u96 96),Z5823,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7025,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3323,(R (R Z7829 u64 64) u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3671,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z973 4),Z4726,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,Z6244,Z1939,Z1939⟩,⟨(R u117 Z2744 117),Z7230,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,Z5298,Z1179,Z1179⟩,⟨(R u121 Z2126 121),Z6630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),Z7432,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4289,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),Z5562,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2342 u110 110),Z6881,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3096,Z7664,Z3096,Z3096⟩⟩,⟨⟨Z733,Z4601,Z733,Z733⟩,⟨(R u65 Z1692 65),Z5864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z7068,Z2607,Z2607⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z758,Z4638,Z758,Z758⟩,⟨(R u103 Z1796 103),Z6018,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,Z7120,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z174 68),Z3737,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1018,Z4975,Z1018,Z1018⟩,⟨(R u103 Z2016 103),Z6330,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7288 u110 110),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3970,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5355,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2207,Z6716,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z7464 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4390,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1495 u94 94),Z5678,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2434 112),Z6925,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R Z3205 u110 110),Z7721,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,Z4685,Z864,Z864⟩,⟨(R u68 Z1848 68),Z6110,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,(R Z7172 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R Z250 u14 14),Z3784,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1108 86),Z5049,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2054 u39 39) u48 48),Z6438,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u117 Z2847 117),Z7367,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u106 Z482 106),Z4114,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1312,Z5403,Z1312,Z1312⟩,⟨Z2240,Z6782,Z2240,Z2240⟩,⟨Z2999,(R (R Z7485 u64 64) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4477,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1567,Z5793,Z1567,Z1567⟩,⟨(R u112 Z2497 112),Z6976,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3263,Z7801,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3625,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z941 u27 27),Z4710,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1905 117),Z6186,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),Z7195,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u103 Z327 103),Z3835,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1153,Z5230,Z1153,Z1153⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨Z2904,Z7412,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),Z4258,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),Z5527,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2282 106),Z6836,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7621,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z717,Z4505,Z717,Z717⟩,⟨(R u32 Z1611 32),Z5833,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2560,(R Z7031 u110 110),Z2560,Z2560⟩,⟨Z3339,(R Z7836 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),Z4730,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1947,Z6262,Z1947,Z1947⟩,⟨(R u117 Z2749 117),Z7235,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1191 32),Z5304,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2171 106),Z6646,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2928 57),Z7437,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4297,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1407 32),Z5573,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2347,(R Z6900 u64 64),Z2347,Z2347⟩,⟨Z3100,Z7675,Z3100,Z3100⟩⟩,⟨⟨Z738,Z4608,Z738,Z738⟩,⟨Z1735,Z5869,Z1735,Z1735⟩,⟨Z2611,Z7074,Z2611,Z2611⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4644,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u103 Z1808 103),Z6034,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2677,Z7142,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z186 1),Z3742,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1044 u22 22),Z5000,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u103 Z2024 103),(R Z6346 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2810 53),Z7295,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,Z4066,Z440,Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5360,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z6736,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7468,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4403,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,Z5686,Z1499,Z1499⟩,⟨(R u103 Z2438 103),Z6934,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3211,(R Z7775 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z891 86),Z4690,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1857 68),Z6126,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z7181,Z2706,Z2706⟩⟩,⟨⟨(R u78 Z263 78),Z3799,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1121 86),Z5054,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2059 103),Z6466,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2880 u64 64),Z7386,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z506,Z4120,Z506,Z506⟩,⟨Z1329,Z5408,Z1329,Z1329⟩,⟨Z2252,(R Z6789 u110 110),Z2252,Z2252⟩,⟨(R u57 Z3010 57),Z7501,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z705,Z4484,Z705,Z705⟩,⟨(R u91 Z1590 91),Z5805,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6989,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨(R u112 Z3298 112),(R Z7816 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z948 91),Z4715,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6210,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2732 53),Z7200,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1161,Z5234,Z1161,Z1161⟩,⟨(R u57 Z2102 57),(R Z6600 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2908,Z7421,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),Z4268,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1381 91),Z5531,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2299,Z6858,Z2299,Z2299⟩,⟨(R Z3074 u64 64),(R Z7632 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z721,Z4509,Z721,Z721⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5854,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2583,Z7038,Z2583,Z2583⟩,⟨Z3353,(R Z7841 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z989 4),Z4936,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,Z6282,Z1962,Z1962⟩,⟨(R u53 Z2755 53),Z7245,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u86 Z1209 86),Z5311,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2182 106),Z6668,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2932 121),Z7441,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z595,Z4302,Z595,Z595⟩,⟨(R u91 Z1423 91),Z5578,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6905,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3104,(R Z7683 u110 110),Z3104,Z3104⟩⟩,⟨⟨Z745,Z4614,Z745,Z745⟩,⟨(R u106 Z1743 106),Z5954,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z7083,Z2635,Z2635⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z6054,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,Z7153,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z212 65),Z3750,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5025,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2028 103),Z6378,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2833 117),Z7300,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4086,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),Z5388,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z6751,Z2228,Z2228⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7474,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z639,Z4408,Z639,Z639⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5696,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u103 Z2445 103),Z6939,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨(R Z3235 u64 64),Z7784,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z903 86),Z4695,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1863 68),Z6146,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,Z7186,Z2713,Z2713⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨(R (R u86 Z1126 86) u94 94),Z5200,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6490 u64 64),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R Z2884 u64 64),(R Z7397 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z523,Z4224,Z523,Z523⟩,⟨Z1338,Z5412,Z1338,Z1338⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6821,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3027 121),(R Z7538 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z709,Z4493,Z709,Z709⟩,⟨Z1595,Z5813,Z1595,Z1595⟩,⟨(R u112 (R Z2506 u110 110) 112),Z7006,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨(R Z3312 u96 96),Z7821,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3644,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u91 Z958 91),Z4720,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1926,Z6226,Z1926,Z1926⟩,⟨(R u117 Z2738 117),Z7219,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,Z5282,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6614 u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2914 57),Z7427,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4281,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1388 91),Z5556,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2319,Z6872,Z2319,Z2319⟩,⟨Z3088,(R Z7642 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z728,Z4592,Z728,Z728⟩,⟨Z1659,Z5860,Z1659,Z1659⟩,⟨Z2599,Z7047,Z2599,Z2599⟩,⟨Z3372,(R Z7848 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3725,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),Z4944,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1974 u110 110),Z6298,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2761 53),Z7272,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u86 Z1221 86),Z5332,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2186 106),(R Z6686 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2937 121),Z7454,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z615,Z4306,Z615,Z615⟩,⟨Z1435,Z5582,Z1435,Z1435⟩,⟨Z2417,Z6911,Z2417,Z2417⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7701 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z749,Z4620,Z749,Z749⟩,⟨(R u106 Z1755 106),Z5970,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2660,Z7110,Z2660,Z2660⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z755,Z4632,Z755,Z755⟩,⟨(R Z1788 u39 39),Z5998,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z7116,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z171 68),Z3732,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),Z4951,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2010 103),Z6318,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2784 117),(R Z7282 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3958,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5338,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,(R Z6708 u64 64),Z2194,Z2194⟩,⟨(R u121 Z2942 121),Z7459,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4376,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1464,Z5674,Z1464,Z1464⟩,⟨(R u112 Z2430 112),Z6917,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3158,Z7709,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4680,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R Z6098 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2696,Z7165,Z2696,Z2696⟩⟩,⟨⟨Z225,Z3776,Z225,Z225⟩,⟨(R u117 Z1069 117),Z5034,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2051 u39 39) u48 48),Z6418,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7342 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4108,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u30 Z1300 30),Z5394,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2237,Z6779,Z2237,Z2237⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7482 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4415,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1561 32),Z5705,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2488 112),(R Z6945 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3247,Z7794,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨Z924,Z4705,Z924,Z924⟩,⟨(R u53 Z1891 53),Z6174,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2718,Z7191,Z2718,Z2718⟩⟩,⟨⟨(R u103 Z316 103),Z3830,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1146,Z5226,Z1146,Z1146⟩,⟨(R u112 Z2071 112),Z6524,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2901,Z7409,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z538 91),Z4248,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1372 91),Z5523,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6831,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7577 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z714,Z4500,Z714,Z714⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5826,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3325,Z7830,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3674,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),Z4727,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1940,Z6246,Z1940,Z1940⟩,⟨(R u117 Z2745 117),Z7232,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,Z5299,Z1180,Z1180⟩,⟨(R u121 Z2128 121),Z6634,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),(R Z7433 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4291,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1393 91),Z5564,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2344 u110 110),(R Z6882 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3097,(R Z7666 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z734,Z4602,Z734,Z734⟩,⟨(R u65 Z1700 65),Z5866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z7069,Z2608,Z2608⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z764 32),Z4640,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u103 Z1797 103),Z6022,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2672,Z7122,Z2672,Z2672⟩⟩,⟨⟨Z175,Z3738,Z175,Z175⟩,⟨Z1023,Z4977,Z1023,Z1023⟩,⟨(R u103 Z2018 103),(R Z6334 u110 110),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7289 u64 64) u110 110),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4056,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5357,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6719,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7465,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4392,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1496 u94 94),Z5679,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6926,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨(R Z3206 u94 94),(R Z7727 u110 110),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u22 22),Z4686,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1851 68),Z6114,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2703,Z7173,Z2703,Z2703⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3786,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1114 86),Z5051,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R Z2055 u39 39) u48 48),Z6442,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7369 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4115,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1316,Z5404,Z1316,Z1316⟩,⟨Z2241,Z6784,Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z7486,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4478,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1568,Z5794,Z1568,Z1568⟩,⟨(R u112 Z2498 112),Z6979,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R u112 Z3293 112),Z7806,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z942 u27 27),Z4712,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1907 117),Z6190,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z7196,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z328,Z3837,Z328,Z328⟩,⟨Z1154,Z5231,Z1154,Z1154⟩,⟨(R u57 Z2095 57),Z6590,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2905,Z7415,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z551 4),Z4260,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1377 91),Z5528,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2284 106),(R Z6852 u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3052,(R Z7622 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z718,Z4506,Z718,Z718⟩,⟨(R u32 Z1612 32),Z5834,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2576,(R (R Z7033 u64 64) u110 110),Z2576,Z2576⟩,⟨Z3341,(R Z7838 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z4732,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,Z6266,Z1949,Z1949⟩,⟨(R u117 Z2751 117),(R Z7237 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1192,Z5307,Z1192,Z1192⟩,⟨(R u106 Z2176 106),(R Z6650 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2929 57),Z7438,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4298,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1412 32),Z5575,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2356,Z6901,Z2356,Z2356⟩,⟨Z3101,(R Z7677 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z742,Z4610,Z742,Z742⟩,⟨(R Z1736 u42 42),Z5870,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z7076,Z2613,Z2613⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4646,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1815,Z6042,Z1815,Z1815⟩,⟨Z2678,(R Z7144 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z192 1),Z3743,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5001,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2025 103),Z6350,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2817 53),Z7296,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4068,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5361,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,Z6742,Z2220,Z2220⟩,⟨(R u57 Z2953 57),Z7469,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4404,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5693,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u103 Z2441 103),Z6935,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3232 u64 64),(R Z7778 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z895 86),Z4692,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1859 68),Z6134,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z7182,Z2707,Z2707⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3801,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5056,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6470,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R Z2881 u64 64),(R Z7387 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4200,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1335 u94 94),Z5409,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6791,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3011 57),(R Z7511 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z706,Z4489,Z706,Z706⟩,⟨(R u91 Z1591 91),Z5809,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6990,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨(R u112 Z3302 112),(R Z7817 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3639,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,Z4716,Z950,Z950⟩,⟨(R u117 Z1914 117),Z6214,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),(R Z7201 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,Z5249,Z1163,Z1163⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6602,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2909,(R Z7422 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z560 4),Z4277,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),Z5551,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2302,Z6861,Z2302,Z2302⟩,⟨(R Z3075 u64 64),Z7634,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z722,Z4510,Z722,Z722⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5855,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2584,Z7040,Z2584,Z2584⟩,⟨Z3355,(R Z7842 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z990 4),Z4938,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,Z6284,Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z7246,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u86 Z1211 86),Z5312,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6670 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2933 121),Z7442,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,Z4303,Z599,Z599⟩,⟨(R u91 Z1424 91),Z5579,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6906,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7684 u64 64) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z746,Z4616,Z746,Z746⟩,⟨(R u106 Z1746 106),Z5958,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,Z7089,Z2649,Z2649⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4676,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1827 4),Z6074,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,Z7158,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z213 65),Z3754,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),Z5026,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2029 103),Z6390,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2834 117),Z7301,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4088,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1288,Z5389,Z1288,Z1288⟩,⟨Z2230,Z6752,Z2230,Z2230⟩,⟨(R u121 Z2976 121),Z7476,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z651,Z4409,Z651,Z651⟩,⟨Z1553,Z5698,Z1553,Z1553⟩,⟨(R u103 Z2447 103),Z6940,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3237,(R Z7786 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z908 86),Z4696,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1864 68),(R Z6154 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,(R Z7187 u64 64),Z2714,Z2714⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨(R (R u86 Z1127 86) u94 94),Z5205,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u103 Z2066 103),(R Z6492 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2885 u64 64),Z7399,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 Z525 91),Z4236,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1339 u94 94),Z5413,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2271 106),Z6823,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3028 121),(R Z7545 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z710,Z4494,Z710,Z710⟩,⟨(R u91 Z1596 91),Z5814,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,(R Z7822 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3647,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u91 Z961 91),Z4721,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1935,Z6234,Z1935,Z1935⟩,⟨(R u117 Z2740 117),(R Z7223 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,Z5283,Z1176,Z1176⟩,⟨(R u121 Z2121 121),Z6618,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z7428,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4282,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1389 91),Z5557,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2320,(R Z6873 u64 64),Z2320,Z2320⟩,⟨Z3089,(R Z7656 u110 110),Z3089,Z3089⟩⟩,⟨⟨Z729,Z4597,Z729,Z729⟩,⟨(R u1 Z1663 1),Z5861,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z7051,Z2601,Z2601⟩,⟨Z3373,(R (R Z7850 u64 64) u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3726,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),Z4947,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1975 u110 110),Z6302,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2780 117),Z7276,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3938,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u86 Z1224 86),Z5334,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6690 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2938 121),Z7455,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z619,Z4308,Z619,Z619⟩,⟨(R Z1446 u96 96),Z5583,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2420,(R Z6913 u110 110),Z2420,Z2420⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7702,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z750,Z4626,Z750,Z750⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨Z2661,Z7111,Z2661,Z2661⟩,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27287 ok27287)
