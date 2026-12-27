import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s27681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 138550948364346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216672815) (lf 855765299235373076) (lf 69823216672815) (lf 69823216672815)) (lf 1663147)) (node (node (lf 1646737) (lf 12080701492) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 846764697520144416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 7305631313796454940698) (lf 1663115) (lf 1663115)) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 116557158760532) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026295952) (lf 6493974566855176880140) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14295916691) (lf 828752497564123172) (lf 14295916691) (lf 14295916691)) (lf 1720444884832075838)) (node (node (lf 10404369013426299748362) (lf 11543461932) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9076653869361651925158) (lf 6936723447322287325198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843875) (lf 972878680756518968) (lf 843875) (lf 843875)) (lf 3309873))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 14228062292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 5903651740395191353366) (lf 1613893) (lf 1613893)) (lf 16980484269)) (node (node (lf 11476885643) (lf 12482723847) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 140754334122032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1153024869035114522) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566549)) (node (node (lf 10182981059645284720644) (lf 126452897726554) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550824099) (lf 828739303424589836) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 8560081975002093977638) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 103364831690900) (lf 126455514972206) (lf 103364831690900) (lf 103364831690900)) (node (lf 11511308765289616048152) (lf 1153030365788028942) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273252903) (lf 936853182272372798) (lf 57731273252903) (lf 57731273252903)) (lf 3522875))) (node (node (node (lf 1613957) (lf 245765) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 15436071014) (lf 15637749927) (lf 15637749927)) (node (lf 15503794375) (lf 720658409925640214) (lf 15503794375) (lf 15503794375)) (lf 62129454063665)) (node (node (lf 25840603766799) (lf 1089626) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 103360737542204) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 1153018272367902752) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8523800631)) (node (node (lf 84023517546404981246148614) (lf 11543085086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 5682272792713718054926) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 1153022671488221232) (lf 66526426882133) (lf 66526426882133)) (lf 3293461)) (node (node (lf 10551816850382935736334) (lf 12080578612) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105016045559979) (lf 693635712649740308) (lf 105016045559979) (lf 105016045559979)) (node (lf 13282160193960348811304) (lf 1044953867785830488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3244369))) (node (node (node (lf 335889) (lf 94567060389932) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 138001326563388) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 846759199492243478) (lf 14564270279) (lf 14564270279)) (lf 141303419117745)) (node (node (lf 5435957261) (lf 1032197) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 6789041407241773760524) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 7969885240535582031904) (lf 16174948497) (lf 16174948497)) (lf 2072827)) (node (node (lf 10268893333) (lf 1032222) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 7674539167076483022862) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605909) (lf 846777891189915704) (lf 68725718605909) (lf 68725718605909)) (lf 3178789)) (node (node (lf 12013854883) (lf 138550679928886) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665325) (lf 8560036929110215540756) (lf 103916399665325) (lf 103916399665325)) (lf 909411) (lf 3539291)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1135009369001230394) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015844192430) (lf 7969885233938512265236) (lf 105015844192430) (lf 105015844192430)) (lf 7584194605)) (node (node (lf 7379454317793767374980) (lf 98965106933812) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 140754333990944) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 1153009475872096282) (lf 51132727140365) (lf 51132727140365)) (lf 2007219)) (node (node (lf 10403094675) (lf 116557159006292) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8560009903114404757516) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 1153024869706203172) (lf 48933972369429) (lf 48933972369429)) (lf 3162371)) (node (node (lf 10805797013) (lf 138550008840236) (lf 10805797013) (lf 10805797013)) (node (lf 9076653868811560468630) (lf 792711605917188110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906709669) (lf 855787289467928636) (lf 15906709669) (lf 15906709669)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 15435874390) (lf 3288670247) (lf 3288670247)) (node (lf 117111747289283) (lf 7305604289999667413014) (lf 117111747289283) (lf 117111747289283)) (lf 7584210991)) (node (node (lf 9887652990688889487364) (lf 102263507566650) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 972878681226281016) (lf 1433647) (lf 1433647)) (node (lf 14027415751) (lf 972862188082102298) (lf 14027415751) (lf 14027415751)) (lf 16980549845)) (node (node (lf 12147957909) (lf 9060679770) (lf 12147957909) (lf 12147957909)) (node (lf 31339638579221) (lf 855760901188861964) (lf 31339638579221) (lf 31339638579221)) (node (lf 972894631594852500) (lf 8560118003799113007142) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244301)) (node (node (lf 18144022454295) (lf 11677974574) (lf 18144022454295) (lf 18144022454295)) (node (lf 101717040857256) (lf 8560262105793049591822) (lf 101717040857256) (lf 101717040857256)) (node (lf 131407277777063) (lf 140750239793214) (lf 131407277777063) (lf 131407277777063)) (lf 3178821))) (node (node (node (lf 319495) (lf 112159246352414) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 16912449656) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 7674638250666331865110) (lf 4899528773) (lf 4899528773)) (lf 13577312605488242360368)) (node (node (lf 9961448974183116652550) (lf 15436128358) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 140754334220348) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513271052884082760) (lf 7969822190140798730272) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 66528306077753)) (node (node (lf 100065692762246) (lf 12214255646) (lf 100065692762246) (lf 100065692762246)) (node (lf 103915996881045) (lf 7010438366023221690382) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865689) (lf 855780692398161968) (lf 66526426865689) (lf 66526426865689)) (lf 3227927)) (node (node (lf 158331889238040) (lf 918833288486420532) (lf 158331889238040) (lf 158331889238040)) (node (lf 9224227824150620029098) (lf 6789122476433113088020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638257865) (lf 3424597))) (node (node (node (lf 598057) (lf 11678031918) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 140754333843470) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 8560145016600784257046) (lf 15638012101) (lf 15638012101)) (lf 9445818464107209818288)) (node (node (lf 9731956877) (lf 112159112216652) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 5903624713299868942348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 8560226086891635212320) (lf 14027432081) (lf 14027432081)) (lf 14020088513050675347516)) (node (node (lf 12416393365) (lf 116554273030174) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091763) (lf 6493974567954688507918) (lf 105015777091763) (lf 105015777091763)) (node (lf 1567320846287667276) (lf 7969849224932702535736) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3309861)) (node (node (lf 10773096719422698307588) (lf 9298113876334496874550) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12685058221) (lf 792714904452071444) (lf 12685058221) (lf 12685058221)) (lf 811083) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 126457528238156) (lf 100616656707747) (lf 100616656707747)) (node (lf 12819284142) (lf 936830092528189460) (lf 12819284142) (lf 12819284142)) (lf 1974509)) (node (node (lf 1812062219) (lf 12214902838) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 140754334023716) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 6936804518712649908250) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056403)) (node (node (lf 12013756563) (lf 6040502279) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 7969786150348663422988) (lf 3959840787) (lf 3959840787)) (node (lf 51132995510293) (lf 936838888621211684) (lf 51132995510293) (lf 51132995510293)) (lf 3326211)) (node (node (lf 12684845205) (lf 98967723868206) (lf 12684845205) (lf 12684845205)) (node (lf 66524279136309) (lf 828740402936217614) (lf 66524279136309) (lf 66524279136309)) (node (lf 15906414757) (lf 936852082760745020) (lf 15906414757) (lf 15906414757)) (lf 3227961))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 1032278) (lf 3825541157) (lf 3825541157)) (node (lf 13758963909) (lf 6051252714582900473878) (lf 13758963909) (lf 13758963909)) (lf 16175194343)) (node (node (lf 9731940491) (lf 13691297868) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994319) (lf 140754334187576) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040730823) (lf 7969732118148251156512) (lf 16040730823) (lf 16040730823)) (lf 16443416757)) (node (node (lf 7822230218758660702340) (lf 1135033558995271782) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 1153035863212032012) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098997070629994644) (lf 855775194840023078) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162383)) (node (node (lf 34636831121431) (lf 100067638165556) (lf 34636831121431) (lf 34636831121431)) (node (lf 101716906541208) (lf 1153049057485979662) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108016365787996326) (lf 1153049061109858372) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293509))) (node (node (node (lf 1368199) (lf 8926511134) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 1135019264605880396) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 6936804516513626652694) (lf 5436416069) (lf 5436416069)) (lf 141303419363505)) (node (node (lf 783705509597364358) (lf 983045) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458745999) (lf 1130522267014070342) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271052884049936) (lf 7010609512704666730528) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 13872496543863466033208)) (node (node (lf 3825410071) (lf 13690830878) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 8559964868217642598414) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368537) (lf 1153030368069730352) (lf 14564368537) (lf 14564368537)) (lf 3195163)) (node (node (lf 1319065) (lf 98964502954036) (lf 1319065) (lf 1319065)) (node (lf 9224227823600260169882) (lf 8560009907512451268628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175145161) (lf 3227993))) (node (node (node (lf 1253511) (lf 95666437832750) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 1130531059751780372) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1153035863883120662) (lf 1663051) (lf 1663051)) (lf 958547)) (node (node (lf 10805715085) (lf 1035940073541779532) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 7969660049559096819724) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 1153040262600785952) (lf 5839167571) (lf 5839167571)) (lf 141304224653501)) (node (node (lf 14564139161) (lf 95669054717996) (lf 14564139161) (lf 14564139161)) (node (lf 135802505339063) (lf 7305631307199385174030) (lf 135802505339063) (lf 135802505339063)) (node (lf 2105553) (lf 7674728341350577111096) (lf 2105553) (lf 2105553)) (lf 3309863)) (node (node (lf 99517145063587) (lf 1135007169977974838) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 7969822183543728963604) (lf 1564735) (lf 1564735)) (lf 1958125) (lf 3260777)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 13691240524) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 1153040261795479572) (lf 14161584323) (lf 14161584323)) (lf 2072813)) (node (node (lf 13624254603) (lf 1135007170716205110) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 846773493613166640) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 8560117997202043240474) (lf 130306155323533) (lf 130306155323533)) (lf 2007157)) (node (node (lf 10182836929063844724740) (lf 131950455947350) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 7010591487311040937996) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 140748494962724) (lf 119311307530437) (lf 119311307530437)) (lf 3178761)) (node (node (lf 12684894349) (lf 112161863598126) (lf 12684894349) (lf 12684894349)) (node (lf 66524279119897) (lf 1153024868229808142) (lf 66524279119897) (lf 66524279119897)) (node (lf 129757942939812) (lf 140750105575484) (lf 129757942939812) (lf 129757942939812)) (lf 3359035))) (node (node (node (lf 565253) (lf 112159246352389) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 16912449626) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 7010483406417541988374) (lf 1630279) (lf 1630279)) (lf 16040911023)) (node (node (lf 13758505101) (lf 704517) (lf 13758505101) (lf 13758505101)) (node (lf 97318524510375) (lf 936852083230507068) (lf 97318524510375) (lf 97318524510375)) (node (lf 13624729743) (lf 8560036935707285307424) (lf 13624729743) (lf 13624729743)) (lf 8121147479)) (node (node (lf 47830836371475) (lf 138547525812344) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025196665124454420) (lf 6493920524759159963662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788998) (lf 1153049059096592422) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178773)) (node (node (lf 34636696870927) (lf 12080300084) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124558541550665754) (lf 7969669061156398088212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 1153040265822011472) (lf 1908841) (lf 1908841)) (lf 3375437))) (node (node (node (lf 335879) (lf 11543085063) (lf 335879) (lf 335879)) (node (lf 11745468587) (lf 138546787582038) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 828744800982728726) (lf 7047094345) (lf 7047094345)) (lf 141303419347121)) (node (node (lf 3288473615) (lf 16912449541) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 17180680284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 8560145022098342395936) (lf 14027432081) (lf 14027432081)) (lf 1024123)) (node (node (lf 5972893717) (lf 15435874334) (lf 5972893717) (lf 5972893717)) (node (lf 31339772796951) (lf 6789095451536813932558) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696388745191309338) (lf 140749300269104) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3244321)) (node (node (lf 11208532131) (lf 12214517814) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 8560027921910960783380) (lf 68723570860077) (lf 68723570860077)) (lf 893027) (lf 3359067))) (node (node (node (lf 1253509) (lf 1135002772669693998) (lf 1253509) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 846761398985261082) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 1153049058022850582) (lf 1679563) (lf 1679563)) (lf 974899)) (node (node (lf 14027071633) (lf 112159246712908) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 6493929530858903093260) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839151123) (lf 792723700545093668) (lf 5839151123) (lf 5839151123)) (lf 1139548161054703804)) (node (node (lf 50031738740763) (lf 9297996777246626889772) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 8560009904213916385294) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564335777) (lf 1153030368606601272) (lf 14564335777) (lf 14564335777)) (lf 3522861)) (node (node (lf 99517413531813) (lf 12482986042) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576082975) (lf 846758099980615700) (lf 34638576082975) (lf 34638576082975)) (lf 2056431) (lf 3457387))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 12483280954) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 8560145015501272629268) (lf 69823216672799) (lf 69823216672799)) (lf 1126030764565676202)) (node (node (lf 1384601) (lf 918833289090400308) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 1130506871300915232) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 7674566195271317061658) (lf 1679437) (lf 1679437)) (lf 2023669)) (node (node (lf 1812111379) (lf 1035944471454072916) (lf 1812111379) (lf 1812111379)) (node (lf 1080961228892078224) (lf 6789122472035066576908) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 116562394103954) (lf 8560118002699601379364) (lf 116562394103954) (lf 116562394103954)) (lf 14093884496544902529086)) (node (node (lf 12550627475) (lf 126455380754476) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 747675609643401230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 811075) (lf 1044936275599786040) (lf 811075) (lf 811075)) (lf 3375413))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447494) (lf 138552693194836) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 97926090784102505085681668) (lf 6789095455934860443670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301)) (node (node (lf 13624369291) (lf 12483354682) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 846777891659677752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 855768597770256410) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389566517)) (node (node (lf 12147925139) (lf 131950321729626) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 8560117989505461846028) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 1153018272770555942) (lf 134704738771093) (lf 134704738771093)) (lf 3326217)) (node (node (lf 103364831690892) (lf 131953073193006) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717107974313) (lf 936826793993306126) (lf 101717107974313) (lf 101717107974313)) (node (lf 108203214782563847118798918) (lf 1153035866567475262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309885))) (node (node (node (lf 1105927) (lf 1089566) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 16107110512) (lf 11879653541) (lf 11879653541)) (node (lf 15503777987) (lf 8560009908611962896406) (lf 15503777987) (lf 15503777987)) (lf 13577312605488510992464)) (node (node (lf 25840603750411) (lf 737287) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221927) (lf 1044938474623098940) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 6936804522011184791584) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 819738705199775878) (lf 11677319198) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916265447573) (lf 5903633721598635327502) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 7010609521500759752752) (lf 66526426882121) (lf 66526426882121)) (lf 3326229)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 8559982885914686996500) (lf 105016045559963) (lf 105016045559963)) (node (lf 13282196222757367775272) (lf 140751984623704) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3260753))) (node (node (node (lf 598033) (lf 1080958477629521964) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 846753702403866636) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 8560136009401529499670) (lf 15638012103) (lf 15638012103)) (lf 9445818464107210014928)) (node (node (lf 3288604689) (lf 1089662) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688721) (lf 7674485122781442850828) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432137) (lf 8560181050895361425440) (lf 14027432137) (lf 14027432137)) (lf 2056379)) (node (node (lf 10805780631) (lf 954875276826345502) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 693632414114856974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 8560136028093227171896) (lf 68725718605901) (lf 68725718605901)) (lf 3195173)) (node (node (lf 801734203301724323) (lf 12214845494) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12685107381) (lf 7305703368091958116372) (lf 12685107381) (lf 12685107381)) (lf 1007727) (lf 3195229)))) (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 116561923440716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015844192430) (lf 8560181044298291658772) (lf 105015844192430) (lf 105015844192430)) (lf 8389501005)) (node (node (lf 1138699) (lf 98964099989511) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 846766896543399972) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458639373) (lf 7674638252865355120666) (lf 51132458639373) (lf 51132458639373)) (lf 2056439)) (node (node (lf 10403111059) (lf 116556286296071) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 1153009474932572172) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076869) (lf 855774095328395300) (lf 51133264076869) (lf 51133264076869)) (lf 3195139)) (node (node (lf 10805797005) (lf 11543756844) (lf 10805797005) (lf 10805797005)) (node (lf 1515577) (lf 1153018271159943182) (lf 1515577) (lf 1515577)) (node (lf 16443580613) (lf 1153025970828460092) (lf 16443580613) (lf 16443580613)) (lf 3424567))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 16107044950) (lf 3825541159) (lf 3825541159)) (node (lf 13758931139) (lf 7674539171474529533974) (lf 13758931139) (lf 13758931139)) (lf 8523735143)) (node (node (lf 9887797105876965343236) (lf 1135009369739460666) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189349391) (lf 101161714286648) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712331) (lf 1044919782925369370) (lf 1712331) (lf 1712331)) (lf 16980549813)) (node (node (lf 14295441557) (lf 138547525812314) (lf 14295441557) (lf 14295441557)) (node (lf 33538930286629) (lf 1153025967607234572) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098997070630109332) (lf 1153022670817132582) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260685)) (node (node (lf 18144022454287) (lf 9298113871936450363438) (lf 18144022454287) (lf 18144022454287)) (node (lf 101717040857240) (lf 1153040261392826382) (lf 101717040857240) (lf 101717040857240)) (node (lf 128108608413863) (lf 1153049060707205182) (lf 128108608413863) (lf 128108608413863)) (lf 3195205))) (node (node (node (lf 581639) (lf 9060433950) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 1032312) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 7969786155846221561878) (lf 5436416071) (lf 5436416071)) (lf 13577312604388730732592)) (node (node (lf 9961448981879765196806) (lf 15436144742) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 96218744414351) (lf 138001460723774) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513254010118275088) (lf 828750298540867616) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 66527500640313)) (node (node (lf 1253401) (lf 918834384642424862) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 7305586271203111387150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691760790363645214744) (lf 1153025970023153712) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277079)) (node (node (lf 158331889238032) (lf 9298113875234985246772) (lf 158331889238032) (lf 158331889238032)) (node (lf 9224227824150620029082) (lf 7674566191972782178324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15638257833) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 11678048302) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 1130491477332590612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 1153025968278323222) (lf 14564335817) (lf 14564335817)) (lf 9445818464106941382832)) (node (node (lf 10805715087) (lf 112159246434380) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 6493920523659648335884) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948553) (lf 1153035864554209312) (lf 16174948553) (lf 16174948553)) (lf 14020088513050675216444)) (node (node (lf 14563877013) (lf 1135023662652096542) (lf 14563877013) (lf 14563877013)) (node (lf 101717107957911) (lf 6789122473134578204686) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777873) (lf 855785090444673080) (lf 1777873) (lf 1777873)) (lf 3162407)) (node (node (lf 10773132748219717271556) (lf 100063611895862) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16980091061) (lf 1153018271562596372) (lf 16980091061) (lf 16980091061)) (lf 811051) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 131955086458956) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294659) (lf 8560226080294565445652) (lf 4765294659) (lf 4765294659)) (lf 16980517101)) (node (node (lf 9597722763) (lf 12214919222) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 846767996055027750) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 7010591495007622332442) (lf 114912724082829) (lf 114912724082829)) (lf 2056371)) (node (node (lf 14161240211) (lf 9060434006) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 8560081960708442816524) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 8560226089090658467876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3416479)) (node (node (lf 12684845197) (lf 100067235512366) (lf 12684845197) (lf 12684845197)) (node (lf 66524279136297) (lf 1153022669206519822) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443285669) (lf 1153035866433257532) (lf 16443285669) (lf 16443285669)) (lf 3277113))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 15435874394) (lf 7046766629) (lf 7046766629)) (node (lf 14295834821) (lf 6493974572352735019030) (lf 14295834821) (lf 14295834821)) (lf 1974511)) (node (node (lf 11610988683) (lf 13690830855) (lf 11610988683) (lf 11610988683)) (node (lf 25841409253391) (lf 855787289937690684) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027382927) (lf 738678305993293856) (lf 14027382927) (lf 14027382927)) (lf 2023543)) (node (node (lf 1237015) (lf 138546787581957) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1153040261258608652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 8560145025396877279270) (lf 48934106587207) (lf 48934106587207)) (lf 3211535)) (node (node (lf 34636831121423) (lf 102266661453876) (lf 34636831121423) (lf 34636831121423)) (node (lf 1531963) (lf 5903633724897170210836) (lf 1531963) (lf 1531963)) (node (lf 1071984270166769830) (lf 1153035867104346182) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3342661))) (node (node (node (lf 1630343) (lf 9060728862) (lf 1630343) (lf 1630343)) (node (lf 3020251171) (lf 9298194957620464107604) (lf 3020251171) (lf 3020251171)) (node (lf 5973286981) (lf 7010591492808599076886) (lf 5973286981) (lf 5973286981)) (lf 132507191877809)) (node (node (lf 1187857) (lf 1089656) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 1130522267685158992) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 846764697050382368) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 113643491687329514818043960)) (node (node (lf 5972893719) (lf 14227767326) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 1153003977508569102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311240331416) (lf 7969930285327948841008) (lf 119311240331416) (lf 119311240331416)) (lf 3490079)) (node (node (lf 1319057) (lf 102266795671606) (lf 1319057) (lf 1319057)) (node (lf 1548349) (lf 1153009475469443092) (lf 1548349) (lf 1548349)) (lf 16175145129) (lf 3277145))) (node (node (node (lf 1384583) (lf 1080959577006932014) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 140754333892628) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 1153040261929697302) (lf 6107537483) (lf 6107537483)) (lf 958515)) (node (node (lf 11879456909) (lf 1080976069681348684) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 8559955859918876213260) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 1044923081460252704) (lf 6107603027) (lf 6107603027)) (lf 1153060609606975724)) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 7674566188674247294990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712289) (lf 882806688208945208) (lf 1712289) (lf 1712289)) (lf 3326247)) (node (node (lf 99517413499043) (lf 112162668904506) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148527) (lf 828743701471100948) (lf 34638576148527) (lf 34638576148527)) (lf 2056429) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 14227783764) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161600707) (lf 1044916484390486036) (lf 14161600707) (lf 14161600707)) (lf 1941709)) (node (node (lf 10403045515) (lf 100064618856502) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 1130506872374657072) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1153022670011826202) (lf 130305886822541) (lf 130305886822541)) (lf 8389599349)) (node (node (lf 10182981044251920580612) (lf 8926462038) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 7231952416195958210572) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 1153049058962374692) (lf 119311307530389) (lf 119311307530389)) (lf 3211529)) (node (node (lf 12684796045) (lf 116559910174766) (lf 12684796045) (lf 12684796045)) (node (lf 11511025036863824265240) (lf 855762000700489742) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134155989450916) (lf 1153049060572987452) (lf 134155989450916) (lf 134155989450916)) (lf 3391803))) (node (node (node (lf 1155205) (lf 116557158711303) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 1032282) (lf 11342766245) (lf 11342766245)) (node (lf 56630687883331) (lf 7305631311597431685142) (lf 56630687883331) (lf 56630687883331)) (lf 1958063)) (node (node (lf 13758734477) (lf 1089622) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155307) (lf 1130517868296405052) (lf 105015240155307) (lf 105015240155307)) (node (lf 1663119) (lf 7674638256163890004000) (lf 1663119) (lf 1663119)) (lf 8121147447)) (node (node (lf 47832447049751) (lf 8456699911) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 666610816350584846) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788950) (lf 7010591507102250238000) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195157)) (node (node (lf 34636696838159) (lf 12080332852) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550600218) (lf 8559964871516177481748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642343) (lf 1044949469739319376) (lf 66528037642343) (lf 66528037642343)) (lf 3457357))) (node (node (node (lf 598023) (lf 11543830572) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 126451891093594) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 8560117995003019984918) (lf 7047159881) (lf 7047159881)) (lf 132507057660081)) (node (node (lf 5435957263) (lf 16912523388) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 17181925468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712329) (lf 1153025968949411872) (lf 1712329) (lf 1712329)) (lf 1040507)) (node (node (lf 3825475609) (lf 16107044894) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 6936669404126758780942) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584816600607743361050) (lf 1153049059767681072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277089)) (node (node (lf 11476967587) (lf 12214550582) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 1153011674492731412) (lf 68723570810925) (lf 68723570810925)) (lf 1007725) (lf 3391835))) (node (node (node (lf 1384581) (lf 95666572345390) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 137999044804634) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 6789122479731647971354) (lf 13758980291) (lf 13758980291)) (lf 811091)) (node (node (lf 14027202705) (lf 1135019265209892940) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328744) (lf 6789077436038792790028) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107586627) (lf 1153018272636338212) (lf 6107586627) (lf 6107586627)) (lf 1720444884832141422)) (node (node (lf 50031738707987) (lf 112161729380396) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 1153009475066789902) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248755873) (lf 936849883737489464) (lf 17248755873) (lf 17248755873)) (lf 3211569)) (node (node (lf 11611218085) (lf 126456320278586) (lf 11611218085) (lf 11611218085)) (node (lf 69823216705583) (lf 8560136008302017871892) (lf 69823216705583) (lf 69823216705583)) (lf 1958091) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 954865384040333370) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216607263) (lf 1153025968144105492) (lf 69823216607263) (lf 69823216607263)) (lf 8389533805)) (node (node (lf 1646745) (lf 954862085975212084) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 137999447457824) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140421) (lf 720660608948895770) (lf 51132727140421) (lf 51132727140421)) (lf 2056437)) (node (node (lf 1812127763) (lf 1080980467727859796) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 7674566187574735667212) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1153022670682914852) (lf 1744981) (lf 1744981)) (lf 17249050865)) (node (node (lf 12550627467) (lf 131952938975276) (lf 12550627467) (lf 12550627467)) (node (lf 9076626847213796245654) (lf 1153012773601722382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 811043) (lf 140749837140024) (lf 811043) (lf 811043)) (lf 3391797))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 14228111444) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 6936669408524805292054) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584211047)) (node (node (lf 7453250302387237781643) (lf 918836587625283642) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1130506872911527992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 1153025968546758682) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852433461)) (node (node (lf 14295408787) (lf 131950455947354) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 1153022669072302092) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 7010591501604692099110) (lf 134704470204565) (lf 134704470204565)) (lf 3178765)) (node (node (lf 103364428988556) (lf 11677925422) (lf 103364428988556) (lf 103364428988556)) (node (lf 101717107974297) (lf 1153035863346249742) (lf 101717107974297) (lf 101717107974297)) (node (lf 108203214782563847118798886) (lf 1153040264614051902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935))) (node (node (node (lf 122887) (lf 245767) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 138554572243056) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 1153009475603660822) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13577312605488510992432)) (node (node (lf 81604190059559036492267526) (lf 1106010) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 140750105632828) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418185) (lf 7010591498306157215776) (lf 62127843418185) (lf 62127843418185)) (lf 7986667575)) (node (node (lf 83573018345606) (lf 918829986595848222) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716973625493) (lf 6789077437138304417806) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 846773493143404592) (lf 66526426882073) (lf 66526426882073)) (lf 3162391)) (node (node (lf 1297054836638023696) (lf 12080627764) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911276699) (lf 1153006176934510612) (lf 105015911276699) (lf 105015911276699)) (node (lf 13282196226605859799080) (lf 1153049062452035672) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3342673))) (node (node (node (lf 335897) (lf 819750798618968110) (lf 335897) (lf 335897)) (node (lf 11745452171) (lf 846754801915494414) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 1153024868766679062) (lf 14027399365) (lf 14027399365)) (lf 9445818464107210014896)) (node (node (lf 5436088337) (lf 1032199) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 639588119074684940) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 7969930276531855818784) (lf 132505178579145) (lf 132505178579145)) (lf 2072701)) (node (node (lf 12416393367) (lf 112156226453534) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 1153006176531857422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556749) (lf 1153024871048380472) (lf 68725718556749) (lf 68725718556749)) (lf 3227941)) (node (node (lf 1351717) (lf 918834387595395126) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 7674638249566820237332) (lf 12685107373) (lf 12685107373)) (lf 909387) (lf 3244381)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 13690912844) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12819316918) (lf 1153030366190682132) (lf 12819316918) (lf 12819316918)) (lf 8389500973)) (node (node (lf 1006739467) (lf 1135006071204577332) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 1130517866685792292) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 792718202986954778) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023635)) (node (node (lf 12013723795) (lf 1135023663390621780) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1153011673955860492) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076821) (lf 1153025969217847332) (lf 51133264076821) (lf 51133264076821)) (lf 3227907)) (node (node (lf 12684894363) (lf 9298113870836938735660) (lf 12684894363) (lf 12684894363)) (node (lf 31339772813353) (lf 6936804512115580141582) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443580581) (lf 1153029269363392572) (lf 16443580581) (lf 16443580581)) (lf 3178809))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 983126) (lf 7046766631) (lf 7046766631)) (node (lf 14295802051) (lf 693636812161368086) (lf 14295802051) (lf 14295802051)) (lf 7449927727)) (node (node (lf 9887797121270128132100) (lf 102263642112058) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 101163324899384) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027415695) (lf 140747823874074) (lf 14027415695) (lf 14027415695)) (lf 2007253)) (node (node (lf 117110136316053) (lf 9060728922) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286613) (lf 1153029266142167052) (lf 33538930286613) (lf 33538930286613)) (node (lf 9002984002601856041108) (lf 846767995585265702) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293453)) (node (node (lf 34636831121435) (lf 95665565384750) (lf 34636831121435) (lf 34636831121435)) (node (lf 833265998702641304) (lf 1044913185855602702) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135805189808295) (lf 1153035866970128452) (lf 135805189808295) (lf 135805189808295)) (lf 3227973))) (node (node (node (lf 1171591) (lf 131950455947294) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 16912466044) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 792716003963699222) (lf 5973286983) (lf 5973286983)) (lf 141303419363561)) (node (node (lf 11745239183) (lf 16107217008) (lf 11745239183) (lf 11745239183)) (node (lf 105015105904783) (lf 140750239850558) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226405969936) (lf 8560118000500578123808) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 13872496543863466164312)) (node (node (lf 1677910037) (lf 100061598367774) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 7674521152677973508110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601361141784) (lf 1153029268558086192) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3293463)) (node (node (lf 1297054836638023696) (lf 954862085505450036) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 9224227824150619963546) (lf 7969714097152671875092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 132506789404873) (lf 3178841))) (node (node (node (lf 1106053) (lf 954858787440328750) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 846758100450377748) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 1153029266813255702) (lf 15638077641) (lf 15638077641)) (lf 9445818463007429755056)) (node (node (lf 11879456911) (lf 112159112249420) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 6789068428839538032652) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948497) (lf 972865486616985632) (lf 16174948497) (lf 16174948497)) (lf 14020088513050138345532)) (node (node (lf 12416458905) (lf 8053768222) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091751) (lf 6936696425724523053070) (lf 105015777091751) (lf 105015777091751)) (node (lf 2105561) (lf 8560145035292481929272) (lf 2105561) (lf 2105561)) (lf 3211559)) (node (node (lf 10773132750418941878276) (lf 100063611928630) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980091053) (lf 7010591491709087449108) (lf 16980091053) (lf 16980091053)) (lf 614443) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 13691191372) (lf 100617059360931) (lf 100617059360931)) (node (lf 13356277955) (lf 1153035863748902932) (lf 13356277955) (lf 13356277955)) (lf 16175177933)) (node (node (lf 10403029131) (lf 954863185486839862) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 1130522264866586662) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 7674674281662374150170) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 126452897726550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1153018271025725452) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 1153035864822644772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 10805747853) (lf 7527091332868290822190) (lf 10805747853) (lf 10805747853)) (node (lf 66524279136281) (lf 7674692289463813898254) (lf 66524279136281) (lf 66524279136281)) (node (lf 134156258181316) (lf 1153040264479834172) (lf 134156258181316) (lf 134156258181316)) (lf 3309881))) (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 16107044954) (lf 3825606697) (lf 3825606697)) (node (lf 14295867589) (lf 6789122477532624715798) (lf 14295867589) (lf 14295867589)) (lf 16175194287)) (node (node (lf 13758472331) (lf 13691314252) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 882808887701962812) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712271) (lf 8560027928508030550048) (lf 1712271) (lf 1712271)) (lf 8523817079)) (node (node (lf 47830836387863) (lf 138547391594616) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 140746884349964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 1153025969352065062) (lf 48934106587159) (lf 48934106587159)) (lf 3244303)) (node (node (lf 17044242358287) (lf 112162266251316) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638710399003) (lf 6493929535256949604372) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108013067185733798) (lf 140750776664134) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3162439))) (node (node (node (lf 139271) (lf 11543085061) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 1135023662652391508) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 7674674279463350894614) (lf 7047028805) (lf 7047028805)) (lf 141303419347177)) (node (node (lf 1140973581) (lf 983047) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 138002668683344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712333) (lf 1153024869437767712) (lf 1712333) (lf 1712333)) (lf 13872496543862660726840)) (node (node (lf 2214797333) (lf 704542) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 5903651735997144842254) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696388745191374922) (lf 1153035865627951152) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3178785)) (node (node (lf 1335331) (lf 112162400469046) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 7674584206371291693076) (lf 33539064504365) (lf 33539064504365)) (lf 1080992019110232232) (lf 3293529))) (node (node (node (lf 1646727) (lf 1080959577141149742) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 846759199962005526) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521091) (lf 1044917583902113814) (lf 6107521091) (lf 6107521091)) (lf 974947)) (node (node (lf 14026940557) (lf 1080976069815566412) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 1153002877862707212) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 140748226527264) (lf 6107619411) (lf 6107619411)) (lf 1153060609606975676)) (node (node (lf 50029859659795) (lf 100067101294636) (lf 50029859659795) (lf 50029859659795)) (node (lf 135802102669463) (lf 7969714093854136991758) (lf 135802102669463) (lf 135802102669463)) (node (lf 2105505) (lf 8560172056890246201400) (lf 2105505) (lf 2105505)) (lf 3440941)) (node (node (lf 11611185315) (lf 116560715481146) (lf 11611185315) (lf 11611185315)) (node (lf 34638576148511) (lf 8560117993903508357140) (lf 34638576148511) (lf 34638576148511)) (lf 1941707) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 14227816532) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14161633475) (lf 140747421220884) (lf 14161633475) (lf 14161633475)) (lf 1941677)) (node (node (lf 11476787339) (lf 12482723845) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 1130517867491098672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697860) (lf 7010609509406131847194) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121131093)) (node (node (lf 83418980840614172431630340) (lf 138547525812310) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388643) (lf 7674674273965792755724) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 6789194543922755797030) (lf 117112149942421) (lf 117112149942421)) (lf 3227913)) (node (node (lf 846764701211852940) (lf 11677646894) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94300641405253634983526424) (lf 1153025967741452302) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 134156257886372) (lf 1153029269497610302) (lf 134156257886372) (lf 134156257886372)) (lf 3440955))) (node (node (node (lf 1220741) (lf 8926183431) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 131956831289446) (lf 11879653543) (lf 11879653543)) (node (lf 12027736542807803314182) (lf 7674566193072293806102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1974385)) (node (node (lf 7527046280383705464964) (lf 1106006) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 972880880249536572) (lf 97318524510351) (lf 97318524510351)) (node (lf 1630351) (lf 792721501521838112) (lf 1630351) (lf 1630351)) (lf 8523800679)) (node (node (lf 84022336846697872777953286) (lf 9060728952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 8559955861018387841038) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 828759094633889840) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227925)) (node (node (lf 10551816850933027127318) (lf 126455917625396) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 94905178115550791936065562) (lf 1153003977911222292) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642313) (lf 140751447752784) (lf 66528037642313) (lf 66528037642313)) (lf 3178833))) (node (node (node (lf 204805) (lf 918828890909671468) (lf 204805) (lf 204805)) (node (lf 12550774955) (lf 138546787582042) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1153022669743390742) (lf 13490512069) (lf 13490512069)) (lf 141303419314353)) (node (node (lf 2214731789) (lf 16912449543) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 5903597691702104670220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974481) (lf 1153029267484344352) (lf 1974481) (lf 1974481)) (lf 1007707)) (node (node (lf 5972959257) (lf 983070) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 7010456380421731205134) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388194831515674) (lf 7010609525898806263864) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293473)) (node (node (lf 12013838499) (lf 131953610063926) (lf 12013838499) (lf 12013838499)) (node (lf 1423171021246464044) (lf 7674593213570546450452) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 893003) (lf 3440987))) (node (node (node (lf 1253521) (lf 837768495663366196) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 140747823931418) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 6936696432321592819738) (lf 13758980235) (lf 13758980235)) (lf 811059)) (node (node (lf 7674638256168252850316) (lf 1135019265344110668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 1153003977374351372) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586579) (lf 6936804524210208047140) (lf 6107586579) (lf 6107586579)) (lf 14093884496544902529086)) (node (node (lf 50031738707979) (lf 116559775957036) (lf 50031738707979) (lf 50031738707979)) (node (lf 135801968320663) (lf 738668410388643854) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248690337) (lf 8560226100085774745656) (lf 17248690337) (lf 17248690337)) (lf 3244337)) (node (node (lf 12148088997) (lf 131953878499386) (lf 12148088997) (lf 12148088997)) (node (lf 69823216705567) (lf 1153024868632461332) (lf 69823216705567) (lf 69823216705567)) (lf 1958059) (lf 3375473))))) (node (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 1135009369000951866) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 7674737328758622568468) (lf 105015911309487) (lf 105015911309487)) (lf 7584194637)) (node (node (lf 1646761) (lf 954862082686615559) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 140748226584608) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 8560009910810986151962) (lf 44535388872717) (lf 44535388872717)) (lf 2007251)) (node (node (lf 10134659219) (lf 1080980467862077524) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7969714092754625363980) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076883) (lf 846766896073637924) (lf 51133264076883) (lf 51133264076883)) (lf 17249042672)) (node (node (lf 102264984453258) (lf 11543707692) (lf 102264984453258) (lf 102264984453258)) (node (lf 9076653869361651826838) (lf 7674638246268285353998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906709701) (lf 1153049060304551992) (lf 15906709701) (lf 15906709701)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 737366) (lf 2751782949) (lf 2751782949)) (node (lf 11953868501719538221060) (lf 7010456384819777716246) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8523751535)) (node (node (lf 1155085) (lf 954865384510095418) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 882806688678707256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027648652) (lf 1153035864151556122) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2072821)) (node (node (lf 117110136283283) (lf 8926462042) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286643) (lf 1153024868095590412) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098997070630109380) (lf 828753597075750950) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195149)) (node (node (lf 103364831641740) (lf 138550143057966) (lf 103364831641740) (lf 103364831641740)) (node (lf 833265998702641304) (lf 972855591012335630) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 131407277777095) (lf 1044939574134669374) (lf 131407277777095) (lf 131407277777095)) (lf 3547567))) (node (node (node (lf 188423) (lf 1105950) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 16107159664) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 8560036930209727168534) (lf 1646665) (lf 1646665)) (lf 13577312605488510795824)) (node (node (lf 9961376916589078724614) (lf 15435874309) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131404458762415) (lf 140750105829436) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 7674674284960909033504) (lf 62127843418129) (lf 62127843418129)) (lf 16577781943)) (node (node (lf 100065759912070) (lf 12080021534) (lf 100065759912070) (lf 100065759912070)) (node (lf 134702591025301) (lf 6936651389728249266190) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865737) (lf 1153024870511509552) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 1297054836638023696) (lf 9298077846437966217268) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911211163) (lf 6051252713483388846100) (lf 105015911211163) (lf 105015911211163)) (node (lf 16175145191) (lf 140753058463836) (lf 16175145191) (lf 16175145191)) (lf 3375445))) (node (node (node (lf 598041) (lf 837765197128482862) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 137998239498254) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 855766398747000854) (lf 14564270277) (lf 14564270277)) (lf 8892402629997261095088)) (node (node (lf 5436219409) (lf 1106046) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 1152999579327774732) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948557) (lf 936836689597956128) (lf 16174948557) (lf 16174948557)) (lf 14020088513050675347548)) (node (node (lf 14563877015) (lf 1135019264605519902) (lf 14563877015) (lf 14563877015)) (node (lf 93696104703966975552176150) (lf 6051252710184853962766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1567303803656110156) (lf 7674701319752812838968) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3260709)) (node (node (lf 88253503491431971867082756) (lf 9298077847537477845046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091067) (lf 7969786154746709934100) (lf 16980091067) (lf 16980091067)) (lf 909355) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 13690945612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819316910) (lf 7969930269934786052116) (lf 12819316910) (lf 12819316910)) (lf 7315497005)) (node (node (lf 1812045835) (lf 837769595174993974) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 1130522264732368932) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1153018271965249562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023603)) (node (node (lf 14161207443) (lf 116556688949255) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 7674638245168773726220) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 7969930278730879074340) (lf 48933972254741) (lf 48933972254741)) (lf 3260675)) (node (node (lf 10403094669) (lf 1135001672419557420) (lf 10403094669) (lf 10403094669)) (node (lf 31339772813337) (lf 7010591488410552565774) (lf 31339772813337) (lf 31339772813337)) (node (lf 15637979301) (lf 1153030368875036732) (lf 15637979301) (lf 15637979301)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 16912449622) (lf 3288670245) (lf 3288670245)) (node (lf 117111747322053) (lf 1153006177068728342) (lf 117111747322053) (lf 117111747322053)) (lf 8523735087)) (node (node (lf 9887797121270329483268) (lf 13690830853) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 140749837197368) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712327) (lf 1153049058291286042) (lf 1712327) (lf 1712327)) (lf 2007221)) (node (node (lf 14295670933) (lf 126452897874022) (lf 14295670933) (lf 14295670933)) (node (lf 31339638464533) (lf 7969930265536739541004) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 1153024869840420902) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326221)) (node (node (lf 18144022421519) (lf 95665565417518) (lf 18144022421519) (lf 18144022421519)) (node (lf 101717040758936) (lf 140747018567694) (lf 101717040758936) (lf 101717040758936)) (node (lf 1108016365787996358) (lf 140750642446404) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3260741))) (node (node (node (lf 1237127) (lf 138547525812254) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 9298194953222417596492) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 1153018271696814102) (lf 7047028807) (lf 7047028807)) (lf 132507192074417)) (node (node (lf 11745222795) (lf 16107233392) (lf 11745222795) (lf 11745222795)) (node (lf 105015105872015) (lf 1130517868967493702) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271052884082704) (lf 1153022670414479392) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 13872496543863466164280)) (node (node (lf 2214797335) (lf 12482723870) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 675618015605342222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368585) (lf 7674737344151785357360) (lf 14564368585) (lf 14564368585)) (lf 3162395)) (node (node (lf 158331889188880) (lf 98964502921268) (lf 158331889188880) (lf 158331889188880)) (node (lf 9224218816401005428890) (lf 720657310414012436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 132506789404841) (lf 3211609))) (node (node (node (lf 1187975) (lf 954858787574546478) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 137998642151444) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 7969930271034297679894) (lf 15638143177) (lf 15638143177)) (lf 974965)) (node (node (lf 14026940559) (lf 112159246467148) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 7674512144379207122956) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 8560262115688654241824) (lf 1728595) (lf 1728595)) (lf 114852565098911132447113276)) (node (node (lf 14563942553) (lf 138546787336222) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091735) (lf 7010483402019495477262) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777825) (lf 1153025970560024632) (lf 1777825) (lf 1777825)) (lf 3227943)) (node (node (lf 95119098552483) (lf 1135007169977729078) (lf 95119098552483) (lf 95119098552483)) (node (lf 1135011022429913260) (lf 7674674278363839266836) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 109412288176133264657432618) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 138552156323916) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713411) (lf 8560262109091584475156) (lf 13624713411) (lf 13624713411)) (lf 16175177901)) (node (node (lf 11476770955) (lf 1080963975053443126) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 140754334040102) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 828747000005984282) (lf 114912724033677) (lf 114912724033677)) (lf 1126035163149123762)) (node (node (lf 1220629) (lf 131950321729622) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 6936804511016068513804) (lf 12148170915) (lf 12148170915)) (node (lf 102762974708232082422267924) (lf 1044925280483508260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3383707)) (node (node (lf 12684894357) (lf 102266258800686) (lf 12684894357) (lf 12684894357)) (node (lf 66524279119913) (lf 846754801445732366) (lf 66524279119913) (lf 66524279119913)) (node (lf 134156258181284) (lf 1044938474623041596) (lf 134156258181284) (lf 134156258181284)) (lf 3326265))) (node (node (node (lf 303109) (lf 100064484048903) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 983130) (lf 7046832169) (lf 7046832169)) (node (lf 7822338331541218279556) (lf 6936696430122569564182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958119)) (node (node (lf 11611021453) (lf 14228185172) (lf 11611021453) (lf 11611021453)) (node (lf 61026049777679) (lf 891816086956720188) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663175) (lf 1153011675298037792) (lf 1663175) (lf 1663175)) (lf 8121147495)) (node (node (lf 30238650327059) (lf 138546787581959) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568007182266614972436) (lf 1153049057351761932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 1153035864956862502) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 34636696870935) (lf 116560312827956) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665770) (lf 7674521155976508391444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108016365720617126) (lf 1153049061244076102) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342663))) (node (node (node (lf 204807) (lf 11543814188) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 138546787336278) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 7969822184643240591382) (lf 5973352521) (lf 5973352521)) (lf 132507057856689)) (node (node (lf 2214731791) (lf 1106040) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 140754334449752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 855771896305139744) (lf 16174948557) (lf 16174948557)) (lf 13872496542763149099064)) (node (node (lf 3825410069) (lf 737310) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 6493947546356924235790) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374874) (lf 1153040263674527792) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3211553)) (node (node (lf 2617548835) (lf 116560447045686) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 738671708923527188) (lf 68723570860085) (lf 68723570860085)) (lf 909421) (lf 3342681))) (node (node (node (lf 1187973) (lf 95665565057031) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 1130517865746268182) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521035) (lf 140747555438614) (lf 6107521035) (lf 6107521035)) (lf 974931)) (node (node (lf 11879587985) (lf 112159112495180) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 5903633720499123699724) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 1153049058693939232) (lf 5839151171) (lf 5839151171)) (lf 1153060609606910140)) (node (node (lf 50029859659787) (lf 102266124582956) (lf 50029859659787) (lf 50029859659787)) (node (lf 100617327796375) (lf 720654011879129102) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248755921) (lf 1153029269094957112) (lf 17248755921) (lf 17248755921)) (lf 3457325)) (node (node (lf 12148056227) (lf 12482953274) (lf 12148056227) (lf 12148056227)) (node (lf 69823216705591) (lf 1153022669609173012) (lf 69823216705591) (lf 69823216705591)) (lf 1941675) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 945866985711370435) (lf 1153049057888632852) (lf 945866985711370435) (lf 945866985711370435)) (lf 16980484301)) (node (node (lf 13624270987) (lf 12483338298) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 1130522265537675312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936861435992506508) (lf 846761398515499034) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121131061)) (node (node (lf 10182981059645083369476) (lf 9060728918) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 7969822179145682452492) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 792724800056721446) (lf 134704738771141) (lf 134704738771141)) (lf 3260681)) (node (node (lf 87971266199692) (lf 11677679662) (lf 87971266199692) (lf 87971266199692)) (node (lf 11511308765289750265880) (lf 1153029266276384782) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892455) (lf 1153030369009254462) (lf 1892455) (lf 1892455)) (lf 3506491))) (node (node (node (lf 1351813) (lf 8926461959) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 138553901154406) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 7969714098252183502870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722695729)) (node (node (lf 1171471) (lf 737285) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 1130522266342981692) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958031) (lf 8560081971703559094304) (lf 1958031) (lf 1958031)) (lf 8523800663)) (node (node (lf 84023517438318590189256710) (lf 138547525828732) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 1153002877996924942) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 8560118009296671146032) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 10551816850933027127310) (lf 131953475846196) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 94905178124557991190806554) (lf 7674539170375017906196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642281) (lf 1153049061915164752) (lf 66528037642281) (lf 66528037642281)) (lf 3211601))) (node (node (node (lf 204817) (lf 954857687928700972) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 138546921832538) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 7010609507207108591638) (lf 14027399367) (lf 14027399367)) (lf 132506789224625)) (node (node (lf 3288473613) (lf 16912539772) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 6493893502061884063756) (lf 1450033) (lf 1450033)) (node (lf 1712273) (lf 7674737335355692335136) (lf 1712273) (lf 1712273)) (lf 1007675)) (node (node (lf 5973155865) (lf 16912449566) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 7305604285601620901902) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294605) (lf 7674692312553558081592) (lf 51133398294605) (lf 51133398294605)) (lf 3326241)) (node (node (lf 11476983971) (lf 12214796342) (lf 11476983971) (lf 11476983971)) (node (lf 1423205656064114740) (lf 747678908178284564) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 892971) (lf 3490139))) (node (node (node (lf 1384593) (lf 12080685108) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 828750299010629664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663171) (lf 7010483408616565243930) (lf 1663171) (lf 1663171)) (lf 679987)) (node (node (lf 1204243) (lf 112159246762060) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 6789095450437302304780) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 7010591500505180471332) (lf 14295916739) (lf 14295916739)) (lf 1720444884832141374)) (node (node (lf 10404224882845061103626) (lf 11543429164) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 7010591510958326464662) (lf 1153011674090078222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140751985574048) (lf 1153035866164822072) (lf 140751985574048) (lf 140751985574048)) (lf 3260721)) (node (node (lf 12148121765) (lf 12483231802) (lf 12148121765) (lf 12148121765)) (node (lf 34638307647519) (lf 7674701299961603538964) (lf 34638307647519) (lf 34638307647519)) (lf 2056363) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p27681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c7e068809d013f027c3014d379a72190469b4f1d9ab6355c3658d409e3729144d382e113113c66222841b0d2d3c5e0d381a1012a02f278ac62b0b493c4e026805105ad297e36e86db14bd3c4612e83e503160a8a787c04f00a20e22786cc85188206d45bb4f0b8c661c5e26b86688d871b6438b42058b0218b436182049e130fec7844205840a1692784c62f0dfb1b6437e46e98db21ba23bbc8030eed3c1e6848bfd065e3592782c03b0082139c2534f03840a3492375c6d90dd5378612b8de09c6b18cc26e86688f3313d42ab46fd8dd238d437e47178e2e1e62780c6df04ae0fcc1db4ef3807600fc7794eff807600fc177825905413bf62fe86689dbb3b740354efb80d63b740574ef98c6613743314ef78c6a098c20382dc9de709747794ef58c6216c2779c3e505491cc602288170e62031a778c16707093bbe37182c5081d3bb64a7840313a53bae31585a28e3b203438e806a9dd31f140e387a50ebd3b9e2688ebb9d7601aa4a1c94307f6253a75fc06b1d7e079a772c16501111f363e68745902e1d12403c81f100e1a02771cee312ee0f5c4b94ee387b20f6c4d9471f8e3e01aa766c1c71d9a1d22770c7cf0e77206439d4edf88a6153276ecec90e353b6e3ac81ce9db3040409f4e2982ce050a393ce290e4d3b5e27680889dab29341fd89a68f1720543c54809902a20243404785903e1e123e8c80d0fa13b4e3aa8ed1902e1cc2767c7d11d9b20343ac4ecb8f7e3b2640c87269d8f05bc07b80889d8b03e40444ec3816e0a8a760c781039e1f9c3ae4ebf8ec61c6a38fc71f02361fec39f4e2f80d638bc3e94ebb9d761c7275ec7d11d7720343e04765901a1d9275cc0ef01113ade0b880889d6b18d416c4dd39ba61a842ee86e69b9b1b846e64ead87763ab42ae453187120e040858165028914a629486870a613ace20d84150a4d37661f28dd89d63063466b4eaf86460c8472d4ead8f421e9c3f04eab8dbe0fdc7374e3b8dc238ea3e5c8150f953aa607d80889d4f1e9c3d047ed90061fb271ec6df07ee38f2414c6df061a0fd41db46fd90521e6436d86fd0cf20eda752cdf510353a8e32282df05a93a8627a85549d3f1b7c0bc85589d3b1af431586fa9d37086c16b4e558ce2395274cc429005d3a5e12483b09d2b135c2604e9388f21272748c46901111d3e40b874e9d1f1d6c746ce2f00d53a2e3ac8791901a1e42744c2470ba93a1e3ea87958fce1e52742c4f50a753a0e30a86629d03189c3ec47f98c4e1bea2f7c7f90bdd207631a82d48e271c4c40e4e4d8dba11cc3058e4c8e2f1c5c40d86e89cff098c3014e7d886a127273dc6e50e0d1f6636e86710fb23952732ce650f9539e634486950a5539de29f852a9ceb09741f280bb05451f663ec86fb0e2e19bc40d86e69ce720ac3ec4e558dba15642ab85e51ca91c0636d87009ce31aa437a4e6f8d821bfa338c6d9105220b438b871310361f6c2ac85570bba19c43734e6d82160522735c4ff0a0200ba17fc24b05f10bee17f807f05f539a631786db0d82100437e4e678c66180a732c815105d11fe240847f005d398e36d86e71c86398636d86bd0c561bf2728c4791ca1397e120823b0b2d1f7e1d586fa8e2b1c543ef4e5d903e1f6a72dc47d08f600ba72cc6fb1be737cc3ed4e578fd620ba72ac6770df51eee40187ba9ca7373c3fe4e518c463852727c4f30abe1552726c82d0e261f6c41487171036158c37386710aa9392e3138e498db61bf2723c6a70c32165a722c61d1c29390e71a88288fd720543f54e4181e60c0271fc0bb054938f618683b68df71b6c37d4e3b8d521bca3dcc555091e1f6441587b89c7305c41d84e378fb238d6415881a9c67041c0984e3180a2087431c8e009c5f1fec38f4e2d863e1a5c0878382858701442d482c3043d0d560208099092a02f21a5c34b0d120d52715c73b1c5320643ab4e27862a0f226e5c6c71b952dd60ad815f16e938962ba85730cd1388e7118cef08b23392711c45b08ae33a2710c03d02d2022270fc5ab08c6382270ec1d90402386e357834e8f370f643cd4e1983be09aa70bc4b71c2e111425784150939385e22e845f09393856371825d0c05384e31b84790c05000600780010a22108a708c229046e32e2704c0511c11383e028823f0111383611a839a9c17020403f806f1c13088401684449c0f014c23180889c0b33dc701c64119d51d8e40c87629c0308ec02881d90441340e11d82411a0537fe6fe8c9103162c5a6fec199031a2bfa3dac8170f69138e27180889bf71b643cc879f0e2e1c5440d87df0aae156433885dd0ddd1c0e36d86c108061c0a6fcc46d011137de2ec85df0d020edc40488150f3937d641587989be71c4c4164df1862a0d4a6f7c2df04f937b609781a09bd705e41df4de9886a16726f1c6a30c1a0f6c3744ddf8db637a23cdc6db1bc61c5c40d8ddf0f361c4c4168de98dfe1c0433785d70dd1377e1dc86731bbd379e4168de5903e1e6a6f1c6db0f3220a41dc86790dfd378618483b69bbf0eec2ef86e89bbb11a42ea4ddb8db61f643ed87170e26206c41686e70bae1bea6ecc25d0799375e18d84108fef1b6c31782510dfa0eae2f7882d103e1fda1d4c3ab01060ea26eac69b0c161ba26e9c6dd09e615842aa4dd18dba05e41dd4dcf905620a26e6c6a90df1372e31c821b0b6d372603e80830605) (q (ReplayFast.packedGroup 6 0x1b8c1318f7a9fbf0c6c7ef4ff382c6051a7f8c1191fdf1cec3a34fed8c5e39225b7c1b516dd3fae3c383349fd30f4419181489f5b098c7d64fe784663a327f2c69b0dd514ee278853a9e431a847904fe38e561cfa7f0c07d06013f7e203826307a13f7635a86fe9fb720cc7e446ed8c161bb27ecc5e50aa93f5e18383649fab09741f283c89fa720cc41287010dfe175c33786e69fa304ec1b24dd184ae37427e7c3fd13f93f3618d86969f971ad47d44fc38fc21c5475388331f853f2620187f09f8f17b41df4fc5880a1bfa7e1c3fd0e021bfc2f38679077d3f062028fbe90070f5c4014fbf8c5e1c027dec6a10dd53eee35b880890170fe412b880a9f7309641514fb784b2180a7dac17907793ece27985569f6307fc1a94faf87c60c547bb8f969f5b0f8c7134f9787c63e5a7c3c12f1f0d3eae23f86029e571abc7954fa98dce390c37f4fa78bd215527ccc6a30c1a3e627d2c60d0dcd3e8e0ff834a8a7704ec2a0853a9f4315042894f9f8c163c926edcddb1ca93e760b081429f3707fc2cb4f9987b61bba7cbc31507953e5633886fe9f271c8440d4e8f9d1e07127c8c167028d3e3e2dc85969f1b178437d4f8b8d6204bc2954f898d5a14aa7c3c6b1069d3e160b683ae9f070c541a74f3987ca3ce214bc2970c053e060b181429e8f13c47a34f7f8e761c627bec1ff0c3a16727bdc63b0c053de61e1840c9eef0f3c13184109d773aec2664f758e2a20cc37f4f738d6a1a6c7b24f71905a1c4c3734f6f84ba389a7b6c2671ed709a47354f5f89e63d7a7b4c419086d3d9e31180bb09453d966ed85550bba17943738e430df53d8e35288089ebf1a842b088151bb615544168f5e9ccb399429d4f619b9e15547afc5e50df53d5e2dc84390b5d397e2d785b50be218e472f8f5704393d762dc8f5b8a7e1b327acce430dd13d5e0ec85969d3304bc18b8e990a5d0ee63748ea507713d560e9857e9ea706a46354f51848208727a7c10b02893d3638a88331d393d2e72e85549e93108c3d2806a9e8f150429c4f458c321a9c3794f43902e1302218c61b086216527a0c80710593cfe04d80d09e7b1c4c4084f3b82ca050a79cc25d079d3cde12685d49e6b0f8c1e74f338f021c6a798c22d0e393cbe13183c89e5b3c942ac4f2b83fe0d32794c82d1cba1fa2792ce370ddd3c8630686ee902b397438988149e3f1ab42ca4f1589aa3c3e23c8efb8c3639f2775c60b0dcd3b6630d86ad086a1652756c6191c753a8634d8e6f8c16158c7278e370dcd393e27a85631c7f11cc2aa4e1d96f606c45a94e178216050a6fdc4730ab137de3e58538856710542224139856617ba09ac13502721c243884deb8a821b323f4c4730fd137860258f249ba7012c790482b80663bea40fc6df1d591ee636e87b8903309546fd4817809a3c7a298cf0f0a61205636c8dd2902700fc70e45db8bb637da406c0531c2d202e36f8dea900b160478a48038dbe3782400c0471db11fee2c08eea8f331b6c3cc47f58dba3a823f9c6231c7d1fc636d8e6e8fd31b747274119806a04622d1c5810b4507a601b81e883d700dc0f541e7806e079a212c0390849108e01c8422884f00e421340ad806602b2054c033015102ae01980aa815f00cc0574141808e050209fc047027d04f6023813c823b00d408e40c5808a0312064c0450191031e02280c681970114065420980920822105c0490415081e0248206841f01241074121806a04820f6c03703d90836024820c823f00d408f411b806a046a21ec04b087910fe025843e8dff1b6c37f45a58b021692390c82b0e411c3e3fd870e8f5f1fec3d747678ff61d9a395c7fb0e551f0e3fd87f08eff1fec3bf47ad8ff61f0a386c80d0e191e9e40687ac8edf20343b74749901a1d2239ec80d0e791e263d387888ef31e9c3bc47538fd21d4a2f7c8030bdd1f9e40188008f9320544094787902a1e1a3d9c8150f911e963d287b28fc71e943fa47d78f4a1f5a3e2c7a50f891ede3d287b68fb71f9c3f947a38fce1e8a3c0c7e70f011dc63f387708ed31f9c3b4470b90321c2a3d5c8190fc51dae40c87aa8ea320643a84709902e1c22391c8170ed51a0640586808e432014340406b8e4601aa38dc72100d51c6638d806a8e231c6403540138e22004a387c70f00251c3638680128e171c2c00947a18f421e9c41a8e4887770ff40bc83b90cfe1b6c1dd85ed0cf2179c724882d103e1f6c2ae43b78dbe0eda1dfc6df077d0ee636f83b8877b1b7c1de46e78db21b9a377c6d90ddd1bb636c86ec9bab1b646ea45598dba15622aec6dd0ab9155636e85548aaf1b742ab455b8dba156a714c04f1c513c2e30a8f0a9ceb188c73a4f058c2a3c126ecc6e31bb10b0e11e82c29c6308ec7184e718dc239c2719c03d1c6539b60278e6c9c4f1b8c7134e1f8482387a681c23f1a050876028821c843f014410f422180a20882222c0530889088e028822287a31b8c1e846f58dc21bd20a2c04f028905260278148828f013c0a340d1809a034205ec03b017904c601e81308287013c0a14201807e080221bc041086d0f2637183c887971b8c1e543cd8dc60f321e7c6e3079d378e36c8de28df31b8437c46f78dc21bda379c6e10de5297e36c8a5e9dff185c77f4dfb87b205e46fd8dd09e4f09d41388b0c8e131c240094f2581ce3c82791c0e301ce331a790c44b1dcd) (ReplayFast.packedGroup 6 0x430441ec61d0b29106e0248b8500962e84534883d044200a4443841b0285221e356858a907b012c5d080870106111401581428a5b162c3588049170a012c5d08a6911aa14b40b2816708362e4c5d585ab0d962ec2296c52d0b161ac40248b8500962e8453490c3107920ee2c5850500ae016c0b3854d175514b641d804b1742118c5d8846117561174042858b0d620c942828049170a001402b8059167e14b408e85010e82050c3ca835706e640cc5c9483b825e162e41d86af00962e842c588771755162e7198b3f00922e1449d8373172620ec443850f0b162e7a443c887065e2dfc2c68bb10d96242a2c5ce33167e20ec2c5888b176124ee49d8bab00962e840248b851c3e2ec4704814302c2059459f8b930d96242c2868bae9c1320ec0838b3f0d5e222e41d8049170a41545c986cb1216222c287832f173e164c5bf493b809621dc5d0483b80962e8441d887782ce20fe2308552907b050c015906d0b5a111241dc049170a20ec11f8241172624ec5d5483b80922e1443b8b7b107a20ec5c98049170a0dcc0b183ae907b058c1bc814690770e2c43b8b7b02c601245c2804b174229a441d883d0286382c2d6906c907b058c1be8e08907721dc5bd81631756013c8648089107a20fc2a0883aa1932eac0258ba108c624ee49d8bb0a18b00a40a1493b8d9623520e6c1cd0eae1cec08c4877975601245c2804b1742015402b8059218a16ac2d68bb121920d5c1bc837304362e745c986cb073e21dc49d8791080a1d640e650c994d2431e8368148a18b01245c2804b174229a415990c51c02387c2cd50c58836430e1bc837d06e6382671681448837021404184451c12106c813c37d204d38ce0b08e32a183076410050bf86361b1c1c150bd8642099c1e450bb8b6e3d442d750b98b3a091c2ca50b78c3610ac2ce50b58c460a92250c0f301f61282859c0eb1e7d42c632d86530c0542be27a855ca15b09340b683b0a1571b047245077a0ee203a854c80f0da13e7e72785631f3d19b67ac86fa8cd719b42f8866aa14f18542738662a14b058c0a250a39c6e156a850c6e71e7b3cf4366509f860e1b14390509d8052087284dc165028d426635f86fa9db71c7476d50978c3a0a8a7e6c6e31f99425641787c90d99400e12d825f200537a63568de8a127090c17c477b81be0ba40548ec90ef5424672485e7076d14263c387c910120cd428486d0a11f0c6c1e4508d8b8e18c4331508b9ffa3922844c3070e41421e1898696a10b09541db508383b208727b5c69520d23dac1e7508189aa3a4a1a4c3490a5141fe0ff861d053d41f654f882ea0f7373c72450798632048c1a750779b9e1bea83ac6a307ae1ba2839c4350a5d3e6e30e8f9aa0e31a84373506f856a081a836c10f021a1a5a820c4790c764102835c1670289129e2f885fb0941127e25385f5093d3ba60728ee9099541a61908267079d419e08c90658736418e3ca8740a0c31124209811b207e108a82fc5a1041141760fa905b8c3a165a82cc0e50f82132a82bc003015541560b2823f06e60eb2829c03301c21c42828c0dd0066011c080871ea09f17dc30084a2a09b0d14098504b8d5e1672816d02d0ec14126211872f8f4a1cba7f0c0831fc1411e09e8011040d4116341868d0a55410e2f885fb094541063118fb6a07f1e943a1503d81221cc281dc44f0e3940e63638639043616c281bc5f50c020a7a81ac6ab0df1126624984990c050e1e1188037008e0544746437f870e1a3c1bf50338d960e72818c5190a3e1a5a817c479094540b6391820895a303a4568502b84da0802088c1110d2d1cb6080811a83cf019c031806903ce1da43a0872d0232002c054502380ce018c0068011204540a61ba836b0d2d409e1bb8696a04b1da43965023815240867f1811aa03f040c08d501d8e8e1cec08d501b83d6406610590178e461d8280ac7690e81404e1af81d7041540467648732a0070c6401740c9811a032233ac6750cfa3fee7248ff59bce0eda748c1af029e29ac08287350e9204fa712c0411d21378622b80e51dcd2da637186e115a73b8c4e1898907aa2802568c09301790336066840e959f11e47b34a9f8f921b3a54ec98707b227fa54ac5d71c912036390880e8cf319e41db475f8c2a135c319875f0cce403426b863308f2130426b86330c2a1d7c333824908f2203454a83af00fa3fec371840c952b0dc41b68ef48ebf11e430a84d70c661d7c26085c710192a3e082813c951b036406b8cba94ef05a41a183b094d7024406344cf81ca036c5b444c98992018c267475f897a013412690070cba135c30a84791fea120c319863d0ebd263e0b483528ebf400c37185ff0d221a4c206840f1c4a0db406680cf0946127423480891c42052c1d2858f0856078c01780ff022a064c7b3875f15a22b4c54a8a8f153e08a401b8de08ebf1b8c370875f15762a745678a77151a3b8c29b8271131d1d7e22b84c90f821f1439e875f14d603940e74a6b950a29ac807c50d0235400e301809d059a400a806c0ed058a3bbc40b500b8ed21c6a804c36f028d171638d87db0b89401e1b78165075d401630686a10dd1400e06880e90945273634e869f1399400679e86ea9fff1af47308e570ff50ace22e82b29ffb1f244174ffb8c060aec2058e1505f13fe60eb81e69fef0b1407682f89feb010401d84a09ef7))) (q (q (ReplayFast.packedGroup 6 0x13a42714f9582f2158c7ca51a38dd23a9441451a18c2e097414f519fa0fa162a751c6392072086c2dc8ea2a33b0974847519b84b2185c301481f82f21c0437f85e70bca19dc40f519989aa2b3a8cbcde31c863f02796c31b079d209e23985631e591de63bc88269eb33d647244ed789d63b5a8cad0751d4a200a842c30907aa42128c9c3910d761b3a09ac047026945ee18d917aa1eb055487a4e8782be3a1a7b8c6051ee1462e302918aa2cb05548b2510f829e443a1a3c449068d40961139024867f05a419f4e2b82aa38aa833c15720cd37860ae8de09e33014c78c47b988e61ee23d0c6c10f4142de1f490b6a2ef057c8bb4ecd820a3b328a6c6b52299441606e9104a1e302448785051829e414233ac5e10ce914ee362853a902708ec40950ab861a42aa8c0c167230145a622d91689d8b013c76250df82ae437a8c8c0db14d516a612085a8a1c3054c8705031844e40c28c7c1550235417e116905e902b158440a518581e6461281ac3eb206944c612091309ff3089c7fc46f98c321be2826c16920994236308908c819303540644a8d81b62a32267c0e7099d40260b29008900b1af44024801829a20023fdc6bd0ff53afe0748ebe85b71c1416d50838476420a02cc04500b13df63578f7ca31b187c6e64e3183b238c23d0c3f70f4238f2855c25507ee0eda7b8cf712155457618c915c9d5f396c7578183079d462e7ac90aaa1ab056486a4fb985de3ee28c4c3ed0ded10c62e88430a16f1abc0ff87f3216e097c12d802f0632048c1a94ffb8bae177c7fd51878d8e16da75bc2491d6d4616121828f0605460e1218200a3030dcc0a1471188ae039c388517f8d5a166a8bec46b0aa545ee2038f3905f1147628e85250d2d45e631d8f3ea2ef1b2c1cf50c5810e0214862821ca2eb021c04082f90c6a0c0a8b9c22d22e3075c0f4516f8c660c02397c06900c202bc3978424a2db18ec260500f82060564807516b8c2e199a8b4c15f0d961532004c0390f4e1c740048422a04703b479f41e7a046079a8b3cec9228545962888e2aa2c706ac86151618be217f414f400b80ce018c005477f8efe1d6a8a3c0f5228d37e61258df88147028c0508602a2bf1ab48a4515d862e00ba398c731038d456e31984790c2a180a762c1631d8945661648e3b81da205a16dc6131c750b4e16d85fd05a516b630c85aca2af07d40f151558c36128a8a9c31b1e5d454630a824b0cbe389424e514f8c0a41d28a6c69b0cd9452e31885ae8e5b053439651498c22165a8a3c4970179044e87c84448223044c08851458912450e04691429bd3186c6f4514381aa02aa8a0c61b0b2d0a261448602a27f075c103513d80721144746503d838e40f43aa47278e4e02aa89dc461011143f60a790fca273042c0ce51378eb6071a89ac483086d0a9e3ca83a0853b0a742fb82a6a26705bc87445a98b52087c31a85d4a26316ac110512f82e20eba896c171221144ae41e8200a253119c2a9512782e244962378552a247105422e8436a243038424380aaa23f0384244911d811e02aa766c14f03523b3409f511b849a022288cc7950e99031e04680d5018d445e2289105222144568368144a2271cec3ab81c4a2231d5c0e7510f820238aa886c48508450da61b883690d2d442e1238e068e631cc43aa51059d921dac882485389be03f2428c85310a20222884c24d0761441e8148142a20b122c211800f015540ee025903aa207005c00e8088a203005400d8088a0c7055c1968e0d20c6048287fc48b015543f602381a91d1d0d1e02584131e91002e0348273204607a43b287670e521cfc054800b02350cfe098833f068e1a5a87dc2b321f318dc2d850f782aa407a04cc0970132180a87ac035039e1d5c3ac873b0e3a001408d4e878a9a3a1c1d050f3856a0312860c23b218143c60da82af018943be0da8a6a8e3f00d438f50ed806a056422b871e9117185c44550eb82ce3d3a874c03b01e2022275fc63b1d7d439e34d86e8a1cb184477c42c9857a0b2430150e38206144483050e18a6e04fa812c0ad204a3fe286fc103065e0462140c083010a16ac2ea427984f2177c1404ecf838e3b3c2a550dd8e361e541cd50db806e054c023845b1fcd43660a7810503523b3409e50d78206056428690d582363b842a550d3821e0512868c10b1c51433e11381d703d5433612682450b2d432e0718e8e9c57071c715811a9bf303ec6fc50c98072114c74650c381220312748c53701ae3a42776ceed1406278c1fa89609ddb3bb41fb83fd129141561968157023140ce0a68101027940c61988ff89f371cfc08d4f3381d23afe04980d09c5f00fc01d82a49c17023c054498f8752263c1d74e0983ae3afa49dc0ed058a0c02485c07f00fa0ec23e6c13f0f9a152a46ac7d70a991c9e39381c691170bdc33448879e660ba241dc2ef0cc91f4e12683a68df30fb42d6c6a70df1162e31386b51c9114b63578f9a80b3011c02c8b52883738bc2a5405b8e361e54706405994d201245c2804b1742106c2d6888720da16ac296858b00b22eac7148377042640c444540598a5a01245c29055172629a40258ba1083616b4443906d0b562ec42cf805700b6016436585c30fc61f0c3cb87d31076050c1ab839e883714b42c58049170a013c20d837d06ee1ab40258ba1056601245c28a691e32021c231888b8b36) (ReplayFast.packedGroup 6 0x1b847a64e3d88ce14ba33ac46f08ce475c85345eb87a638f491a90ab0bd649e44e145eb87a60fdc18686bb0cea1f243c587870bd60e4434f9193066a0ccc1b28363045a379c3a0872c9bcf075c939481f8776379c40f527d9d4e20d43cf871509ea392493dc5e50ab949e61f48988a4ef18d416b52758c020b5a91ac6bb246949c67bf811ca46b1a6c148502d83ae40b40f54e3d87d642ac71e869f24e138f61e983f7061a1aec33a87c90f0e48d42778e3d0d5249d41c88ffb066949d685583eb24e30fb44b950ab87a642ac75388351d5538f671e9270a4e71da40f4527187d617ac4db4ffb8da239de08b8e769c7b0f4c35d83f7061a48d433a87c90f161e1c2f5839123260cd436883650202116c29a90d48bd717ac1e9869d1c7a1aec18683f7246a13cc51c45eb87d61a741e983f70d760c3491a85eb09e626ea71ec6bb05230c341fb8ffb0dd238f47db428385060a44301526f8c6216ca29dc4030a7549b605a847d0945496630d8e5b24b200ba84bc25d212d1fee2dd87faa4b310ac24e52178d3a485a7ebc3911fad473e12e82f8a0f7184435791ce9f6f3fec7ac47f189e61fc271ec81b0bce37d471e4f4d8c763eda2cac01d0b29199630b8664950f18c492c47f18ac21fc20bdc17b150d1fc67a685d90bc241ec373453b8a761f2c3f8525b8c4e462a8fdc6310a713fae34e91fa9cbf1814373459580e204c2289cfeb104107262a0869d0a2505f62ca91231cbd05ee0bd817d0391483e92d858a8bd70e441fb830d0d6a1b7c33a85eb241d49ae12a87a08397090416941c98e1e1d6c0e4805f039549a63848710a4b3184492c4f718c4e3dc2933c25920fd088e12082229e9b1b644038809105a208454a47999e9a1e62932c5bb0b45498e35a87f8a4c337cc84c525f8c4e4262920c6dd0df620bc920882ca4331b1c90c521789e2485a289c7210f8e203c289508587fa421292ec6310d8e14e2405c8090fba15523f0c1790dbe202c3f0879d23fa157292dc82d1bca421292cc5c70cc937de6fb882ea4af18bc8a652558c221652929c61705412a5654a86e68a931a742a483990da142466e78df52121494630b82a29e130f6412a860d1e113d5e1fd8fec80b708d402d45398d72150427887cb0f9214e47ab8b1ca00b0f6480251bf8342069c04a8186a37b08048de91be85fb08f417e4dd187f23742927c5651dd5480618e92008fe320bc3f8524d9b2a366c3658d64a497079419951cfa3e2473a924c03f007a0d4a923c16123553ca679486fea48b20947754e599cb21fa2921c1791f86155a920c8091f4f39747d3523f8c6648f626b8666a46b1b6c91a523b9b9e162a91cc6c71de948de31386051eb141ee83d881a8ceb1e7433a52358bd61a044048ea70ceb20bc84845eb8bd619d2919c3e322a539fe31a8e7ea46336546c6850f17f9466e31a919aa45f08f417c46f78c3e0f9c37b522d8b8e199a915c61509ae40ba914cb9b18ce06bc66b4acf89ae2b3a70ac3e904ba38543f981f31d5d3fc6080814d1fe1489e011807d017948961f39152a1131aec8445223862604a41d2834e9f6f18847db51f1808200fc2ce51cfa39e47c2910c0eb102d47ee27891faa43f171c81c4fbb8b023eea90bc5410a272c7490b8512a43b1cf43e0521b82ca3a5a795c52d0cba3caa90cc6370b5d3f462b08fb29e6b0c5479a46c58d8a3f4290bc5b90842165290ac5b9207116de02880530b6d484e30082a0a3bb18948ee47478e8e1d463a8817ea41f1aec907521188e6123a907c3070a11156e0b9855aa41b3b2c265520b83b2087a904c6250b761adc2d24ed39da6071a393c08f01ba1c9a7f8cff10279073608181550399481e3e087a7084948162dd86b70d9d480e210908088631abc2184f2b87d21abc7be852d03fe3ec479590cd08d20a7405b8e20a4030c7c0174b1d8d3a2c728ffc6c70b69471e34e91c69f4313c47d04deb8c3e40d258ec6b91bd52c6e58e8485163547f62f48808a1532ab4854420384060e2c1c050b58176478485a51fb8a8214528fcc10902611f8636f87dd0fc2202475385eb077d142634e8508a3ef119c21b51d98abe47628fac0b3034547861f481d10252478285ac6230bfa410c85a8e2f03f2138a10bc261042e078a8f9c1870212069a8f8d04b23e2165a20cc41923e311a421b51ef8056061a088c111030d3ec63578fb0964335ec2438b20a3db05948844cbd997a2e240d78c4ca3d7020c03e82f8a3d303cc05e51e7831e0a928f2c24905f1478e0f982a4a3c302ec0d34f6f87c23dba8efc07f00fa0eba8eec5bb0c89126e13183cc892b125424d8602a3b71f9c32351d989e611cc2ad51d78bf612728eac249075d474e0d380f31e2d47465cb8cd3035e31828e7c1f7005d454e2039152a39b105c21b4f779eee0f2a8e5c06b23931f1426551c78d72150436851c58b7207942cb51c382d604c28e0c4c3093d3d0e2fe86011e852ab65568aab0e41140e07d8302883b107428151bf8baa165a8ded1b5010e11a41008596a377127c25180411cb546e62cb8ddd0b3946de1d78350a36b167485c82009e97426427a8f4b105946ce30b8668a36305940a251af84361b1c81c83810b720e2c36751ad84c6389a8d5c107028946a610c81e2a34f188c25251a5807e01ec01e8079075e0d2a4c7c98f069913a618a8f3889c7)) (q (ReplayFast.packedGroup 6 0x1dbc8234aad811a031253fc0ed22de38ea520c4210a5120a619183d0900f056408192708f1303cc18147858c2a48f23bac4d7093908161028a4d0392280c373c3e70b59156e311825d07ca1fcc05d843503ea3abc2524205840a28ec2b18a190c36156a358c12f0d620d4a2adc2051476158451285631432135423c8e7c89df10447ea42058d36081450c8eeb1036072450186bb06ae13bc1d48deb138a0c1c5188a3b09ea2ab2277c69b1dd6206c73988210f92239c47183e30dce0e2c368853f1462150451284ef14763e2c27a855b1ed51b9e3d986af0d02289418a83e3069e045c7f58a308d030f8c09786b11f0508160e48a030d3611e437388210f921ecc34082048e2f135c3198e828d031a0430d8a251462485c8e386af1bd51b9e3738fa50c0a262c52386331c89081634d86bb104620843f687c90d9a14fc30d81c9140611e47bd9193138a072450186e311ce238c4d482051482384c5188b1d144a3db47c546818b723b622edc715248914d60538dee89df11cc51d43499bd210d41a443f38c2a1c5a1b3c3eb1ce1072623e83670a6a1a6c4d481c90d02262c30683d9246a1ba20e4c3f3039211f4512869b061a1aec8c489c51e0246543ce85db0c161f24277927914311a0623e88e711c6072451280b387d204bc7be80b31f6210b480145eb82021c7a29ac47d0392289452682db08fa07245128a4d07da262c1b389a907e60d5c1d9840b148e0bec17085351a860fac1d48deb1a7514d623e8a4d07a616b21b3c47d0a6a1a6c2f591890f0a11f42f589c50a6a46246f581c9144a1a6c1b3830d0dbe1aec30b8a310d5a1e243ba86808f1316042ec8a410dd2171c410924b0b2d17ae23e85350d360d9c2f585450f0b262c3068255234625822f7c56d1f15151612c82ef07d241fa29ac36708fa072451282db149913e623985ee86cf11f418681c90dbe0ecc35d83570a8a1b9434d87070f0a0ea46f59189155e35941f7826d138a28c4523914f10421e1c3c587c910120ccc19a91930da213e429a8159023616fc1b38de70e811e162a2869b08fa291c3028785131609541ec91a308fa25823c2c47d0392289447388e304b202ca2a2c47d061a1b7c35d8357245a0ea46f58f5d238a262c4e28a4d148e0f5412a869f0d5218642a284ef0d1a1a042c08a410c7216c42dc86cf1022379441489608b63391c86085b08d031a7c34088070f1220448d4454588fa28c42a2877589ea28ea2a2cf450d521a7c1ea847d11ca2384186854510221e1419a81170ada14aa2a2c5ad0d521a7c304825507aa0c3436f86bb0da21b3c29f85430a8a16e42df852b1c8e045c0cb81e5066a3fec3c187750f3a422413d8829219629fa925c787249548b623e8a4d23af0fac2d651c59eba11f41f68a4ca3530ccc8e286cea3130f5c4e2481f87fa207a816c227205939fe3718e7ea2ef08e48bb50f181b243c28a8c61124594016350924ea0030c748d44f93821e460274cc46f1e6d18863448e98816718741f4812f1efa07fc1528fb1085a02cc8ae43ed87da18846e64f5d839211f45124ee382aa1c7a2f5c3d307ae0f644e285eb131537ae1c889c4955318848c4480d8c2a198c8a8866883932aa40e4869d08fa1aec18686df06ae0ea451889c509e20e448e38aaf10192aae50b855f14712aa60e4869d08fa1aec18686df06ae28c41d489c509e215041c891c71022201c2b68aa8839311f40e48a3b0ac2157c5268deb14311aae1f586aa839311f40e484f114610726771847d14322aac0e48a4c95572aac308847d1462150434e9001249e475c4e24ee3a50611f45559273061a3b8c30a84830d3a293480089c51eba1abc8028f9310414a0e23e8a30a4e715045184ee38d3a1aec1ab8deb14620ea44e285411dc5475e41086af1f271ecc3e49216955711f436f830d0d761a7451884f10392293438391d715b23e4a0e4c47d146213c435d830d0dbe0d5c3538619039240d41d489c507222aaa8f8c61923e1499e2e38598a46b3a9478051d78dce1bac7758fa50c0a0f5c46788cd137e261485b8a12a15326441708972a0031aec1c883d720021b427aec8e311ce28644e290b713153c061868f009dc70e448544eab88b6106a37ac2ef22d517ae177926688fb3aac23e85eb0b5911f61fb86bb061a0ecc941869b246a1bd423e8ee31eba25f43f889809ebb1a6c41787c9025e2604939897b086a3b647ae852888fb11f494191d70d3620b438983f70d760c34357861d23e24a1493987f1116e42dc50552858d5e18748f88a1d118a493c85b8a0ea3af11f4941923507ae1a6c1fb86bb061a26dc3f889ba88fb11f49414fa387ae26ea23ed23507ae1a6c41787c90bd60fdc35d86ad0c3a47c48eb838b1f4622049429273136a37a421a80bb24f207d4252847d1cd54a162f586bb07ee48d41eb91d7071626ec7d1c12f1f45475e34d882f0f921b3c2dc852d1db226d430591d713754a0e51c882d07ee0c3451784f51f8e05e44af4fc79bca39747e3483d8d5a20f241dc6170c6a20ea940c633098149fe31386428ef709d43bd4ffb8f0e1f247fd8336a45b18c49164a959022203c3898dcf152949e63568ed9086a16e47ad85269f5718cc7d547cd82a61f327e3cfc70ab949ce30591d78ac63ea237ac3d924691aae35586f4a3271a7c8c950ab8dbe095430485ee9e9b) (ReplayFast.packedGroup 6 0x217412e8e2f07a623b247dc6b5006221a440d8dcf1f8a210a476d0051f7a158478288ec91d3185c77948a7919a00c44538868919300fc0209266915300c443448a79cd220b43899005112f3c14458485d8c2a185c42e487da0061fa241bc5610d42182c79287e88c8b1fe47218e5e8bd737d46e783fd0cf10a4636082908a8f00fc020861b0b3914263138644875b1f9c8e08646866b1c4c4644079808e17aa018c031126a206c6e788e311a623a401f80410a8e1664308883710fe24d441087c910fa238c46d88d30d361ad403c88fb0da101e646d892707b621f403d807900620eb449a882111c6234c34d86b50db60104448878707220c1c28483350a1e2a9a41bd2631209151e49a88210f92236c469869b11c61ad42dc86cf10fa23ec43f8031926a20843e488230fce21f446d89270c1a238c469869b0d6a23a401f8041064a1abc8db904b0b3618442dc86cf0d9a00c44538541115100c60af803108fa225441b88970a8e189c8b78644926b236c493860d11a61a6c37483d31872236c49388c99bc621fa43ec8e310fa206c6e78e9d10fa206c6e78935243e232243ec8db124e1834469869b0dd20f4c8a9924910f924d647188d324c62332493c8571dfe233412c88e311b6234c34d803b007e010431386050c3a0a8471782df07a649cc41187e70c8a16e42cc491b8c4e181433648dba3e2236a47dc391112123a647488c090fb378c37483d910f923a68f888fb11d222ec75088da91f723a4471891b23e217b449a8a430c4e249c479c4730ac63d2a474c03b008223a494488f691d3238c01f804125d247c48bf85ed11f616e4479869b0c4e00f635a803d008214a429f88e91a861b328dbc315236d4bae7ef831b04361b1c29845ed807e010435686110b39155e74f85ed0aad209e3058826a34b121c8a14c39a49246925b7cc7f16de30e2808c08d01aa404455652e98076010494452e78c0a398a8f8c6a723e13ede1fe830907ae3eda924c6af06264922972c051009e1a543468388a5c7014402686010bf60b7217ec0ed05f9405680a90dea5c326a496fc3fd132d4b760cf81a1053602f296dce330a47146c2918696a5b308d494d4a958d6a1a8454a86cea5af075c03180610ee21da43ed820b219e0e442e14fe39fc6447296ac103035638aa969c1af221d4b462258e8ca59f113c74652cd858a0342888c1210e764442957c0ed255d4b2e0068206a593093471252c78a6e152a962c45709963af42a542e9839e1dfc17447cd83521f32961c53708354b060d58ed322c51f3608287cca57f093471045eb829a17aa39bc7710e6d4af6119871ea577058c7a75011a02202a24b4c56312d125be2af856512dd4ae62d089faa56f041c83552b581c6073a959c2732563023c06f80a8a55f0b1479f52ad82da3a5a955c7c109a14aa624480aea3ab05948ea52a781ca071a3a4c049045a1c62065c0cb0e921cd2952c2771ff14a8e115835f040d4a863aa81c4a5334a64523434384e620aa0b4c16906853b86770854ca53f0814525421f8482087a94ec18d1fbd0bb611a80e305d94a6e07191c4a53326a4170898aa52f0fac3834d07865a0cbc683529581ba4a4e0aa81c4a52303dc8f24eb988d63ae254fca9f10414a3e4cf82e113014a366aa8d1504e62cc2289c5130ddd0d0e1a183a6a51713d47b94e958c66014c02684791d2912ae31985f50956198a885c03f2215047608e801103d54a2626a849e85930b2440b528788ea1572398c08d0e61441e0b581071c66146c2919106a50b0d7c1054f9d820e3e7289dc0532275413e07980fb209d4a0e0b28f4ea4fb1f442a6527b88f21354260527987b209541fd92118c5e19ca72bc6bf24f939262b18eea877f13d493e8fc7077e20b42f38e48900b398472b88049feb1afc7244f6389e63d8a361c6c307793a2e305856324211bf674581ce8ce71bf493c86731fe949e6724866f0df949ce30286e8a4e3158c377524f8642099c1e844178c2242f473f8f2f082e1a248da434f8d5e0d4c1a782451f09492e63281af17313f6e5c681af18a13e3e6e78e7309ea49ec84c46f18de23e3c3224f758d7e19b27b2c4f50d7e3d92781c3ff1e050ade38a8fda82730adc09c45599eea1562102c20513c546de357807b007e00f403c91b6a48b2e4c62e81af199d2abe0248aae893b185424e455782f23ed433f8556a47b13d40bc855ca46b0f644c54fb98c2e3ee27a3c6b91e8d48b61fd840113a53d867398f60a42f100c4ed494d880a10044a651d98a7e130c2bf51c582b6073c745839aa3530f644c051a38c2a42028c4ce4d1f9145be17382e521b9453e1f884051f5a266a88dc71724563c2c56780f305fd0a461ec8290a1971afc5164d2d9a8a2e5c1578d2c8cf31c0437f85e70cf142ee273857ea16b1d9c3c95089934a3f044ae507f8d7e3d7a83ec6270e01169622190ba840720843e488230fda1adc34c86890d06169410186ce9c2b188c70a5047a3b2400e71b90048caf195c3014e15a16a38527fec6151cfd3fee07580d09f071ad483e92629edb18f43834f5d9c6e1572780c21504c20b52761c6171d85044605181109d0703dc1814e7d9fc61cb2723c275166938ee04d81869c1304ac2944def88da446a3bac61108f210d43ba4deb8e0220544164de7963a350e7fe9098955f089c70447498e92)))) (q (q (q (ReplayFast.packedGroup 6 0x57476751b788a2481c265506da0da4292110cd0b1ad60cbc60041e183c208828cfc1331e1a06a40d78b62a32b03b4044518ba3162bbc06f8be4a31703840738aeaa2df11e431b84c0a2c7013c028837ea2bb01441208088a1bb137c26d80888dfb08e40ad86fd0741329e6478ca70c8232ba1b1c6c106c512b616684ad0c051fae11a8eda8b4743747c545338d721fac3e48fbb0b4614cc366515787221aec368513f848e09341a8513b914e19a2890c5b7125d43761f18ee49c7b38f429550a3a146287485bc5631415428e2b08565141d41ee12d9156a0f33e2421b5075892e10da830c03301be3a32808c0e12239202e1e7906906463c922f2c1b920210ede1eb83b68bc317942f0880aa09748b44c983f7132d412689084872091401e50982e11331400e189834c819708a40654ed381aa3b4c48b4fe784860d323a8c15f21b91cce3a887329f5711cc72485632145045e08b838b1c351b7611d920a89f304a41a844e9813202f2109c2130b9e48e21f0c3e109d2097418a8fb10c3a07fc8f3447b8dba13e220fc47b083d3e8631590989f2b09141d34f5589da3d523bcc77904fd399609d8e650e053dbe93a916c9ed706dc0a8835d027a44647064f6393e60f5c4da42b18562248a7a1c245200d3b7606f82291dba4ac279dd03106621d9c75cc73f0231005600a8eb89e57005489d4e15802a38522adc0150ab502ce00a80b29e4b00547d54f17802a4962784c01524013c1600a91d289c700542714ed7802a3b5a762c0151d893abe00a8eae9dff005485b4ef3802a457275bc0151d6d37e600a8df89dcb00547b54621802a1882763c0151e2d11fe00a847e9cb7005472d4e6b802a39aa707c0151c1d381e00a8e06805f00540174089802a0222754c15325853a7e59382731a1138be00a869306460c8412e8faa86e31a343488687218d07ce1f08f6f062a1b8c357812f03e61a0400b852b0d2e09141b8912e9c3b00542358ea89be338740dd81b3188904f60a8813c9bdf054c29b92c491a7012c4694de78dba3d8a1dfc6bf077d2abe01b8aae9a87189c6f349018bfe240242bc0e110ad30e620292de955b1a747d04119829a0462553c10320a9029624080a494b703b496642fd85820bf249ac40725d5249e113913e9247035c8b144fb89f64a1a48bc0d5155924263579222920b1abc83c434d8d5e0d321a9c6af06a51f861fc87e09207184479549018bee3d0a47dc3fd1f2923de35a919e868f00e41a348ed802a11bc1258ec68233040408c4077890e002439480ab0006003c03b48e98b1a238e2d58f1891b70dcc79d48d381ca4b422efc95f129e0f644a043b78e26379418490750bbe0eda0f9c01509d20f84357812f030a37c40f98e6a919b0e241c0810f2361232630f8e12918331dc5d781af19e922ee63b81b5175d22c60d58b4e915305e47e18e9e914f17c42fa84c0913f1444080814d20c1225e0e4895c912b1c5c785824b0c2a18cc23c922b01e6394473f82f8912312fc25d860286a31abc1a8488f82ba071a442c16521a640a40a3487384ea4ac2438c0151bdd04fe0d4813e90db035c96a486981ae4b02433c10121c121960ab832f0735217e2098449084d2176228803901ca056c38c4857891209dc05748438826144488648038a421ffe0b591288fe3020403f85d48d331ad435e8a5a8c8f09dc81245ed806a00cc574459985620abc698454797122e0c1568b9a875b00dc7f343358d5e0c641a940a584ca033c052429d880e18d413182d4852300540278ee484070d74819407b8b9a198a03bc039090e11447a4406d90221c4c72440419d4a375201fc6a31cbd00f66a38b1504ee33ea01dc31b0711005600a88e2802f1abc6f8401591b622a400b803f002a0f8c9244015807a0054313806d05c2181401d8041093e130c32383350ffd01b600a863d007a00fc0368856807f005c01e8203100500c61eb8018802f00f4101801500f6005c0188f0905c201dc4474031802e01ec01e82030062219c1488864802f01ec00b803d040600c401f886d10ce219418686c107ee1fc4438403f912200f410180150c4e00ec01f840100ee462c16f83d3053a215a03dc03d002a18f4036807b10ad080e34c854680f7005445482e1112201de01e80150c0a189c01d80411cd20eb4418406d806201dc01d803f00f6188c12e8301054100f64548843002e005401e88b100da24242c5882d0e263924480406d91620054802881b1b9e41f201ec69b0d42242200cc3fb114d005e01d80412512010400b80150c4e00fc47b869b007a16e48bf4017802a189c45d401580620054439862f112e245c4798922802b225c305885d006200fc0208869002a23042f686110b322324442890910da217c2ce85b912060f6c6f186b50c5e3d641f884010406225200ac897090601b400b8015003217b483d487f8d6a1b42434c86900823df2434c8970c1621a4454889f232a21fa44fc8e9113d2306351888490d300c446083fb10d1230630b803110863bcc43348bb917623cc46048a784ae4842339c3d90ce5225e44b88cc910b17b4442485d919a229c448885d0d42200e01888d310d2227c35a8f0907f6215c7f6882d1bca200c43f83e92491217642e924907c20f4c350803111a621a442b86b50c5e18347ac8843880a210a42ec8d310fe23ec8028de310ae) (ReplayFast.packedGroup 6 0x70c11b863f025e0c9428286fd256a1b242de87570eb21d6c87a87630082067c05380a9075a001c0f540a981921c7445088dd01522162064c89d11b22154054c6e904aa1de2020c15b256a1d5c764875b01c61bf42de86cb046e47141e9864102e6064c06490610152000c45088dd04de02ac186804081932bd4577857715e1022e0718011046e04bc7c3834b0192011c0454133824201e43a085bd054d022e189868f02b6070c19286fd011616ec2de8edb118e16bc71885b48193056c0718011046e1a041928505019200d40908e650e7e1d043ca83a10b7a3a340e488a0815300cc0ad80e3046e1bf495a85bd0eae3b6c7648003015103260088641120a3e1c34a8313025e3e2c2a88143177a15dc5db40118022032466680e30a0a04bc5fa8155064a4442064c2ad02a208d409983e907d60044340812f064a14140bf83df17a23994396835706ba0d6439c874119b23b443ca83a10192321c20582a9059e2de406c81b5218503261ab83d30c7a05cc0c98b090192420c78d83b91969032666c82a9059e03245bc43df8a0a0c940978011055a05fc0a8823502660fa41f5868101c64ad48e287550eae1d641ab835d06b23b4439d879102420e8460183df1786102c15482cf12462cf21efcc0307a618f40b9819315e60f7c8418f1b17b20ee6302869b04e60ee44bb43df85520b3c59e839b835e3b4a156c011046a0c94282839b02ae399409083570e761d5c95a82ad18850e6e11a812f064a2eec5e880e3238a0d5c156c3711f223e2a099c011025e0c942828133199a2fd411dc0e3027b05548884133802204bc1928505026604f40bfc151046a05fc732872d06be1cec65c8757256905fe11a8be117a20d7c94d413d802204bc09e81a08143028416b413d864a004409e81570a0a048439d87571f0e1a547c590eb256a310a045c053011504f67c383130d2a24140978bbb1c523e2a099c0111f0e0c4c347812f069601447188e010b5e022e09781a703421a5409786af012a14bc20a8ef2802304bc19285050022014409e8bf5011606640c68b231932360c06f8103011e047c39f872b1c16447487f8273091235d46818d7d01f211940e88088811704bc5fa80510a0a3e1c1a58d630d1e1a541898e31047638040998a710b5e316c591827501be36b404584431de504f609783250a0a0ab40bf835706263e1c0cc818d02a208d4732839b15e62f0c60d878d0f1e037c082808f0e8a3b24055813d091206d460984b5167905fe19282ad0a0a04bc340859107d606640c6840d0c7a0f7c39687410f2a1ce43a78151046a39940bf83a08b2300440978f87069604bc0288695047629c4718868f1c0216bc0d286950d26014409786af0a5e10547798591014529c609786af1c7a311a1efcc03178604147b542ad846a00441928505055a0d5c73286af025e29c45dd837d20d90ab615683de988f44cc7c543df846a311c2828157064a04843a087a30f2a1ce43a7863d1cca0e841ef83eb033206340bfc1c9040a1c1c59b8caf1b56023c081840302fd0f7e192813318c618f40e483df0dca1c1c63c4c47825e3fcc5dd413382c624140a14011988e00440998313070a1a345fdc56f1f15004662380111a5214140978bf5064a0b7c63f8bfb055a35b25fdc3611a723fc46b181b7031a3262008cc470022040416f8c7f0d020c94833835d06be2fec6994c698af63e2a5fdc357081900465fd812f17c2311c16f8c7f064a00441568c0297f704bc31e83131f0e0fac3838c1e855b1a04206401186be05441cd878d0e460ab463492a317f600440c68f6b178534e639687390e460d841568ff1040e06dc0068c9903162c8c13a80df1b5931a60a8835f1c1a1e3439182ad254600340088f6b1786062c3bd8af2988f04bc6238bbb0c7a39f460f4c479fb20d5c6238ff318b5311e7ec83570d0218f4623835b081a31a2623cd391cfa311a634cc691cfa36aa7ecc2df18fe0c942828e6518b618f46c38e7d8e0e0fac48290a49ccb055c83281209b7b2f4403c8c429b5f20047f7872c9a7f12148714d2188a2104c8244d1d851e47a263fcc7f1a3a08dc1148d289a3b31fc68e822d1a7d31fe1158239046a3482613cd2b045235025b6d03f10bd26560b38f2a92970b0411e821c840705341ae820322320e6a4a2c6bf1cc90e561ca894b080225121cac405080626521b2c39506ca054c3684b5d96da31f40da8c369693309c63f81af16b92d0e5a481b9035a06dc5a14b4996de06ac0d48b4881970abc0654dad9cfa02a259ac1570e3d219e0da8866965b36b46d78b35090a2cb26d7c487091236ba6d6cdad1662122c6de4f27846208d467d4e9f98ee1444636407788a201da01ec03d1e4e3a7a214c429005d166e7218fa4877b10b42cd404180820ef2454c47311513ef635786c7210d3c860b680f910e1096612c861d0c05395672a856109e620547de882d10361c047398fd89cab13cc2b08f7308060ff4202907f1f7a206c7398e5502e626944ef8fdf13ed38de2b08fd11c6e3c82339c2550ce51e8631387a0a3e3183493c47a184aa0f643d04015809a0052000c48508a2038426587c10f7e1e9c764800121fd076e0ed8200a3cf1a2434a8526a21b104c886503b847200d40ab903aa3a705640ae815f1791470601180d085b3026c05082d8823b055c197811c9d9f)) (q (ReplayFast.packedGroup 6 0x36cc00380d9174a01342a791328773364c60a86af06a6164468a43b58742190409782a7019230541ae8c71008e00d411d8199046e002c16f8ca7000605b419285051f1614a46dc869508b6201c1a980d9048a2e94026843321d10d7619285050742190409782a70192305400582df194e040c08f873f0ece08ec0cc8d9301e2000c027835d077209147a1899514e23e5c6d18db30d1a3e4c1da8d370b6a4ae21dccd93182a0cd426d8d14874308ec07881990192002c16f82a7194e000c0b6812f064a141460f8103023e1cfc3b387af07420ee46df80e71b8e31e42d782451e5636dc225884300f236c4114846708b916be6cd8c1f0d5e0d4c68d85918d2a09c48188e3d08bb383c69b43b987420c94282812f01920a9c60f800b05be329c081811f0e7e1ebc3b3823b01e20664001804f0772371c22e8591048a44cc4ca84671b6e210c6d845919b36307c19a8d1b09b709c481891811a6d11762238291048a0e8c19a8e28877303241538dbe87430c94282812f01920a9c60f800b05be329c081811f0e861f5c11d80f10332000c0b68f8b0a521a541a9824506e20e846df8dc51b6e31e40ac8457258d0e8611d8f8b0a0242921b8c05308ba02221aec16d1f1614040a2400b800608ec0b680c9025e14140c6818b054e0d743208237182a2cc46c980df04ea4aec63880791b5a111c227808d1b66002c5d280531a2a03ac122808886bb0c9459b8c1f01be36fc6e38d9b091209d405787290e7a046495d8c78854f15d411dc0c9054e04bc192850504750d660d78c2a861b09141a942a78ada0a9a156c275015d08ee70282ad0476307a156c64104763052153c0c9000604bc282863d208a15fc7c5852909fe1404153864106b20c3415643599f161404097850503420d048d8823706b20d7461e8e2319ca339c641807921ae036429b8b73097a337a1aec32504750d665df8bcb181e2f541ac8bb701c6436c0d49136861b0c940c9809525060d7487d85b506e208ec186437197ba303c5db8c070a6e1684514430d987a337c7118ce5020214dc86a42a7825e03242bf863d054e0ab694b81a6854f03241868f8b0a0213fc0978529208a000c1928505054e0d046f6809506ba43ec94182ad0476304c5dd8c1717c2302c22b82290a6e22e42d7435d80a20e82186c0e301ce33a2153c63d025e03242bf8f8b0d2a4a5c1a940c98ae603220f3c1210232056463940c98ad6136c26f800301920d0409783250a0a3e2c2808591054e12d418680350476079c030837083cf0d74090873f0ece079c11b83b900f2116c583800b19610ee657b8c3104e607b2186c30d0bda2f1c5d98bcd15d22f44119827303da011c22d815301be402a186c0e3095e0c32153c00309be136c7c585010b2203241a0812f09aa0fa4192850503262b44153823b06ba048439c873f1da21d9c37e82370772036417381ed16cd0ee625783b88dfb321c6218b79036a036453542a7854e15c45e942a7895e15c4153459182ca15f20a0c1010281079e65a8c43161208bc13981e700f10ee61ae8035046e001c67083b918750c362c88237061a15c45de8c19181a2f6c01b85ae8d93055488981208c7f113c03c45af808e3aa22c8cbd11776305c5798c0b17b2038c1ac80470066113429b822f083502a60b280a88afb0a441d1814287bf31e40d78bb086e3018c02a83708773116c03c43a19de600bc0ec835286e30d74090873f1d1a418406c8adc86bb05640a68c3e86b3053c0ae8bb8861b116c2278c08855b38446778ce3089a36f2153cbc5177a30646068e91167d03262b980c884df03e40b68579025e3e2c294869508ca0d4c122852d026744048a340c98ad60042054c2910746385a008c12f034e068404a8f8b0a521a547d89146800f012c9674003800e004432080031afe15d409780110c82001c5f783250a0a331c791813c800715cc003812f064a141431e80c90266000c667813d17ed000e003863d00220324099812f01520fac19285050aee000a099c0e301be2c0a001c23702660a9c001815502b23322001c03302421cfc39d872b0eae073c6648ccb08b63a3400188dd04de230a153c033046e2fcc5f88bc923a6116c95a8edb0eae000c46e88c31d9209be2b180aa82672bb45818b1f08b643d2064c0a907d204bc2828193252e333c5fb8c9b10da2e4c26a8ad0815304bc05481a68117190416f8b311b2621cc6534007800e14140458157064a04843a187d7002219048b480c904de04cc2b78db8826714140ab832502421d0c3eb9169046e19043578c690af61a443468b2f20da037c0998c6e84df001c0cc8f8702ff1a545fd40c98a0a055c19281210e861f5c8b486af025e08dc2be857915ae41147c5906d0d2a31cc7c381991666037c09940078a0a022c0ab832502421d0c3eb8007002219048b480c919ca15b470140c98a0a022c0ab832502421d0c3eb801122d2001c11b812f0c7a03240cf817f1f162c1c06f81571cca04cc1ab8371187d05fe28282370aa215dc58580df02ae399409983571c2e3112064c0a907d61c1c2b58cf0815304bc3578f8703421a5404a852f0a5a451a045c0070022190409783250a0a02a40458bcd183215f460740a9846e116c3658e868117022c2bc857b1829022e5e5857717a501061679082800f0044045868107d20fac1e9815b01c6) (ReplayFast.packedGroup 6 0x22c09781d303da0f8c2b785292592103c97241ed815215bc1ae40a98436026405483410c7a04bc153820301160bec00183250a0a07b428c8cc117d633ec0aa81210e7e1d9c3d78d4d219e217c69185ab1aa107b61f1812f054e14a42c3834903d90a9e1268e991bba14a210dc0a9042f0fac7b640c98c96175c32440a984061a5431e808b05f60264126812f00060c94282835d06a6069c0d0846f02e203241dc80a9014a0222101c63d01160bec04c824d00063e2c74c817123ae0ebc7de870715410266045812f00060c94282863d04760fac17d80990d221a5427f8501227e0d442c7852908de17542c481f70ade18f43838d4117d635340ab81210e7e1ebc42f8d5100a6169c3d0802e8397412c94f409981320904041812f0c7a1abc297858f06a20c4c18c808b04760bec3408003064a050c2f781cb031a10246a08beb1a46313c6a58c8f06b606dc7f841cb8bde04bc31e86af0a5e163c1a88313063202640418143044a022c17d868100060c942058d4119822fac6278d4b0362080a04cc12f0d5e14bc31e8e3d086a10b42c385d50b1e0d447c5808b0476154494b856f06260c640a1863d05f6000c09783250a0a02640cf80a51de6026c04f40a5809a027e5c58cc117d6313c06b81af0d91026634986370bd9022e097863d013211bc04586950d1a146489f85d523ae1bf404f835306a2085c6f483d307c605c473580890162437431e8707165a28644f98a0f103e254204fc68d0dfa04bc34a913f08de16240fb88071cd605bc2d7408b8c7a026423782a90d5e04bc192852f0b1e022c1268f3702e2475c2cf83af1f7a086c3838a97205a2a42045c63d025e1abc297858f069616d40458199031a0292045c63d025e1abc297858f06a216d40458241049618ec04f4133971633045f5886d191d027e349812f0d5e14bc2c3809e8117163c09783510d2616d404c846f0baa161c31c8795011502660978f8b0a521a4434a84690b1e44fc2ea83510396161c10b86391cd6026405180a4819b437400d8186801703d409940038006002c126863d019a1a34153846f1d3205c428c8f7d1086033415385190c7a000c0058f7d02e211bc74c868d049a0b7c09786af066a0d041d785a90b3a02242fb90011cd602c40cf809b10a50cd606682a70a323df434a812f06a6069c1dc82d59e2a3b1a153c0cd0d1a000c005824d025e18f4294835d1bba0fa4153816d0b52074c71242a7825e14a4001863d0016161c1ae834907c60fa41268ddd019a0a9c0f6c12f0d1a1a44357857f09be18dc08884e9033d0336001800b049a07b40b682d7001607b40b68003025e1abc7c5852f0b1e03341a983e90ef2074c96441ed8006002c12682df0c7a3e2c74c817103da0cec19e8de9025e1abc29781a7085a0cd20f6c63d025e000c7c5800b02e23a6416a824d054e0d9c35783250a0a14bc2c7843506a60fa41d78f1b1f7a29cc5448a9115b6055411781210e7e1d9c0f682e1200e158c4cf43358d1e1174037833488bb11a471291010b6e458405e42d786260eba16ac003001609347c5846f0c7a04bc357852f0b0e033419d8795034d033631e80030016163c74c863902e2093416f812f06a60f8c0e583af25923ef410d85ff05ae033416a41cb80a601c46e583ae8017002c34a8f8707d2000c097913f0d1a1174237863d0baa072c0b7884383a602242d4c6fd0ef1072e097800b0d2a0d44001863d227e117423781f70b1217547c383e907a61a343488681054e0d9c1928505100e1de47358843033e026405885a901123bc40e5484388de43ac05185a9070a072a403c68d0d2218e437e8e6b0f430264045c0a3033d002e005856f08b9002e04582a706ce0fa400583d300061a0409786af064a1414297858f06a20c4c0e542d985c226920e5c63d1e364a64205904b0f4235bc602869b046a496c732400b8006117423782df0c7a002c1898681025e1abc29785b5081a04bc357852f062e161c16c819f0f2a024c0e542d981360b642d482d28017000c09786af00160d423d0d29f1492261c4ff87a113bd16d62c785b506a117b6274809900de3bca2dac5ed0b6a37722f6c6390bd91e5634786930baa10b431c86fd01323bca3c6c0b515a11de643582e110b51bf631c85b68117000c097808b0695188662e8c9b036a2e4a2dac0730b6917b634785b70b6b10b477942a78c7a4a5c15345af83a64402153c2a7025e16441ae80028b2315ec0d344db8d2a3e2a04fc265013e0b5a22ec003025e3e2c29486950b1e0d42153c63d252e000c15382df0c7a03221dcc06f01620ed60fb8e6a874303645b9433581623bca064c12f06ba3a6419a80c903fe07dc34685770af637b404a8e6b00de16dc76385fb1df50cd609786af06a60cd46f4868f0d2a0c5c2978c69085a068404a802f00de16dc8b08ec686bb04bc7c585290d2a163c1a940b586321a5405a8620854f18f494b8003047704bc7c3834b0d2a0326097808b8d5e002e2c7852e80070b7c09783250a0a000c064800b054e329c11d835d0c823054598810301be047c39f872b0116382c1a0928c86bb0c9459b8c1f01be040c08f873f0e56382c43982731a360d046cd423b8192002c16f82a7194e000c11d816d025e0c94282819901e20e843208237182a00d4081811f0e7e1d9c1ae8c71029a0ed41dc82451e56))) (q (q (ReplayFast.packedGroup 6 0xef64d8829987b625d2144c29905110ee62fa9212876b055474743ad865e35ea1d0c19f052606821adc02506b50e6e2378e8886bb38ec07e4009891600221a4c02723dd08fe11f82310472345a008c01106910d6e014818686ab06dc63e434b81ca011c0a7913d226d0a9e07182a686932dbc5a18b550376308219ac335054d0ba607182e8866b039c1d0400f816e0222004c009066a00e438e8729091643fc0078f48866b1ca482b42d7814600ba137c185005d08fe68082331b0508ee3b181ea8437014411e808884072e3c0d88b4482ff3d3c647413399822e2c0d78c4e819f33040d48c4e814302840c340b59be22e7466d81af18d502a607282d6814b1144213409f807243f2045c04d2329005688080bc80232d0c5a481b303622d02001c08b0a5a027c25a8011013e03ac02686af025e000c05480b51f1614a48228691014a074400a906d162a033c2198088819f14141928003025e022c5f5826f0e7e1cac7c5869503ce06340678ca6814b15d40084015816a04bc2948011013e03ac0458ad1002a10bc05240cf9aaa447c6ac40a98022027c075808b0c7a0bec18180cf0475027e00885730c7a00440bf8e830152022c001812f064a141409981a504064aec04f821b04de1cfc3958575047d086e10d8be717ca2fa459c8457091248348a2409f95d62c4c5878b11013e09bc22c81590b7e3b82101c12f015204cc0d2863d002205fc74180030a0a164495d8beb04062c5210dc0d501c22e1a101c23f0e521cf43968c4e826718f4008817f1d0602a4357812f00060c94282818d03a2074c2b78f8b0a524114348837120da080c137873f0e560cd410d8b57170e2e24244813284371ce43a280d50436322c6248d5310ce353a19ac575162909be396812102b2312a10dc73f0e561ce47689145189a43bc646417f802215cc008821b02fe079a130c24304920d2a10dc2250152004404586af025e000c1928505031a02d47c590450d221a5410d906d013e15d46538beb0206047c39f872b047d027e04f8aea847f2e2c6aa91451ab104ce8a19011170d027e56f8b13161e2be406d809e815300440cc808b015209bc7c3857909b502a600a801101e2022c09781d1016a02a429440b58ade0042054c433014b440476c80bc802b00440c581990116000c09783250a0a079c34a81fd069608fc1248c69194e2fac081811f0e7e1d9c0544011826612d40458015025e02d40d38133033e026c11d801121d60894001850504c215b40528bea84c3098406e80e5161d098658080e1197508ee03986af025e090c10d83bd1de504ce09780b5033e004487580110ad604bc05a81a7002a022c001835d047604cc5f5423b83e208941928505047602961ad80a4847707c4124834883e307c411d80e101b62b7211dcb0501aa2dca0f8c0dd01ca035c57140b5802a020c03f8073010e04bc3578335012608ec13080b5228e14bc2808e6b0afa07c41a840b5825e005419a823b04362b4424180b5032600440458003064a14142b68ca717d6040c08f873d1982356c6aa845920b109860978015066a08ec5688093016a064c03f80730d5e0d540f88351047e078c2fb85ff0bfa098440b43559cd614bc08a8428866b005405a819300220d5409780030a0a0cd21aac01500221abc03f812f04361a3c11e808b04861a5429785970be20d542b590fb09810d9e6448b7b036a31121aec56d002102d603f8073025e079c05a8ec6814b32ec65f8c33013f116403c4015825e027c0d3819f0022022c00185050a9e1544052804d21d6005404480d301da15b45f58cc106b70c940aa81210e7e05546aa8d5b162a313c22c804720a20eb411c8cfb06823502052c5510a9e0c94282856b06b603f4044804f0ada02921adc3250a0a18f418180d30ada43ac0998349068201641ad8c4519ee33ac65b814d0202116495e435b80b20554364812107be1cfc395833b08b20eb45868b7f228a34621a4c50500b20d246228cf719d6333c0a681010472116438f434980b200d40aa86c9024249141ef873f04723a3422c833b974a06bc63841338c7a0bec1548b3f17a62bd45de814f0735027e31e8789002204bc00185050a9e1544186856d013e064c099409f8c7a000c008856d0aa2153c1868789025e0c9428281a121d6027a19ac56d02650c3602680e901110b5e06b8ba4854f2a342678b86847701343c64217835e031a0f6c94f07ee2582054c0a919f500460978f8b0d2a004410d81e7010614a400183250a0a07b42bf8217033e12d47a7809e842f064c10b420397d22f9457584890405086e121824906a1079e097830d1f0d00460f381ed1f161404097852900060c94282863d0afe004400583e3033e140c7a78e3b013d079e0f68f8b0a02022c001812f064a141431e81e7034e067c1f18dc91c76052c6ab8beb1ab6027c22d812102ca1d0c78e88d483cf04bc29480030a0a18f40f381931b92085e2bf9147012604ca0f3c07d1f161a540458003025e0c94282863d00223e1c1a98ec702ca46142418cc11aae2fac6ad8d5508b6079c39e905880171194005420397ce2f948c58bb51bde2f8a0f6c08b042e3e2c34a812f034e06841a98095076a04bc0378ed91d8d02a68678d22813307440e98088811704bc04583e906ba08ec0b8824d05ae3ec2045c099015209347c2816d0406) (ReplayFast.packedGroup 6 0x25264a3895d0722252257bcaf716822dac0da8c34968306ac0d48b4486ab2d045a18355186d30267ed8cc296b730940d78b5a968706c40d68c249683334462f81a9193919a6308866882a32d0c5a081511991301e11a822f19f9300e166889097f71ad484586d0800f08b40034bf58de64a7a5f9cbe513692fc652489c3072227825f7cc1d1b0a0cbc68c4bcf8bee3bf2111c6690cd618c41114b958b56087a429cb9502b6214a5cacccb02ae2f3a576c03500662bb25afc54b1d7a134214dc0350e39036606c80e717290a2e145829b0c050b6616c8a4292cb2d7c22c8dc091ab23544b24b818c82134a140c2810b561fc25a1c15d1685129e21584a695f301240228b8083bb077457c44018802262a5f3c9ff0722274a5f2ca150722275220dc45708351e36123861b0f192f8e03980710762458a571cae314992f8634f91568fbf1b6c31782510fbd191635a869b0c892f762258eba97b74a3c51a4bd9886a37a414a84ce961f13d45874975936e28841c889d6880325d4200897097af0b844cd4bd585fe198a13ec0a704f92f462c0862d08f511160168444979b26ec4ed8391146d1bce35f86f288870e6438842f38d8e486487c844305e52b8e4d3840113c1139e2738615094527ae305897a8de71b044f5427d8c120b84128827c8c27184c38286f28b9b1604571435186260d42220c5cd088127ae35a89ea9797390c7f248258d6a3fb227bc58309ee2022376c715104a1bb25e4c6a3104d2f1e417882d1f4e379a1dfc309077d11062209218978b1a6c79e8fe49787098c8e74bbb8c6a0bbc8d94bb984ce0c840f140cb81b2032a5dbc5f50bf6198a255c4ab25012a9e01a8f7f154d2ed611582351a452ece11a80d916690a06231828122b90e9e095812f074d2e766658bcf065e32ca5c4c24504012e1e6088d7b065a36425beca2f13ee0f5c4dc4b099612288a5bcc94112be0f6c4a34b738ba617440444b4996922daa5b8c4651ed12dbe047809115cd2d9e707811295bf185456f4b6188d245725afc45b08ae36ea5abcd991c8e35625aac3131c352d3e15d840e969b17dc2fe8666969732245bd81b919b52d2663d81b919892d1e0d581a9168d2bd64a3895f07ae253a2dbcaf50b6e48a25a1c15302be30d25a0c15b029e315a59ecdc318ee14dc6da4b398d161a4c1c142b3a2a20aca572c0dd01ae2b9259bc1011dc52cce346852696631abc8434b2f863a0e12591c0f50b5d05460a88c3e963f06bc5c84b1b831e14a205bc0b701f92c4e34d8fca96231ad483b86ce961f189c930855c961b04c47634b0992fa0f644fa428589ae456c91585fd050a46ca399c1050e6513a607a84e8960f26ec1ed8980960b185c73343178c66135c18b8f0a912f252444b894e96034a7c4fc89db08fa28da57cc61b23690d6e0b88e9685af0d6c1a4810b05ad2bde6118b59035e31ea361c60d0d852bce237846b0ccd1b0e12a86c289bf2bcc26f4af595ea06c40d78b9a95eb319c0d98b4e95e72bcc0d881a919452bce61681ad18cd2bc611f90c118fd2bbe237846b0cd5272e4fe81c913b90c6634f869d13950c5e8ac84c085e7086401742f185e20bcc044426b862e0c641358f2495d70bd417b808895d30ff45004ae38db61af47a08e9c95bf410c3334add8c2a48fa56dce9d14652b5e3028e8085770aec163860295572aac5b88c3b036a3202555caab16be06bc6144aab835606a45a5413f820a04fa54bcda918ee06ec5d7407781c201da466c69511992a461f48e1491730b7c45c4a8d81c24aa209fc14f027d219611888649513089c80948bb813a22ea0a0c14d028129ce232907494e3089c8b846f18d4e1bc2514c6a31f6d144e3518512932b1804757496b975e33d40d58cac87f34b8461c83f9140525a669e832f19f1259e44f8d4c92cb03645bb496397220cbc5be492381c23f8a46ac0d701c62e22463c6ad20e522ee1658e18917317ec3008f130ef122c616882cd092921ce7258e530a110fde58d8489091635c20fdc1fb07ed219e796841090b30c5c1a6485597f22fcc1958bd690a705545f9484381de3cfa403c99f0ac6269a3f0c0db01ce2e2a256c4ad102d1e8606f80e11aa91e569258cd48f1b076c3014789989e06c46a546fd81ae0374573433b867633aa36bc14d02ae317236ac47922d9151e2a38d5a866b0cd40d045479a4616846a84335833e02ec1f742a7854e0cd21acc5470daa06ac1ac46d596c206a45a646c989ea1f82325c8bb195919263248c89188a06dc66d46498c9232940d88c2e8c9306b47a942c989760b222f8c1ab173917be8518aab144517b611a8e8e8b4f175c4b5896912c50d9e1b385a716ca06bc61745d792de25944b7856112cd0eb668883ad1821169e0d581a916a5151e61e8b73036a320a067c0cf191d140e281919f11623c3226dc4db0a8e169c6a445b7988206ec5bb45b5806a3b6a065c151019516be04a80bc8b53011c74745a7856a347a2cec6b90d6e28a2065c35f0195166623391cc8a5b021c296459180ea01c42a9457d810201f42a9452d8106154a281d19f185913fe125808a89bf310466b81b71909136e2cc8546899f11e48d341e1847a078214bc6a313810a1e143829688bb1b5433786d68853261c4ba81c912ed0b6616c89868813440c880818687ef1ab482d43eb87b625ea1efc47f0981)) (q (ReplayFast.packedGroup 6 0x356424484cb243a046a22fc18917d635641c9c50d059b15bc6ab41338266096681091448267062c58a40cf9ab2330404182590ad604cc6ab8d4d095e033c6a88beb0a6e311a12cc2590afd04ce01c8cc1029e020c0238d590ad6355c2858453096a2e2c06b92d3038e3b3c7478beb0eae1d6429b822502661f446a88b151dbe014c22f80f5031e38846478d410726436212cccc1029e020c6ac8d55254e1d543ab87451d921cec12c8c8f059a2e2c8a28b15031e064c5f58d47020204648199055064a0cc41ab8d4119f605c47ca42cd8596020c0a78d59254e1d6c3d680e50976132c2418489162a063c7998ad117d63d344b7910e84b33304041814f1ab23554953875b0f5a039455081730e4e2c5412c82cd17160b2c75f8f3315a212ec7a6828b0b4e06842658521090a3532166c0e50106053c95387551da243ba12cccc10106053c6aa92a70eb61eb43aa8ed101ca120c26590ef05962e2a067cd59019e2c5424b818f191e12bc6a8844d0a6e1f3450685650abe3d1452b413388a6142c88240cf82ba020c06e81c70eaa3b4425a80c71715020e0e18083026612d46aa82cb1906156c6ac80cf039e2c543ad84890f5a132a020c36d0081033e0418c4f038604cc3c480cf154203a475f8f33031e12ec25e82cf059a35645f58d511a4609641138cfb051216bc241849512cd09660418c4f0386033c0998aa1031e03a425d81931e663afc2da84b51aaa0b2c64180470ab6472c24182591d8d16d601a803317d6063c58a42cb889612f46a8428781ca035c6aa84b51715020e0418d55096a0a1c6ab80831aaa16249238995028a05945f5814900b22e2c06b81b31a960de45a582ca8b1311342578d50859700d42ad8eda8107491c4ca814502ca05241438d570ab6115c58f8027010601645c581b31a960de45a585b48107355c22b80e502ca35049238beb006a01f42ad8aa101a212f46a8804b01060b2c44885b504723c9c2c48d5a810735440258dcb0552355c22b8083010a0d5c6918b4b0e36374c3b8863d041a17542a34b1f932a051403e8149009e2c7c6a581ad0366323c5c5809b22f23cfc780802e963f0a1c6ab8457132a05140b292470292156c1bc8d23169601242dac0e50b6a2faa4cac2870386042c64781ab171612d42bf42878ab62a840b38995163e352c6a090eb20d63e448698c8f005203fc083837b06f22cc40d58beb1a462d2c5c58049190600d455084bf096a12f425d8d551aa2112c4698b35154e1cfc2828d4721be33ec143852d0401320e07284b51aa92c7e4ca90091a9526560d687f3a1d6323a2adc14f02aa313c253d24717d512861268e0688572ebc5cf8ba508a24432180cb1f18b109be1378e50858f10bc24f426f8bf60f9413790bd1ece39d416383e504ba1fcc12180fb0ca60c02137c55b04dd0aee19181831e7109be1f289951cea188c371826f1bb23ce415d831b085509be05d83e504ba265472287f31cea090c31186e32082060c0c2826f005e194c253442b87ca265405d825d1c8a1fcc73a82430c4613bc191826f0ca63d9a137c9951fc20c0409880f709420674215826e99033a844e04c7d906220bc3f387c90c864764366488ba18247fa276c4ed111531ee28183c323a126861e8818d211d0fd607989a083db07b420183f48e4f12243934c799da21c8c96580c498e70404288811a98e33ce46eb8dd88bfb0e6420d45e18bc217f2637c5c71dea43048a44c6982f213cc7e34c67942a27540e486e713e50bce90c805305e5219e43383cc98c73f748fd882e987f1a6c35a92368e6f05240868c3e8bd70ff41eb85eb076e206c4168dde85471cdc48b400f95d6185c12e83e523420a8c123800e98bf18343744c5b8ada3ab262bc6bf213213d46fb4c53a42a27ea378c1e50de131363f080e11e662c52625c6850d2214aa624c1791cad311e0a981011002143480e4c458d3642824d6d1a913f125b64d6896c93d718344f54c43a46a280a1fac3f5140531063448380931f1abc4c74c3f9f3a426c70d4c3d8c222dcc3314c3b904a267a3fcc7f909dd30e61fd899e986f10144cf4c3387fa3f7235dc6bb1fad30be61787e8986310144cc4c2f8e2a20cc83e4c2d8c4e37aa1d5cfc504a20eaa615c13b13c130a691d87fc984f2f0c85849e387fe278a5e3c60d0fbd1c0e92f8a268bfb2f1c38145f78bee17f433146f58c6a1bd24a6c94d133d30960d98c52984729244f081c91401306660c89529843185c12e85e2935b1bfc7e08fdd135925b64b686fe983f1adc3129264983b40e44fd4c1b880627824d6c6bf135925b635a86bf12d92a7e35a8a9e983325742a0895485a30b4420749938806264a5c0c3fd13e92d161f88b4492cb11645c041dd8d120772466c4c312c91fe630b8e2e8cdf1a3446643198d360c622edc5631c9a1fe433784730cee176c2aa43658d760d9260bc0331db9202e2f092408bc71b8c40545e18bc61782474c46311d1105e8d684168ce71834339411d8462047260ac48509a5304e07d846b1d6d29de1268a76982303cc00a4c0d8ef2233a605c8a311020f5c46f481992fa20644fa434d848e0d325dec63b1edd268614790928f3326a44ce899f0f32268232bc6dd06fd193e3278656976b39ac2954b138c1a2c4a5a5cbb5184d2d165a581b3035a2d925a1cbbd035e2cfa5a0c6112369) (ReplayFast.packedGroup 6 0x2dec0548baf015e2e7c245818916ca2dbc1668b9300a22e1419283450c8e2dfa057c07916f602a40c48b6516de2b9c1668b9300a22e140108075015e0c941a2812f16fe10dc13b8483204902be1668b9300e201cc1d840a995ce0b345c98053174201445c2804f16a601c459f80af16fe02a419e858f176216847ca91ff11950cf659f804f16a60c9408c873f0f8601445c280af16fe0b345c9833d029a01e45bd83d300a62e8403980591f62163c5d8822d0b42113c83085c1000a0b2e31e8e82815f09dc79d40a9973e013c5a9814d0202014c5d082cb013f2db408d407987a6070c05480af16fe01e457386fd034e00cc039801f040209b40278b53029e014c5d08051170a01642ca8505013e2e7c2c7852117622eac11685371d55027e0298ba10b2a0e4c282803300b2104c42f876b0e320d1c3974079815202bc5bf8073003e08040298ba100a22e140278b5301760a3c002822901c601e459f8595031e0e9c1c98b65013e2e7a03cc04f16a6014c5d0828b173e112416580788517014c5d0804f16a6008403a858f086e2ec4282863e815f02a40278b53029e014c5d08051170a01c40398037044e02bc5cf834b074e2cfc79d828b04da1cfc00588d317490e9e0298ba1009e2d4c2ca818f0a0a0e4c2908b65175614dc3e6434b815e2e7c0288b85044e00dc054804f16a6053c0298ba100b22b9c37e82771e762cfc2ca8505072614849618baa815f01445c28227009e2d4c0a780531742016422480af15ce1bf413b882b068f122c5d740af80a22e1411381c3009e2d4c0578b3f031e0d9c1a3834b17490d1e0e1804f015e2cfc0c7836716ca0f4c05485951ce214140298ba1089201445c28227006e2d4c0a782cd172601c4037807300ea01641a3801504da0e9c1ab81330e9a1d2c3b887691d1a249c8b980e305522ec4002865f1c810d1e0e1804f06ce014c5d08b53029e29a4241834701c610ac00240af80a22e140278b5300a62e84038806f00e601d479d826d002a120c24940a980a62e840288b85009e2d4c038806f00e601d40578b3f088a1bf407180a9000a151c5bf8f3b04da002c25380148a8f014c5d0804f16a601c400d8073051e347400584a789062e7c249c89f175d1116192804f16a602bc59f81190e7e1ebc01a814f00a62e840288b85000e2ec42228b7f0b1e2e7c165885e888b0c940278b53015e2cfc08c873f0ece01448678b84815f0c940278b53029e0b345c98053174201445c2802100ea0d140978b7f088a124c5738277254a2abc3b284490e522e7c89a80ae892711140288b85059a2e4c1a28b7f044e00dc097804f16a6053c0e180531742008402c818f16ca0d9c2498ba514e62e7c22490fc8927112c7474445859a2e4c1a28b7f064a070c0298ba100a22e140278b5300e201bc039807514d21bf407180a9031e00143558b6506ce0414215801504da3fe43b0874521c215ac5d5442b80de01cc05d84930606309c2ef4393889211345cf852117550b3645e804f16a6014c5d08537175615ac1668b9f009e2d4c0298ba10a6e2eac0288b85045601645d285910a0a15bc2158b7b0ed62172166c04f16a6014c5d08537175615ac0278b5300a62e8429b8bab00a22e141158059174a112c2c885050a4215bc59f8b7b020202a477142cb8a222eba145c33102310a1e22b815f0e3508360248f3082ff0d7c099c14f151d033e2318b950b561112041c94d147500160678c4f000a052c0418d5702b246ac5f54083800a15bc2ad8cc0800b033c62780051aae1fcc0028d570ad604cc66080831ab2355495387551da21c9c58a80e502e600146ab80cf189e2a845358b8b09760b2c95b8ebf1dd20684241828b15a104ce1668005819e313c00284a6824311b48ae40059ab2033c627850d000a05940908cc101060a1c715810302fd04860678c4f000a05946ac850d006a2a842b988851aaa115c1c98c8f201e040c39c873b0e46051c1ab83731a460124090871f0e92089c6ad858d19f504866918061189a1f8415484bd124e083467d858d0a8d00166ac850d1a8204cc8078c8f000a0484196818d1a8d0e4e06792bb189d00160998d411ab2143401a853f198215fc041918f050e1624090800507263a3c22fc759072e49f2099c73b0eae04cc6608287072504ce6a08133162a356428687430fae45a46ad873f0ece033c627816301e2117c2368ec522ba091c6918cfb065e433a22fc45f019e313c0b18d4102662c546ac850d0e861f5c8b48d5b0e7e00d45508d5508ae4aec8528147191e16d402c8e8d16963c9c1bc858d06fa38b22dacd59097a06646a88d47009634fc5538d4d0b1e3c9a22fcd4102662c5407880cf189e058c6ac850d0e861f5c8b48d5b0e721c8c95d8c8f0ae635543f084bd1e6635440a382a91a7e0d5c6a6858f16c233ec4938d2282671cec3ab81330b6a037422f45b58726117e2b98cc08727020c0e341338e7e1cac29f8d59019e313c6aa857f0912058c808817e819f033c2b981331ab215bc6ab839317d6355422b8c8f032a2c543d0808f0912483405543939ab20e4c0998c8f029a04142b98d5502361ce4768856f1aae115c86a85371aa212f45c587e121dd04ce099818917d504ce6ac85731aaa16d45c5845f029a040409945b588be15cc6aa818b162a06243d08beb029a040425e8d510896))))) (q (q (q (q (ReplayFast.packedGroup 6 0x483c467420191ce224c451847d11ad04e639990f0819b007c06684dd119d033606688df11ae1a6c47386b5003e15cc2b886270c0a498c4168c7d0b72111446240cd803e01c400e80730ae215cc066807100de00741f386ab15521bdc7388b0c81930f6c42d40539a5e0d7c6b2404389ba007a010c053009e2cf200fc0c9003e233c01088df11ce010c8cc88c50bb622d2010c04d00de014c02880731552008203ac6a10d4622dc0018880808701bc0298051009a01cc010c303000a2ef43bc401f81921024209801f004201c40378053009a013c039807525024b8c021892d10a2158c54b40438856211a010ce951169007e20986d9081203240298051009a007c74a928111fe11c4971860b125a21ec49e869b1c9200345668d350272208a00fc4090c7a03240298021009a013c03a800d18d6368c6cf844b003e010c602812f0926120c22e84371b39010e00f8325081203246d180531b3e112c026800d01b6013c635863d02321cfc3d684d0803f10240648da300a6367c225804d001a036c0288d35009e31ac209863d0086007c039908d094e301401a814d099e13345ee87bf0452089c76480051a1a450c100828f1655133e0298d9f0896013400680db0c7a4aac305804f18d6053401a80511a6a010c39e871d041a0464396822b0d46159454a8e63125d129e20480c91b46014c6cf844b009a003406d804f18d618f42ca8505092611746ce85211b4a14dc0a98b5e8927036c26687bd0f7e3b4476490ef228632940c78b2a88bb12146d444138192104a215c40510d5108e1288bd0881310240648413085624f2209cf4511bd1026064804d001a0fc4038806f00a6013c0398633250244ec23886011e8a102449c892b1fba20b472e884f123a42bc0b981b502f222ac79a917b07622fc462e440987e23a5431984091d2a0fc47ee88b51c9a2312204c92911f2393474e86ff0d6644821acd0cf202e249a064c0c906b2233c38288de8193108c2cf863d06b2014c02688a7019224e481a801f00e61a9c20940c980e6108c2cf88e700ea18f42ea83591d3a20bc3e488310fce1fb431585750ada1fec90485bb08ba477406485dd0c12181c204891d0df22182204c44b009e2c7420480db09961efc3d585691e9633cc63a81af109511760298051009a0b7c5de88bd163a1024157887910de0fb43bc4409809a013c5a8853717510d663728f6d0846239c74e83591232244c74a8e4d11d50d6621188e70c560d6447988c486b3108c473835908e23a744168053009a4a0449288f5102a3c3c48343598846239c74e882d1cba20bc35e86db0b0215d4029804d08ba124c47a88f925021a6c30088ef1072010c026804f09ea42bc0b9840902ee05e40ba8359087613243e088a51f761c341858f351105124e029804d1d2a466436a8863178e21d222ec84d1d2a2122222c5db102a22d476c88b688573a544968445123d108e2158422888b3a8447f442b8e0a014c028842b0b8e49ba215c92f12623a5434d8921122a39bc478442380a6014402688cb084624f48b78637125a247c47f91871d42226c49f86e7039222b2211ce7b11ae233c029804d22de498c41887e700a601440268637230e16cc26085b9088a181c2118509085624aa222cc6711f9108e931882d1cba20bc3e488310fce1fa43038509084610ae37c88b888472264486919300062232209c6f923791026029804d009e2aaa1eec6b5212a162a1d7c2fb253200121d3c7c908b90e4e07a80bc869726e44ec839114590d1e81b819307710cf63178ff485c7163434b42d99f3a0692166c9b913862b4c8cc8c811ec50a2e05d8435099d09de72785630dd907fe2a88e0883af056c0c8c0e30fd5060666d85f1194905a616c800482671a9427986c1060e1782057c6ad005e10b45a040ad88e62c3a054c10b1f0101e6893857e802b1a0c599400d80e6013c5a982cd172600345cc801501522dec03c8b3f02d2066c0c8835716ca0d9c0998b6f020a1d1a03cc0a9002a00345cc804f00f20d9c05a83c3114502a60298ba1001a2e640c68b65009e2d4c0cb8b3f175e15cc2b78ba51756112c29b90d680f3013c5a982cd172601c4039807906ae3fc419283b080f30b345c9807100e60eba00ac3b300e201bc03980750812211c5b28179118900360288b85009e2d4c03c8b7b0152065459f800d015a00541ec8f3b16fe07fc42d401580f22dec0548195167e013c5a9800d064a04643a087a3175e062c0298ba100e201bc039807507ba09b400a8483113e2e7c00588a31e6a2f0c1318bcf181a0012056c00d0d56237a006c07916f602a40ca8b3f00a22e140278b53003e01cc0568f3b16fe080455488df00f22dec0548195167e01445c2804f16a602b479d8b7f00e6007c10080bb116a01e45bd80a9032a062c5d78b3f00a22e140278b53015a3cec5bf8073003e080455480bb015e0f5c1478005045205340808b6500a62e842b285630236027c39c873f173e1d3c39187c30b1e0a2c0c08bb100c600342d0905f05c61702057c88d1106158c44440ad80f22dec0548195167e0b345c9801f04da2e245bf8331110102a603c8b7b00a62e840288b85009e2d4c00f807300b22b9c01980a903122d945d78b6f020a02bc5cf84490826122c13b85950a0a108c3d487a70e121ca40eb80ad20562dfa13bcae700f2) (ReplayFast.packedGroup 6 0x16c56186cb0472116c2e187e30f2e0e7a030c5830a1e109a02dc37315460df41bb835714c21614030810f06fa0ddc530868702a602ac54c806104820dcc551805d157a0d5c02b804b089a08ec55c80e700ca2ad42c79003151638cc01b8a6d065e016a11dc05d157a1134025805708da3b1454080e300ca2ad420c858f0906125c545834314c502ae030837315460df41bb835714c21614055810f8d2e2cc42c68e33151629b419781eb0ec61e3c43240ab86fa0ddc5308687021e02ac0a9cab708c6238a087c37d14c2043c55c80e520da2a02087c24108da3b1454080dd01ae298c53282c11e6502ae02e8abd089a012c03083731546015c2c28065156a163c8018a8b1c6600dc5368719065e08ea032c05d157a1134025835700ae160c2c08039219201ac3c987b70f4a10fc21385410a1e0e7453683251c650186120837315460df41bb8a6100c2054c1188235021e2a2c54c81d90b1e0b0c55a88e90156204c0b0805100ca174417e83de8157107414140658b06014400e8ab901e6298c24391b680bb059c02e806501562a4c1b98aa30472449456140ab80ca0174115822d1546449c561406580ca491c87581a080cb0d5c2c2858100ca2a4c105876d0e7601749238a6d02ce4aec53c8ac1015614448948ab480cb01942b78a8080cb01740328ab508ce059c2a9406580ca491c53684098a222b02171c1ad1e9e29e2033c0e501c62ae454c823d082501961b98aa3248e0df41bb805d14da059c1ab8a611cca0cbc54580650d2e164c43b8ab5156e012c42f876b10ba45f455c406582ce1a1c88a405da48e29b41ab8a610a0a017454080650a3e14648148aa302a639941978a8b05c6019c19fc58f15850196356806485c71db439d90f721d629e2032c065248e14ba0a9ca61045608e41188a9315862a2c1bb837d05c50196087906a80bb14149238a6d06ae015c530858500ca2b0c2048a9902a61e9402e8ab50a3e14642c790291516301c551832f03d642d470641538a0a491c0a98a6c80cb0194282924714da019c55a805d0f4a054e3a180ab257629e2055c057203d019e1ab8a610b0a160428f851920522a8c11c820b204e2a4a032c505248e29b402b876d0e764aec02fd01f14f101762c180a50941015e53085850b02019402b8a8102aa05740ad814f14da2af45518a7500ba0d5c1b5837306ea4b6c5499019067d017602b8a81029e29d40aa8f9d14d9015e0338057015229d40a6818914d9015e53c805714da053453a8159157a019c7c8405780ce017c02e80570b0a160c0ca8ac114c6023c7ce8a7502a6041455e87090e4a02ac24484a18af22ae219fc5850941019e02f80650b0a16041ab8067157a05640a9815f14da29d45518189020e0dac1b9837514f22a4c105876d1d920cfa250c325068a128219fca61032a2b04531808f015643fc2418489156a2ae428e8b71067d019e0338a75029a29b402f805d00ae16142c18189032a2b0453c8a63020a023c384872521fe200c55a470b832a298a250c1eb1515019e1ab805d00ae01942c285830b02019c53290a501fe042c0838a7914da02440ab870b15461db41b9820b1525019e07590a500ce01940a585850b06160401591c1020e0aa4536815715460dcc1ba8a9304121dcc3db843d156e11842508b668e4f0b04811470f969206b40d98b5885db0bb43bf92b48e1b186c31f46fda3ba314a37bcafd15ce06bc585467387fa19ca2a7c6170aa2153c2bb84930ccd1bb626b86330c2a2f54785447588ea11dc38446e58e1e3e6a359c7c509a11aae8638f911f3a411232fcf4f06fd191e31e82fb000a2f5c4be463f88f23dea2f8c269030a0f322f1c87d13e91786351869b1382000c52145df8ac241c22dac4f50b9908460fa907b200208448dc45b384b6478a2d2c6370b49169e8f981a2857f0afc14f45a387f2250c4b044a98952180a0fcc3a303f2400a2d0c9d713ea072451044ad81de12b203dc63109d601ea169c2d304dd165617d80048b23373c93140af885a007a006c00d015d09be006826e8b13003461e400f801a003a2adc00d0ff1151e0068c2089c7003460944cf801a3c821efc00d07bd13360068bb4894f00345b9426b801a09aa16bc00d05ad0bc600682f089270034575447f801a46ea04cc00d0131117600685a2888b003486e4437801a178a215c00d259107ce00681f28827003470e4409801a23b21f6c00d10e10c0e00692be85a7003454840b3801a02ca100c00d101904e60068f248263003478b40cd801a3c22064c00d1205022600684e280eb003476b4073801a3bfa038c00d1d6d01be00690e880a300346fc404f801a3b92026c00d1c49010e006847e805f003472d4021801a39aa00fc00d005d0076006808880370f1c1e081a2801b22f400680cd003e15c42b9856b09aa006c026804f06ce169c010401b801a033400f8071003a006c3558aa902620e4c0cf400d80860804473800d0766237c46786050c4e01d40018c0b1eea22f2006c20111ce01c40378051009a01cc38388df11ae233c34d86050d6a189c00183b11102003418180c9000a3d643bc83f105a5003647386271146033400f84c31e72376418d83f11126162c1c8883123b601340068051009e326c62e8d2b012206d409c42018dce228c8eb82db07da1b9c1008be307e2239c46b888110b6)) (q (ReplayFast.packedGroup 6 0x17402fc1af096a299202ec05f02d6014454c846f001229d402e830322ba2a8c0658a9280bb16142c080f514c6017454982af0546082202ec5ab09c21fc202dc00914ea1ec43d4876b0ee23b443ab805d1502016c223806900c6114c228845508922af455c8ac3156e01ac536806701de03d4532821714c501ae0048a75252606bc02f4067801229d42c2858102d60c0c8ae8aa3250a2a4a02dc05d15021ea43a287a50072002453a805b157a03ec0828a6d02d601ac07180e500ce037454c8ab9152629e4271817f154501ae0828a6d00721e9402d8abd001229d4023805700d608940388a99046a08bc5518a8b068a38e2038c00914ea011c02b87a5007201ac112805b157a0414536816b0f521ed42c1858108262ae40388a6501da3cac08e407180b62af40828a6d02d61e9c39487a90f6a00e40838ab700e203cc8d28a62820f160c2c0843c820b1e943a1800914ea015c6398ac081f7002453a804700ae06a40d781b114f2299455992af1532038c0358235045208dc1178aa315262b0c54581d906da0b3c7a8405b80ba2a043d28743001229d402d8a6d0202143c8c740dd81ba01860c78a6280b700e43d4805d1502018453c87a70fca1dac3e780570bd2176433d805b031e2b04531848b0ad2159c76f8f5d21cd01863a2800914ea011c2c28583027e041429b8709156e024425e8a6480bb1ea401c80610ade2af4287805d14d901c63d287b1001229d402380570b021184795822500d6036c0738a65153213fc10d807104862b0c5498aa325ae2a2a055c00914ea1604229845108aa112455e8ab915862adc0b780f90242133c8858a9315462a2454540618f4a1d0c0048a7500c21cb453640618f5200e402ec00914ea011c2c28583032a06245318a79011e0414384400b8aea2b12004c05d150200247ce800b157a43440d0400b80123e74536800b156a114c28780610f4a1d0c87b8e6d14f1002e0048ff300162a6402b8a8101561d6c95a40ab80123e4455e87670f8600247ce8a6d00162a6484d8aa3046a02ac04a8ac30b1e2a2a069cf9d034d023625885872262077c254400b801601de2b88ac480bf12cc532400b80ba2a0455c80e50012015c2c285831f3a29b401a800b14ca011402f80ff021629e404881ab00ed017e00481488017023453180091f3a29b402e8a811572017c55e845701ca002c551809314b62acc0a48035001200a4085894b14f22a4c0d6804904560ed2046c0091f3a01740a480a7227101de38492a080bf002c5518ab90012015c2c2858302ce119c02f8ac3049613fc0268a6501e601145318033011a050c7ce80ff14da1b94282855280bf059c00480570b0a160c11c845900be2a2c121801d011603cc5328a63008a00cc829808d0e1203fc0a1405f847200248688f9d14f229b480a809480bb058c004814680174754004c05700122a4c03b816506de2acc02f8ab500160894116822915862a6402680f701da03cc5408a6514c606cc15a8ed28017041c536803500be2ad403b816500122a4c024805d157a0d5c02b85850b06160410587730ee21edc0058245021e2a6407d8ab908ae1c6c0698371023b10f455b40fb88ca03ec148410f80ee002c12283570b0a16040048a9304161c8c3aa810714da00d402f8ab506de2acc024805d157a015c3888ab908ca3b141488a8101ea03bc5318a6503664a52005c3570b0a16040048a9304161db43b1805f156a01dc0b2805d157a2a2c538826d021e115c22d8ab9158601441268a99001609cc531410f86ae16142c080091526082c3b68763151629c403b836b020e0d4c3b987e30ee229b401a805f156a059402480570e36034c2158ac30b820b9c90d8a98820f017c55a807706ea0dac0048a9306ae29842c28581020e1474719904d064a2a2c113901a80bf01dc0b2805f235629b202fc05d157a114c03b836f15660024549835700ae16142c0850f00c21ec43d287710e86082c107822905520ad454c8a6501da3cfc02f407780122a4c02e8abd06ae16142c08aa30456082c3b6876b00ee29b40878ab508a60182087caa300122a4c11583570b0a1604105876d0ec601dc53680951516017455e87730fc602ac19f40958b0a0cbc0f5407780ba2af455183570b0a16040048a930456082c3b987e301562b0c39187550eda3b240b08077156a11a404a8a810312065453c8a630066043c125824715324acc545410f86ae16142c08009152608ac10587710092017455e801d1d8a034c1438ab8812b015c95a81cf1532034c125804c80ef0d5c2c2858100122a4c105876d0ed6017455e858300cb114c213805b8a162b02004c05d157a29842c1837306ee0df4551805b0a0a01940b0851d156a114c21387b10fb602ac56180090b1a4452004c05d157a0dcc551805b0a0a160c1bb837d14c2019428e8ab508a6109c3d887db01562b0c3b5875702c20de45598057151608c40048a8100ee034c17181c480ef09047038121156e2ae4025885c8013015c0ca8ac114c6002403b80d302422ae2032c05b06e62a8c1be837700ba2af41ab8a6d00ca1e3c3f78095156a02ac561858f10ca2a2a055c5810d9608e422d85c2812b0174520805a80cb29b42828aa314c21cec3b1811d151607643568697004229b455e8ac1201e29e495d8095034d016e1b98aa300ba2af41ab80570b02) (ReplayFast.packedGroup 6 0x53c5cc87950e6100f666a8039000e31940a78d9900b2364c2bf85211b1a1144242803c80b3335402f800718ca016c766805880b715ac6ca800718ca14dc2578d8e8073001c6328cd50072365402d8ca100be3b3429b8d8f095e15fa02dccd500be00e40038c65029e15fc25a8b990f2a071c3aa8ed1031e031c593403980721ffc6c640398ad6364c6cc848508a233540038c65029e00e401ec18f194206a477440398ad6364c6cc848508a200e466a805f000e31940a78047164e068c084805b03621e546c592af000a075c6b28079209a366c01e82371055016e2428451000e31940a78ee880b3063c650405386ae001c63291271c3e014a02acbfd009714346cc4033a41a4472003c0070ade001c019804b164e038407a404b806601540258d8e80ab12f45cc805181b601da025c04b1b1a001c0488d6501ba06546508bfd1b2a36640af8d3f01e9012e00380911aca0374019819519422ff40818d951b3214340258d47201e1d0c3eb81630ae6364c06d91691732366c23484fe80972ff402a80631766039c02e40339b2a001c0198b27032a36645fe850d01ba32845fe8103012235940af80511b1e012c226871f00d6027c6c6405181ba3284081800701e202446b2815f02c612f404a80590e3e089411c8e071b3500ce0488d651b2a057c06e8ca1000e058c0288d8f012a051492380ff17fa12bc6c9803300b6121c6c6806700d61c7a019c0331aca36540af85052462019c25e806b22462e6438c848322cd014606e8ca1006602446b28d9502be012c22680511d1a1cfc92380cb17f9014606e8ca1011e02446b2800702c608d411c924700d6351c6cd80a500a2364a048c00702c602ac69790090122362a055c373028d02460558b9901ba328404881b9000e03e402c8ac9110a1abc0b182b501de031439a80e306ae3e447ce87d31b2a2ff46cd815908b60a6a071c0ab1732037465081b9056a001c07c80ef159222140718b27032a2ff46cc8c790e72403c2b78d9481f3036c07ac5731b2503be0038ac9110a1abc0b1822d2212366a071c2b503721abc2f2891704da1cd43b789271a122e242c681d51b3608b483740dda576001a055c00701d612ec56488850d5e4aec65090a5248e3fcc01491c117fa0d5c1b982a90c7634bc2b78d99034a365480787390e46249c6848289171102966c692311a41001e66a805f1592001c6c780a52506328405580dd097a2e6481e815517fa3e7488383751662146c43b40dd99aa02949418ca1015640246c580071b1e017c6ca815d038e1d5476884bd1732024443482b121e60aa46a38d2f04920dcc84e88da814b001c6c784bd000e363c06e8d95012a335402f8059248e029206eccd51aca056c0038d8f00be43ac65080dd038e1d5476884bd14d62e6206ed0eb194233540d5808b897a2e62003ccd51592012c06e816721d6328495b8bfd006a001c6b2808b035606b48358f9121a62e646c58023021a0d5c1bd869714b600140eb92d9089e3c1c2c68d9a8117001c6b280dd21d6328495b8bfd19aa055401a81670096017c0e681c71e0e1d543ac8ed1207615ac6cd8d9308de091c2259191003a17b45cc80ed1a8d001e06e90eb19424adc5fe810319aa055401a816700be02ac0e38e2b0eaa1d6c2828ed10ad6449c6c98d9b2322234c0038237173208946978d4701160b041b990c481bb491c6ca844d19aa0574025805f17fa02949418ca10156071c3ab873b0197403c6cc40ab835a40246c540a597fa00d466a8d9502ba02949188edb00d73594118806a814b335401a815d1db6359466a815d039e117c09e406b80d6342204ac45700ef12bc6c94071896a364a035cd650472163c6cd406780960164032c4bd1b1d0186033806500c1019e2b58d9308b2449c6cd406180c23192032d0eb0ade200c0d0406188ce01840b5855280c3119c2b78cd500be01840b8855280c32ff40f28d651e0e0e1c75c405f81ca035c02ecd93096a2e6202dc923203d015e23684d90039002e30d86ad086a42e476c87751d2611b42ea400980ee002455e856d15890026004800b1501002655c845701ca015c536803500b600242868ac0801300248878a7480b7002453a81af01f629943db805d00bd015e55c800914ea015c0d48a791582063c02d8a6280bf12f455b405b81ca115c0198489239203ea02bcab901ca115c0048a7500ae14147678537156e12f4532805b1da21d54447405b801229d487780c700bd015e072845700b62ad40048a7500ae071c3aa87b500ba2adc89184831dd1017e0308a7880bb160c2c08537087d016e02e8abd0b06016c032405d80b6160c02e8a6d00be1024213405f80ce2ae4235805f150205bc07c801d044a01745368455089202ac5618ab70eda133c885876315460254545405f80ce2ae40048a7500ba29b4080805b0b06017c560851122ca018c213405f8012017c53a406780ba29b402d85830812029202ec05b0b0601745618455084a01c4035405d82d600e402e80671572014454c80cb154603742bc8a8081bb002453a804700ae0642065c0671572160c02d805d084a05ac1f680f51582122c53140718aee2b12033c58300b60174033842480d72ae4033c485158101760b5858500d211442248ab9156e014454c805d150202ac07c876d22161d8c54581e904e61c2a02ec00914ea))) (q (q (ReplayFast.packedGroup 6 0x1e743cf8715032228c20f4cdcd07a61be48eb81c703d203320efc6f903bd01be0f5806f13e907ae0e386f923ae01bc0ef41e987fa207c4dd8a37241e2602037d18d23ae1b8403741df819a289451089b712fa2e0490741d99e9e0736923819e838f475c38286f9130a1b9c4fe8a47137e0f5451a81c5903e03320d4c6e7038a07b406687050b5a0f4c0d489cb038e20bc3c5929f08fa27dc09d86bb23ae26ca0e2c1c523ae26c20e3d263253d071638285ad07a606a44e586f913a610a494f8eed241d06a694f89ff13be290c313926b0df2261a0d2cad10c6646ca0cec3fd02f20efa0c8c6b909ea47f491e418184a2095c4bb417fa47a37cc7fa409181220b620b7c25b063a08420b6c29f016e07bc00e416386121a7c404415993fe15044fa4153800626ea0a6c3e903f2478431180bb011216cc23f414187c6062408e413f96921c3c64981ab171d04f610181af1849048603e8e16823b0c541a741199e660af4177811882370a4c8f24119a2b62b42087c40513c504364c989a8820f2a1c36e405780ae3bea082c3d103260f22081c64d0caa180a080c60f0fed03ee0fe80510039023626e808d0c6619a2046c08d01f60c5426e80f10202389c065816b020604bc41f9280820705ac5db812f224904065e1812f0af9023618a8353011a0f3c13183f5033903fe1b4912e811b0c5470d80fb02e20d4c26e8185034e0a3c1fa91e9011a0bc207dc4dd0afd03e66158a2e81ef09a400f40f5849a0d32078c2491fcd03be1218ff681ab0e8c1d2801c81a72d140c040cf8f7a132a066c0cf019a256c16d895f01a625844ab895d25162552069c95701a6257c2b18951019a256c3ba80ce81a703344ad82db019d033606680cf18b6257c4ab80cf01a6158c78a895081a7257c4ae864512c103364ae80cd01aa034c40d40d592be1a6c4ab80cf1c9249cc4a8800315ea0b4c5bc40cd81aa25744b086b50c4e033c00189470d3e1be44a086090d52255c282884510821ff440786e7129e225c907830907e2168c07189591d46372c8d782651d660332071c6b50d3e18242dd85b523ba481493f86cd05ce0b942fe40d592ba034e2c88960819f034c06a89530bae033c4aa40dd813215fa06ac0d312a2254c353861312c225744ad86b50c4e39644ab40d392c2254c069895f12ae15843508f6512a9034e4b0895d0c3e255c4a9895518323d14353870512b6189c6a18c570b7216ec21c859712b21b9c37c90351116225a067c96112be2574945895681973bbc7fb893b058a185c53f40c7881a3a6c20740c59a0e34041988d6081572fa45ef82af167502962b090b6813f15942b18a1c812b148c8e140918152034a046c6150ce9022e30b82a480f3124c33240778882084c04c40718dee09d4002406f88f23b646f48bd90f1a18dc005406ba48e3d3c0ce406987de2b4c00340678c2e38d2032c633102d018e1fe8c6880c3035c969405b897e016a028c6ad00a101060438040805b00b42d2405f8dc2232202ec47922a9016e07682c880b3012460b4055a29e2e02029cd6f06563432028c433094e4952025cd6f1b4a1b2c6d540418d5a10cc895917e807b1a0c62040398d6a0fec5e58fec806711bc8ae400983be2e52003c039000e017c66a4007801236540038c65006614dc6c7808b001236540038c65006614dc6c78051007100ce01c800718ca00f40198b9901aa06d402e8b26806700e4019818b164e038403840338072018c0048d9500662ff465090d71b3100f60048d95000e31940198bfd188e366201cc0091b2a00cc5fe8039009600246ca800718ca00cc5fe8101029a2b2486a811b1b5e115c229845b089a1ce46c98d8d1b36363c2c38745096205041ab808d1a5e0d841af8d8b1aca12b42678794807300246ca800718ca00cc5fe8101008e14dc6c78039007a43b403b403d800e31940198bfd0202053401c811b0e861f5c39f87ad0012365429b8d8f159201a42a6804119aa00f46b2924d046a08ac6a38d2f096e033c14082b90c9d00f6034822502da00f46cd82370b7e351c07b83710ae636346c98c151b3100f60b6800718ca00cc5fe8101029a133c2318d93097a01bc01e40418072001c632803317fa040471581c3001236540038c650a6e016201cc0091b2a00cc02a4009800e31940198bfd0202053456380090ade335402f8039008238ac0e385050eaa1d5c3a2873b100240cc08c84f10d4a0c1c1c6909f1aca1e0c89383330466366a020c04100a615ac6c94053807215bc66a805f000e31940198bfd0202053422584591b1e366c71581c70a0a1d543a280532065010601c856f19aa017c0038c6500662ff40a680350b5100e62b78cd500be001c632803317fa053401a80470f2a06a40d88ca11b1600e49578d93000a3664020805b0fd61c747468b371aca1f0439f85050a2205c408c8d8d064a119c030912d1a12366c1228965061a1224593405b8ade001c01c8d930f2a112c0324041845208d41178d2f1aca0104684403d97322c9c12c8d988073001c01e4033807203d4019856f007100ce02d8d9508ae2c9c0708d990912019c0198ca080cf062401c405d8316328202dc195007101666c784bd0f2900f625a8794807300e4282800718ca33540a7805f1b3200f459380590a4215ac6c691171b25016666a805f0afe12d40038c6519aa) (ReplayFast.packedGroup 6 0x49c06689dd146a09940058a2b14260adc727412d947a24d44d14127943e00be5238a2b0d7e09947af8a348017015c0178de91db2091c21a861b08f2002c1458efb094a231c31b81db0d22126202bc4791bd23b64123812b00ad00be6f481f71db210d430d8127118e14a43488501004200bc25280971c260e6a093cde903ee3b641238127025a00bc02b44259fbe31c416d44238d6a432a20fd0bd230510761958d0f0d96344a20ccb4317a5104e54e820a881300bc7fe43ff9772007a07bc0eb01a2009c01180f706363e021f7c2cf09350f6679981a285ff0bfc0768bce855f4a7c19f8bcd12ea41fc1a540d3816a43ac06942ad9ad2115c6b340df81be0ab2055cd2d01560cb45c88d27055e34f21c3c321070d0cc6198827486fb0f644c2427184e23cea16ac63523460fcc85383ef0c6a468c1f990bb085e0df207dc1d103a603ea08ec3e3025e1a0408e91df05a90fee1ad857e87ef0f6436143ef849611a404c43ed87e23eb21f3c983137a0f6c14043df96ba2d1c5ad43d58e0237ac7268a0a877f0f8c00342bf800601a20a0c08d02823eba020c61d07c20aec78f81fb008210b404c801f030a47d20fac61d04ba0c8485e81f520f60afc27743bd89ba0bfa17bc2f71d850ede8028e491439044e16689ba805705140158112876b3f7c14d43a387760ff4624439d89ba2eea08bc541238e13c408b851685573fac08b91c68453181436c86b70b76189434f858b100a21cc0c088f707ba0aac417822901ce0e64193853308350aae36c85bb0d3e162c97388f707ba20bc28383271f75084e1db882d07ae19e47528dde807f28dc1ce89c10c7a082c0b4821305be39d450a839f007e208c4d286290c0a0f9416f8ad908f60aac5d78f33212d0e7e2b18a36873b0f840b4c63d02d10e363568c6e870f1a54191841f003d04ee09d839118b90bfe5e782ff0bed0df62a882f086ef35bc62e81b1199d05a61098168811b0f8c04643758ac6289a1b8c955133a0ffc4ec4369a4da04c21b0cf6305690d7e1de82a485b70b6c2ca429f8be617fc14f434f8c7a084a1a6c18f228e14a21a2c46f02e200721a1ca7b150a06b456540f9881a3ff4208405f80be03e2166c05f05990cfe02f8bf0866b017c60d433380be2ba2198c05f1da90cbe02f8ae2863b017c5be431980be2bd2186c05f15a50c2e02f83188607017c40342fd80be17ba171c05f06690b8602f8a5885b7017c78d42d980be297a169c05f12650b2602f89368587017c46c42b980be262215ac05f142d0ac602f88dc854b017c4f042a380be27ba14dc05f134d0a4e02f8a508523017c504428f80be281a144c05f14b90a1e02f8a568507017c4d5428180be28fa13dc05f13e109d602f8a0084e7017c526426580be291212cc05f07dd095e02f89c284a7017c4f3424f80be271a11dc05f149d08ce02f89788463017c52a422d80be27a2115c05f1445089e02f8a528437017c4c642178646007a109c05f0e0d0846804924716a9083e02f8a388417017c52440c5818a2152104cc7b0b6d081e29f8c448407017c58441fd80be310c526406980be01a20f7c05f184507b602f8a2e83d70854597416d892605b20f4c1851e7105a617d8168821f183c211410d821e04320e0c4111ef6103207bd24f01ee0f4203cc631003a173c03c40bf827614f40e08439017e1b520efc5810c5611ea0e3c6db1b9e3e3439041bb987227e20d4c215008504f609e8c3516d606ec66241919b0a35fc2448b248303189c614864282ef0fdc5908d7280bf017c7a240e385f62f6c00240c7983a265a02fc5ad07ce038c02f83d30df22604037c1c512ed017e0bb805f07ce27fa02fc0e3032205dc0e386090c4e01bc0d486b50d3a498c72c88310fce060491280c703be27cc127825307e2017c75191dd13f5077e0718191038e189c03786b50302498c41887e71cb21a740bb8609035248944f980c7049e094c02f86fd10e5017e44e88a10552498c41787c910621f9c3f686b50c120d5c17282e700be27ec2dd9209240a1b3493f82070ee20a1a063c06f038e038c31381910d6a39640bb8181035248948eb89b324c620bc3e48549113a2284418869d0c12031c17282e703be27ec36386390a7227da0efd263105e1f2441887e70fda1ad42dd8c1f0d9a49fc22691ca8303038c0e39263106205dc136862707ce265c0c082e1018d06460bb83e713f105de1e980e3038e05dc7538835019a0ff440f858b146d05de1e991d701c6033440f90851375038e037850523ae292c4e289cd147616b41e986f913161b9c501830904aa0642063c60907a61ddc3f386f104f501be37381df00de27cc37c897713f211cc0e3860713fe475c4d9869f14061ad4313889d114206a437080cd24c620c441787ed0fce1f2430c89f7015a05d40bb80e30cfa0c1418587df08f6265c12781e913f646bc81c86391b960fc42dc8603097221cc16f80c683d31a7c35a85bb183e48248ee920524fe1b3421d8229073249a2071c1df13f2033450181c700de27cc0d491d713661b6c4ff869f0df225dc9318831105e27dc056817702ea13d43e487e70c0e1ad444e88a101c613dc40489fb0b0a1b1c38486370b6216e47c1927f0a121b3411a844283bf18640e391d703be37340f486f9131609548eb89c50612292c34f8a3b07a6064636f80cd1f6a)) (q (ReplayFast.packedGroup 6 0x1a6c34f824e814b09bc052831b136a05bc15a40a5850a09bc50781f50c4e09bc7c185b90b7602bc0528a0b047618740be8fd507e22fec2a08a0c82fb1a24347831b02f902be0fa8f830b720aec3568321107a41740f480ae864307d413789b5063609bc5f2832107ca135a0fac26f143105be1378a191faa0fc40f4829704de05bc13783e505fa0a140fa84d79f0616e4020416f987e0bf445988af04521ab4508816f0d8e00847e6439b86363f541f883e522a625b204ac2a71db501ee04a81a680f3109c03d807886b3103c20683790acd0d066288c91036a2e32173c96917d10b9667a8c77036236a20efcec105d5033e12c85a680cf033406785fb09da12ec460842706d215fc03382ed09ae0bd4237801d0aa20bf2067c25d0dc613ba044c3690afe44b40b88e970599018e1bf82c10169017616d827300ba01a47ef8173041e07b4056870d0569017606682db00c60a0449a82bf00b9018e16d827300c602247d6833281130b6c13986bd0b3e0c9415c860905860ac415483571cc220c441787ed0fce1f2410585bb23ba06049048c1f1b560b94173844b06b234341cd8da50ea21b3c6b7869d068208ac8d682be80c70ae416d827305620b0c1f8840704ea0afc115820f0b02189c730883121561f9c12a882d0d7a18240ef881f00c615dc188830f1ffe21cc93f847508960b9c067405d845640e46e5820f09e609d41898273041e490c40f82fd07a6242407a8e07011202e402e45778b76104a2b8c9f90ac227d2145c28b10b204c2212c34f08490d2e0e3880e867f107c31f41f3899a008409280af0a4d04760f9811c855f17c485e82af064604c2157c61b24da42f41e5818302610a16157833f052e0a145e6834b1cde12945f94285a53e0cfc14b8571050a2f322b8c6f3123515a6305927081df2fd47af400b81de002a19ec33d00150c5e18b800a8acf49dc005426b84d6002a212c63d08490bfe17f800a81f703ec00542d585aa002a204c40900150ef61de800a871b0e34005455ba2be002a24ec49d001503e607c800a811b023400542f785ee002a1cec39d001505060a0800a85b718f416d45558dea002a03cc079001505b60b6800a8233046400540e38c7a038a0d2c1a50015040e081800a820f041c005408b8116002a03bc07700150196032800a8a9f17dc005406780ce002a028c051001501ee03d800a8a9b494c00545498dda002a2a3c54f001505be31e816e8a8b18f42f043af8c7a0eba29ccc63001514de92e800a801b003400544ed89da002a29ac81d001514ce2c4800a801f003c005452b8ab6002a291c5470015147e5dd800a89cf139c005451d8cd2002a28dcbcf0015088e111800a8a33494400544ab8956002a28bd14b0015143e5db800a894f129c005450da502002a284cadf0015141e5a6800a85670acc005402f805e002a27fceb5001513be582800a829b053400542f185e2002a275caf30015124e249800a89cb2bbc00544e3a366002a270cadd00150e6e31e839a89bb468c00544d99eaa002a21bc4370015135e44a800a899f48e400544bf9ffa002a14ec29d001512e68a4800a882f105c00544b7a4aa002a259c83b001512c67dc800a895f446c00544ad8e2e002a254c78500150fce1f9800a894b1dd400544a18a8a002a24cd15100150806100800a827304e400544979cfe002a064c0c90015122e915800a886310c40054487a336002a23fd0a7001501d603a800a88f74684005446da2b6002a235d16b00151196872800a88c742c4005445f8ebe002a22acef90015114e71a800a88a33bdc005444f8b8e002a226c5d3001511262e8800a8887197400544418cb6002a21fc659001510f632a800a8877194c00544358ca2002a217c635001510b6319800a885718c400544278c2e002a20fc61500150e46308800a85f718f417d42ef85de002a1c3c66100150df626b800a86d3137400542f585ea002a1b0c4e500150d16275800a8633199c00542ed8cc6002a166c66b00150a5e34d8296850b0cfc1a5828513821a6c16682af1e2a2fca166ce6f067d0a16142833f0d460b341378e6f17e50b3619f83db130e0e441af4285867e0b341eb8be681df0cf41d4828501de0e74208855b06320fe41b08d6f1b52158c19f40ef850a0cf41d480ef12920cfc94f8bf3056f46241af40ef81de0bb406640ef89ba35fc6c28b6900d20cf431e84c90f7e3b240778b25056e0332077c3d32286037c42b8b93000a3414077841e856f137415b433d912a2b3c0344285875203345e68ab105da283c142889500d10bb655884dd0906064415bc2b705da0c5e26e81d103a618cc2c442ed8afe3e4492242b782320692135c4d715ba14d481742178642085a132c4bd070d05fe1fe817e82df18740b7402f88f200ba108c2110e6d046e079811a80a30214028424d880a0cf2109c24d06890406239862f0e0220b472e85550cf619dc080414d8d2609aa096c15b05d9049e18d89a0805f185418b400b948e00bc50f80cd146a09940058fcf024e393437f8677056d049e066800b146a049c40f89fc824f03340058fcf024e09941e989fd1426084c1be811301760534357812f034e14042b7852a801728d4132812d1c9a002c509412d824e03347e08e9d02590ade2b18fd30e2a38fa145c61b03ee0da2123c4d51f2e42f40c28130824f) (ReplayFast.packedGroup 6 0x1fc4219023019a0c341e381db0302027417f83af000a101402990a8813b00040238f3f061a002c133807d03060614799834f034e00348fc404780023ccc18681a3001742cc7fd809d10cd00065b4830d22a600040058e6d008d03862368ad0808f0c34131804707920b3c5b4800100164abc070839111210386186915307520a1400080cd05520d3c5a5800518ba333c25a929f06be053c2bf8d7f1f920ba429f8641105e0e9c0be40df87220c62049c97b1302393415c4047861a2da48a983a9050a00040058185019a0f1410b8047082e0c32047c43f00b5011e1a783768017454c7bb849b03462b44458809304c90006186915307520a140008f7707de126c1918f81058a15d400582c516d2065456888b103ba341462e8bf71a5609c4002400b861a454c14283a905522c9464d8b4b000a023c3bd40018aea0c348a983a903120a140c58aed25760c340c1818503a203ac0058c5d17ee011c36b80df010e08942b98b251b0a06446bf800101c235dc8e584590896361c6bc858f22ba10541ff40df964a074404c84450596111c0c88d7f0f4200142658ecb01bd06be6658d6b036231620c0c99105360f6c4b8417d93820f6c105416f883e128a020c41f008105b6875857e826f163c1a8413586563462099ce6d1fd104462168110821b0a5c37440f78832144474f8cdd035e2e7a077c8c11e9e25aa061d1750a65030600c8998815f413c5e140a9852e1baa052cc61193e06d45cb409587ae044a033c2591d8d01960cf83a123d1017e213855500c9014607b8fdf04c602a44148f8080831254749403f847e3b9c1d6400f87c2010414b80af014a1ad4077803f04de0f9412e805f00a2003c0868133050a423c1f881370c16158c18189bb0c5e20947ac882f10661d4c3e48327065a0e5c45f88c30dc609741f282f7084e01940b980cd0d6a1b6c15d813906d2075451384f7012a06fc0de80c1018604d4223806702d9025619683970732070c0b68edb012a07c407284430ada0fd420e416d884e111c2a1816d0d9a15440958459181d04de0b9826f04ba1b8c4cc8a0f104a20b472e84ef08e205ba099c3e504de02bc07780a50082017c028800f021a0a5c099817d133218bc09b8b1082fb0f9412e908f07e21ad41818825105e1f2409b86ce826700fc295410d819a0a5c0998285075210440868d6a826705cc35a825d211e0fc44b686711f52182c5074051807e0da40284067884e3c4417a809880a30f9412e805f01de00fc17b842700ce3c440e880510925019e033857e80bf00fc099400f807e0f9400784b0808302bc05286b504de0f94020831b1e7205cc12e908f07e2454c10782b5053611cc7f6882d1cba42bc0f64041815e029412b80cd054a0cd47ee882f0f16017c35d400f807e10bc17784270266010458d81ff09d6003c2a3404187ca0bbc23d858f00810296105803f04de0f9414b8a15146e0e7c724881b0a4639cc052416fa15e2832077c26f02de082c077831b1e7205cc50a8a21208e28da077c0af02de082c51080ef146d05be137816f056a05bc05786b507ca05f48a980cd066a083c794822a82fb00fc295816f015e1ad413783e504ba0c6c8478f3907e205cc107847305fa15620b7c0af0d6a0c2c01f83e502de0edc40d8dcf02fa0e6c295417d86160edc41087c910461eec30586e3090e12c48a98471014e0a1436786d10b721554261848d1d16123c2858a1c82df09bc505826f015e1ad47af8a0e815f02bc139413384ba0f94213843680cf43ac2b68066815f0a5c0fa8a4b147639242b1881b1ce6081418d8f39014b05cc6fd403f814a28ec137803f052e02940578173143239242b1881b1ce637ea057c0a51e720c6c94f40a5807e0a5c302826f0c4e029409980af07e237640668173080627944f685630fb102be057813387ca454c6388a15073e05cc56b8a36815f28541cf8f7113bd02961f2803f052e02bc8a981330b1620b43898e5f014a05bc1db4133815e03341f2915307e2485c6ec81730c4e00fc30287d90bb60292057c03f07ca04cc05783f1233a176c4a640af82661ad431380af007e0a5c3028c3f0b1620b43898e49076e0d3c46188bf0452010451985b90b96172404c8c7c82df0a1447b81378b720102099c03f052e09bc099858b105a1c4c0528e5e82670f941f8919d072900fe13782b507ca097401f908f07e209cc2128173041602bc34f8607041e30bc056813311ee06041ee8399072e131c16182b1083504ce139803f07ca083c12e908f07e2082c617831b03d20aec2dc85bb05e616e40b7403f84e609bc099829304f600fc2dc86c10512189c72c8041046100fe057813304f60c1c13986c104de0a4c30382d30592189c13680cd08061bec4398831105e00fc3f3878b055249fc26284c7026e08d41c78886826f100c3628a2c826709cc057869f050a3e0c06685b9050a09cc057826f02fa04dc052825302660104505417d8b720a8c0208a1d0a760a1a09bc5bd0b721ad434f862704da498c72c882f0f0e1e2c3e486d102fa0c1c20186c506c60d9435d854b026e1f5486a876914e20cda0bec041045905be0208226815f095c4e0826f015e029432289c8815f0f9406680af07e246744e28403136102be14b80af13a239bc4e740af8b1620b43898e491375010635683e520ba0102052c26f014a)))) (q (q (q (ReplayFast.packedGroup 6 0xbc06891cd07220702013c19f02a6069c1e18026805f15bc2be852d019a038c0b1856d01a6053c17284bb097a3cfc17e800306d210b406683f3005e05bc256833d09ba018c34981930b1e263a0b1c57d02ce43ac0a292470aa6008c233846f000615b426e92dd08a9054e24f80ac829f15b432440278a5a119c40191f701321474013834900c90346233855302ce14b404c880300060da42be842d01c604dc2cc91f7224615b428e80270a1a033406880cb00c504de071856d000612b409b833c8277000c2af84730fd23d2c3ee862b0a6e0a02071c56d01c503fe2f985f905d9038e0018171224e45f42a982cd08ce0d6c35784b681830d8416340ad965a011a04ec4bb15a212fc7994095960e083a039c4ad008d0176244804680070d3c039805d000602b438680e280e7003c02ec0031476189c04a805d0c0a28dc03983d7229901ce00189bb147628dc02e86270c0a01cc4d6914c80e701cc056409593f2000e04a809d1406025404e89f700ba189c0568095013a030430286bf20fe19b44fa800323320c3204ec09d146202b48cc898b09aa017430280ff144a15842ef88151046208440887770f6604ec18a83e30556292a09dc0ad00ba271430d870d07b640bc13e89a8813b02b48cc80cd013a25fc09d8f15143504ee02e86270ac239546f58ad707b60fc40b98f971371027602e8627015a13548cc80cd0d7e41fc84c84f5105e20b441987cb0e261d4c07f897d1bc626dc1f1805502763ebc4eb81730306027209dd233069e191a07fcf15015903ae7ef9153031a33d2060c05d0d4215144fa4095812a000c0668179076602b402e91990182080c0fe856115ad030605680950006017405fd199019a05e440f898b1c6e289204ac0cd02f20ecc056805d012a02fc35183092332207c1fb898a817f02b402e919912e627143138672815b011c02e80ad01d602fc00180eb0182189c023805d0c0a04ec0a986a301fd04ee2ed805c81ff3dd451340c181d60304023805d0bb62c1a075c0c1015a011c02e8a3b144a262c2b18003138a3e6440d8e731c9e28c2060c0ad008e0174302800f018228ec5128a030ac6000c04a89c50d461bbc40d8e731bea280c2ab80cc8183003c02e80c101d626ec4fc80ef8bd60332075c05d0bb6011a060c05d015a011c00180bf8bb62872056c05d0c0a011c2b290711036373c0568703147502b6023887d00b9027605f80938822091a03dc173076901ae49a829a80bb082c03d800304ae1a7c13986b50c4e0d3c0f69099105e1f2403586cf050a01740078275041e01fe0ce80cc80d716e403d820b1db2011c35682730c4e07b484c882f0006095c1a7820f015a05cc03582bf00ba1b8c15283a90d5604ec066406b89ea082c35a86db05860ac400781fb107a09d4219819d02c60264035407b83da08ac139862700f6011c84c882d1cba1fa4107407b8456082c2a084f104e6189c1a7807b001e01741528945019901ee1a781ef23320172038c4e1008d01ae2c2858302f629f2023c0471431013e4f5810c808f01c402382b5009e283c03d882d0e2620540358053141501ee02780cd008e3a747e48a11126a2752029d2330239013e50789990c5e01c415a89eb12f601ec0668c3100a6011c3718a15232e0f548a689b508ba0f4c3578f970d020e44866804f01fd01ee0668c3100e2014c02386e3056a05cc0c1818500f6283c4bd89eb1332285431791971f821ad434d914d07aa26d4417882d07a61abc1b48315023a1a0409787c91cba28341c581a71d8e1b448578b1115a2020429f84710b72411428682f31e3101ee2ba804700e2014c03f800700f60c5c046407f808e0334618807107c601ac40d8dcf12d901c6007804680d70ad414b82b500f6317c4bd4053856a011c02983f1019a100c6188fad136a27543519153126a0f4c50886bd1235014e83e882d0e26014c5058003056a1814023800f00f60432029c2b5185a283a023ca15141e03344f982b500a6266431786b5145226d42d18a0d008e47c44bd83e9121207e434d88b3115e103c364817f1ebe0f54035830f062211d409780750e721ef408f84c917fd01ae02989f3056a18140358a0b00060254060406b856a41fc507405393e60ad40668a0f02f20ff42f58fc30f363f4450589b512f6000c250404793aa27cc23e8a14800b0c340c291e9019a0f4c00f800522a60ea41428091248900161868183005a033400f8053000a02d4069816d069a069c0958046800b001400f83f108220d5c0358505019a063c59185af02da242c20c9063248901ae066801f034e491c038898b012625b2029c30d005a033400f82fb23d647a4035836901de1bdc19d848900f5011e0668145016900b60c2826910cd007e00080472046210c016834f003e0fc424c809c803f014c00080471e7e242c03f830d0306061400f80cc813b0004799802d069e122c06682d903020f9c2c0862d00f602741058273041e0ae435a84730c1e0eaa04ec07b052e2c1c4f58e490ac6208c731810f131501ee4da83eb056900b60298001008e3cfc485807f1086408c1868183030a3ccc066800b16d215fc29f801f07e210441e2807b07ce00b40b483af05b616ec14b83dc80f71b1c03d402d885a147200fc181061a42f41e4908f003e1a3c142821d06be00b478183e680a700040238f3f1216) (ReplayFast.packedGroup 6 0xf4c053810d10461eec1ba8490805b000c8cc842d06d2138c1a3800306d210b4260856d1c760d24280810920f100661968c00802f168c2078da8802707b4001820f002608ac279827304161ad400582570d3e150401682a5002e203c58e85b900721734405828105fa1b1c81c841f0a72006419840398006082c009822b0016095c107869f04e61ad42798541005a0a9400b880f238e1f1c184832904ea145400c841f05f9005e1398dcf038e005c1848274805b1ad434f830706962f8200cc0030dc609cc115820b0d6a005c41787cb0f923d1c58e842d06d204ec21c85b90632011c02d927a802f09cc37d8fa10c5e01ac14040138016095c1078013001e0ae40f684f5002e0a04001827304161ad412b869f0d5a113c1c6855b0d1a1b1c0f282a5050a0c1c0e38783101e0cdc73b8be0802f000c139820b0d3e3e842da8831105a0c1c72e82a5094a011c239810f00f642ba009c25703da09d403f82728017004c139800b003207b400b805304ea03340bc8fc30071005e00b83d304e607b414d862f213220b472e802d1bda05cc01cd0af08e600e200bc27303da0a6c3179099105a3974418877701660ae402a82510aea0f8c097801703ca37b40d38173014e42bc2ee827e80ab09cc0f6862f213220b46f2827507760332016c003025e15ec73c80fb0d610066009820e8017004c10780190016054c009802d05fa000c0668369083e420404f863f03de000c21880b9014e107c936827301aa05bc0b58163106207942c783d30eee138440f82df04f208ca016c00306d210b4005815300260bf420f926d2102027c016814d000602e420f86af00aa450425384f9074a07ba02ac00307ea163c18c402d8006027c05c841f06d249b435783e3005a10c40b190cd01aa44bc22f402d87c60c540a98273079603340b9818300aa091c41680471cba11cc2af855d0506086c33b867b0c1e1f7a00cc0030016004c1f8836900320cc41f182af05f900661f882731f5a0ccc066400b819a004c00c802d07c601544168e5d1f6605cc7d78f971fbe0844049800b07b1024e2ba850280ab09cc7e0829b07da05ba016c00304e613cc921833305221ad47948f61008e1f1c1b48479093a1084556828e803308ac009c0bf019a025400c80930026045c08e9233005a047c02a84f3102a3dcc416908880ab01545108b1312f9047e001811d06d2158417e80551442058c0019233133618bc34d836907162fec29f845f055d047608e85610ae2080c40f411d823a39542798f730825047602a88188183158c0604117817e033404a8019001e054c09b80c19152178a05fc0b30006006421180930626004c358812f012a242478a80470ac6393437f83f101f603340d081a71e9e2b442db40198006045c525869b01260c4c04a80cd0026280c0bc80bf025e02cc0f3801903fa029c41381a7008e030404c40bf819a025408b8a0302f228948238047026e07f405f41179496024c18980950026003c4c5860d022e28942b0907110421ecc3e482ab1461045e525869b146239bc01c409f8006122a049d29f012a004c5fa8f5f01263bb42d086ff1c9a00e2049c003019a2fd47af8315023a3ddc4eb81832312011c20f863f0125025651b80130d36025404f9153022e26044d68c5f1036373c0bf41178006128404a409f813e003c580409f9476033490b809f1626260204fc003012a2c04371811d04c6027c064c46d008d0256001869b019a004c0648411022e054c04a8369062a04747bb802d217a027c0c18131008d045e51d8b0113b6267c0078e690b362602064c003062603241898013019a02540168981147630dc35a869b0d5e267c7f6882f105a1ecc3e487131f4a289c08b812f0d623e1c1c5887f0a7e07dc26641178006287417e8117083e480a04ac9810c1a28ec61b86b50d3626b47ac862f133d00e678a80468033292c4c581fd0d36280c62f88230eee183412a83f704fe0c140f286b080270064518800307d200644c583d307c60694525869b18be206c7398a0304aa37d419280cd012a05e491e8fb5008e3f4427d88e111ca11c423b8311061e0df451280130e12139c09787c50e72064c264811f177d00660d283e307d20f4c037801907c60f4c01c869b0d6a317c410881b0f92373c0da8997037a0c4c7ee8e9d07e246bc4fd41bd9dda3f720dac3d3038a069201cc1a507c60f4c0e289fe80330f8c1f48019149627fc8f8898680330f4c0d2869b07d200644c58c5f103637d41f18a031ba2033200cc00307c60fa41e981b512ee006401c89eb0ac206ee252897c836b0f4c3069256834b28dc1e983e913021a6c62f881b1b9e0f8c0bfca3b13f205f661980cc82f709dc51b41718d362a7c6ea416f84e61bfc7ee86bf05c105ae801819b06a10506001814082d3000c16a84ae814338ec0504163920a0a2a04ac179012a3eaa0a9c0b3026e053e24182fc826f466402340f79602158c0f740d3837628ea068c5631bb5025633f8fb480c3083c04a8fa3001e27e2017c19f0a42054a013c56d005e14b4001836900c2009c216846f08c213942878ff709810186001800f073a103a013c55302d6000c017802708f203e409b84dc804f154c0b3816b00060da4216856f005e14b40668047004e0344069833b0832230424280f718da33740308b9e81a7032c0d240d18006)) (q (ReplayFast.packedGroup 6 0x6cc6fe8b0280432b440c98199027d006e0018263079a42f42f88d611abe060c204804709122c5c56891e909fd00560018005001a0c9414283a9001200542aa830d04b23bb46ae4015800a0c9414283a9039600541868020802b000c19282850752001400681cb1ace00246b684591ad609b46b78575198a039400a84830176134c58c87bf1d922a3200ac32507520a140e580051ad603dc02340058006003400480050aaa003c205400588220c9414283a9002a0c341318005004a011c6c2801b00250096001832516d211b2002c003064a0054012842f0012001423f8013160e0f6c2b08ed912f900160018325001a002402382fd0036004c1668317000900960018325002a0c341e980cd04c600045b4842f050a0ea47bb8033064607442ba81430c410056001842f001a002400a82c501bd00560018009064a0ea4142800d004a10bc014801507821b8c0198575033211fc0c88046806703340068325050a0ea457b8f9d033e000c0a381490082489a014cb8d192203342068f77068206ac1918f8119850096001842f019a3de42068d611abe0f1c0128029031639b46044029800635840668091162e3024244857508fe011a012c003154a10bc16280e10952017458b40158006003400483250816155412c400d80060da2004c0030b720c94004800d008e4664013801300521a8c00a8b0713021afc306866d0c560092013c003013e02e423c8369085a05a4100802703a215fa014c00d008e00242dc8003019a4664192833d002600540ce907f0052378c016cf1512f900a600186bf019a0cf427a809f233210b4410881b0f96373c7c786ff02e606dc742853d087249ec2ba809d05c6015c0ac40158006292c4c58de310421f2458e84a514490036004800d0d4639bc0018325001a182c51d8015001e2c1c086881b1b9e3a74012c44f146500564fc80ef147500360018009041e003400a880f04161a7c13986bf00260da42dc8449089a02647ad857e802b09cc2398e731b9e42bc0b980cd033a093414d8fdf04e90036001800904e6083c27a86bf00260da4192828504160a9434f8307038e000c34f85b9101e1b4c29f8449089a0372004c1ed00120c940068014804309646ae40158006011c14283a9083e42042c7833d0886008400a8003008e11e407c83691ace34ec67f84c9006e08bc3e087d10aea000c1b4847901f2359c662856d1ad20ab46f0815d0a96158448840218006011c14283a908f2005407c8d6a802b000c20f83710c7e3bb2006c0090b72003494f89df002a28da006c325050a1a8c0068bf500c201b4367401ba53e0c945838299002b4624066400d864a0a140b8929e8013000c2dc800908860034125800306d2009c22480dc801b28c40018169008e0da451681ed0c16108c18b8a270afe158c10340098006010c0018053005a0c9421e8009061a09640068575004a00a40c380cd034204ac884814506aa0f7c2078c030d1607aa006c003001210f40098053085a16e400680150036013c05180210a7e15440198039008e02e404f4021804200ec0c3404f8ada312c0c480030d221a141b48c4b0a4e0494095818f06ba2d8200dc003001a0054120802d064a002412c830d00a614141b4856d00361a143488c4b157e2aec54d85270256039c22b84d108d244243e08099154a1f44541815b0a95006e00180cd087a15d40d081250272491c45d83de801b000c01683250012096421e80530d260c7c09c801b001a025c2ba81a2801b000c18f800c8037000c349868f0d12044200ac0150012014c01683250ada000c21e842d0036013c34590450146063c067404f800610b4298840f0142140401dc1091f11006e8568189257641141c24015805a0c9400480530006033412c830d087a15d40d0812b248e44241bf83df070a103c3458c0280130c6c02983250012006c014826703c6163c0ff9109028a0e142b680148037000c00486e3087a014c192801b030a060c09c83c70076013c09591090cbd00ee18d803b23da0e02027c683009d006e0018009087a015418d86e30026014c0168325003611b41e783d1008e0f4c1f8860b021a206c6e7896d1461006e134801b23da016c1e092470aea068202dc03d248e013e2b684cc80370c6c00d83c106fe0e2453b912d2089006e2ba800304d20684092800c8013000c21e8055005a0da4192804f0c02099c004821f0a1a240403b809d00fa242c0ec801b217d013e001831b0dc610f402981030902013c09c80210306049408a837907a1013e00186e308da011c192802d019a10f402a80130432016c834924f07a60fc41bc804f1036373c448896d012601ae2b18a3a80b705cc00186e308da011c00986a3145a289c518859d01a1015600186e304c60a747ef8215030604e2029c053002628c42118a1b1ebe289a029c00300870e44229402d80060da4216800f09c646640168013008e28c451380c1019900b60019199008e10b41b484e3001e004c2dc8325005a07fc88480390a7e14a400a91e7024a15d40a283850706090420781eb059e010c8b680b71c0d00e651683251462289c18e84230ac62f12016c00f000611a42c7842d06d2138c0098427056600b401c84c10aea15b4029819f0542149412f825b03e5014e0018f33090e0a7c0cd8c4a807346642c78421008e182c23890370772) (ReplayFast.packedGroup 6 0xc940108023001e0c6c08283d10a1205cc0238025218208845e48035986e28ea012c003003e00540b980090002133c32f807d1e7e136c3cc402380060054004801f064a09641fc826d08d635246b58da71b420884600812d0856116436e829502ae3ac46988b2900b2328a010d08f007100560018009003e141c0028001064a0de463f802306b2159c007801501562e1c0c08d451ac2365c5fc8af901b2116401a81571dcd00560018009003e0b3428380050042008c1ac800106f2079463f84cf07e20f4c1e18015054e214c0cf80a70ada01c4192801300521a8c054860b1046208440d87bb0f0e39cc6e780250c161a8c00484731d1638fc43e81750922233433b867f08421bfc19c8529121e1c7a00ac0030012007c00a402380020de4004802300060052011c003001200041928023034e03a47998ebf053a155425480668047000c004850700461b8c00783c301c2067a011c00300120c9401b40218006002400f82cd0a0e001419280c5075a00840118359006f0964168846a8047000c5ce80c5003e0b9c002800106f2002414e83c3033e3ccc2b688cd008201140d58c97178200d40eb40218006002400a401f8046074c0028021006e0c9400f8259000200ec0cb82f9048615d45f7401f800a008c0108037008601240628575003d012600280210046010c01b81c3031215d4001800100120c94034854f01d6219a021c003068a3b141c382431b0a04d4003404192c62cea01dd29d22a500e61fc840f1b1100de001800f05de15d400b402980261a8c3058eeb103639cc6fd802594761a647d440238006008c0048005004200a40128ccb19e633b45bb823902be1b2c02288d10076036c1b48ce6804b000c011800500120c940148037004a003c00086e3004200e45c88bad16c62e9c5ba82390d9606b45cd837917062344024803b15ca03945d1803f86fa110421d84e88077000c22d85c48073000c00480450356035c64b8cab195208e40af86cb08b623442e24025800600e4177802507f2328c66b81ab173500e612c830d172e327c0d58cd2806f000c0028021004600a401b800d02da10fc21a803902c2052c0858009064a0b5c8df8a6715aa2a145378259051a011406b88cd006a00fa01ccf4f000900de0008005001e00a4001810b06d205b47a7843f23d6125c0d484508053000c002802901360034085816d030e1b8c04740298006001401482c505de00041928fdf0686096408c81a2805303b47998f3f0399008e001800520d6008c0b38f4f248e000419283a103420764032825901723f7c2b6854880430c9490d4005800600dc010800500020c9474b890b03a216dc1b6802523ca114401440378006003400280210492002407680cb006e003c177805f07f22b2a01bc021000a0034192803704b20c3412480cb1b1231840d892ad19a500de00180ed23ca0af412480cb00020c943718127011e0fea010c003001a0082019c00d05990016001800500370024232400580060014000800d0066006c21f8435201a0dfc26f8b3905824882019c0030043002421680de80374abc393837e800b008400283250b6e009400d802984b20c348e8401b8b6e00042038209064a006c0c040218ae615d401040258006003c177840e8043000c00280210012153c012818d0c9500960018001064a03140c48195014a022c796830c8043000c00480ff0a1e074c0e88001003e109c00784b300f22d3c32b401f800607440e9824301860072002c003001200142b980158aea0b32002c003001232f446a80050ada15ac1664005802a0024002815100060024000835700360bac3be87810f221d740e78cf322ee33b200dc8c10a0605cc2db83f1064a0aa4207800f0412018400983db0ce23efc4c540158602332a002c237046a360a000c325000a00540078001003617c401280290066120c14283a9019a007c56880bd0042048409e401f819a0a141d48091027a06bc00f8489162d00ce0148483002a001400d85f1001e003419282850752074c2ba80bd032100a6023801b002a001400682ae804b006c0008005002a003c0068325050a0ea46b38d5f08020f6c197401b8002001419282850752006c023809f0326066406680219e6604fa00dc001002a006c19786a3001e1004306808307a600341928285075200242b18569106e3e7c6bd8d83103611647398e3f0cfe13f428990d51b0215b46c2401b800200540078005001a0c9414283a9001235ac6b3801b0906122458c8ad10326066c0cc8b8f19262fb466282fd0a0a21b200dc0031ace35b422c8d6b008e107c04f80b90326066c0cc8c9317da331401a815501ca134c3e0873d041a403c6928d69245e15b411140018006001400a800f0dc6003419282850752098c0668001003600946b58d670192120c244802116310006001801504c610bc0078005001a0c9414283a900120f4c1e68f2f217a17c400081830d1e085c27f82dd081247a40f0804702ee105428b4025800600541318005001e1b8c0068325050a0ea4236801b019a098c0238021004a00a40198133035d00ce0668033172206340288c97036e3162019c1b90366325c0c68cca805312240668029198e06b40d88c951cda3152014c5751afd0096066802515c200a4581818d00a237fc0db8afa805303340d681b115fe39b457d40258372))) (q (q (ReplayFast.packedGroup 5 0x26ca004c001008e001412b89bb04ee26e2002c00112e62714066825707a6044c5838005008e00244c89153056d002600082570ac603344e28405020100160008003138a095c58389c10d6a3d7c25289b6800300540028001064a002400980610ac604da00ac003000a00041928009002601842b180470ac20f6c0dd40098006006a000c00123320014023800900d609ca004c003008e0014000800f00120c9400c8309003e158c3058031021a206c00a83690aa9005600a89af0d6a424200fc0030002109c004801e8033000c00084270012006400fc01308a900660028001001e011c2b189f8802b0cc42b180d2801b168c207804a80030c9400680690006005400c91eb00020c6c371800d0012001c00f80f30332064c91782f9010e00842a783d1019a0384255836706f600aa010c003007d007e001800d000e008400f8019002a0c5c01283690afe008c8759023016a0332012c003062e1b8c1e083c308c6008e017857e8043000c00680090bea115200fc003001a0024039814f00090066001800d001200ca00ac00d00060004004832500d2101c7ef803b019a0da4166816d0112018a006c0050026003400a8563008e000c192825900020cfc371800908da138404f83c104ce02bc8c1811b047a00f425c4015819a26046f1881b1b9e28dc51d80010012006481c8ada801b004c000800d22a6033400a8a3b1302378c40d8dcf0032465c4d74019947630dc61d40158006033400280090ac61584023841f005a18346f188230eee005400f89a8802b378c4118777232e2694001860d000a158c023841f001245342f3826a801b003400a806f131500560098015000600142b180470ac2033400c84a514090066351830902f20fda00acde31036373c000800900320aa400a8e9d018d006600c80cc803f094413540199bc6206c6fa83bb232e265a006c0131302378c40d8df5147600344fc40159bc6206c6fa800da10a0332002c0cd00060da4001801f001a0014000836b06e60dbc00482cd0a0e14d400a8509008e006484783d107a605cc00180130d460024000800506e6133c014882700690066001800d003e0c940028165076209140048507002a1534000836f06e614d412c830d00410056001800d003e0c94002816507620914000836f06e60024283853506d60d5c0828f3307f2136c6a48da71b4234c4685845901ce249c3598772801b0014923800d003e005401280230006007c00a80250012141c00083d3211e0fe400c8d6a804b000c004850700020c9415485550a6a2bc486082e7018a0eb407382590076214c0ef8b9c8047000c004801f059a004c00a85070002) (ReplayFast.packedGroup 4 0x5607a801d042604a470d4011800600241668001000a0f4c07a857f03a2074c026800b001202b4003c003001200141e98001000e2424008800f02a607e403a851f002d00460018001000a0f4c00389090626002c004801101e603c46088075018500460018369000600440588001000a0f4c00389090012129c16640118006002c0048001072602f40e9808d0022103c217851c80230334004800b072602f40e9857f00022b4400380150246063c8358010802b000c004851b09fe0b340008313000a0f4c3578b5506a6163c08380e30cde14ba003c0a70016011c0048001253e2fd40a081ef160203dc00a80090002050400340158006002c02384730c16002400284f525161fd43dc841313fe1c5426188330a3e3d5c4d2400b8012009a002c0010016009c00240138006050491983bd1e6900260058000800b000400583bf000a011c004801304ee27e2009c013008e001400a8a3b1baa206c6e7817c802b0014009869b00123e7c02340138012011c0bd8004801328b44fb8047000a28c451386b511f60332003c9d913ee07245164005841e09cc000800b03da001c1f1827507460332000c001000a003c08989b3138a033440f89ba800b000c00089c5019a095c4b9860d000a002420f89c1021a1ad440d8dcf1f8a264431f89bb103e)) (q (ReplayFast.packedGroup 2 0x54094812f0aa5005613080991e09003e00180810012021400380c30021001e001800507a6001c258800102a6003c00480168023000c1b48003000a0f4c00380090a3614640008011062a0c4c0058047085203dc5ab4011800600241668001000a0f4c07a80070022139404c808d002a03f40d1809b0b4d) (ReplayFast.packedGroup 1 0xc1b48003000e00440058009000a0f4c000800f002a04a417880170afe136494880990312092c009800d0825005e000800507a6002c0088007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27681 : (runProg 6 (evenMask 217) (s27681,get4 s27681 0) p27681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h96 h103 h110 h111 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u103 Z2429 103) 111) 112)
  have u107 := (R u112 (R u111 (R u103 Z2432 103) 111) 112)
  have u127 := (R u112 (R u111 (R u103 Z2435 103) 111) 112)
  have u79 := (R u112 (R u111 (R u103 Z2436 103) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,(R (R Z5519 u32 32) u96 96),Z911,Z911⟩,⟨Z1571,(R Z7141 u110 110),Z1571,Z1571⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z170 68),(R (R Z4264 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1102,Z6309,Z1102,Z1102⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7300,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z389 1),(R Z4558 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),Z6781,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2119 121),(R Z7518 u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z624 u14 14),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1389,Z6961,Z1389,Z1389⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7723 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R (R (R Z5614 u32 32) u96 96) u124 124),Z967,Z967⟩,⟨Z1712,Z7173,Z1712,Z1712⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4371 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1125,(R Z6492 u64 64),Z1125,Z1125⟩,⟨Z1973,(R Z7361 u64 64),Z1973,Z1973⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z466 u14 14),(R Z4632 u109 109),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1279 121),(R Z6835 u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z7576,Z2177,Z2177⟩,Z3357⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5242 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1420 u32 32),(R Z7021 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2623,(R Z7783 u110 110),Z2623,Z2623⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z1797 103),(R Z7198 u110 110),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2878⟩,⟨⟨Z289,(R (R (R Z4438 u32 32) u96 96) u109 109),Z289,Z289⟩,⟨Z1161,(R Z6553 u110 110),Z1161,Z1161⟩,⟨(R u103 Z2026 103),(R Z7433 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z3012 57)⟩,⟨⟨Z517,(R (R (R Z4908 u32 32) u79 79) u96 96),Z517,Z517⟩,⟨Z1325,Z6901,Z1325,Z1325⟩,⟨Z2245,(R Z7642 u64 64),Z2245,Z2245⟩,Z3418⟩,⟨⟨(R Z731 u47 47),(R (R (R Z5349 u32 32) u96 96) u124 124),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1475,(R Z7064 u110 110),Z1475,Z1475⟩,⟨(R Z2689 u50 50),(R Z7844 u110 110),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4156 u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z5914,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R Z7253 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2905⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4465 u32 32) u96 96) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,Z6720,Z1186,Z1186⟩,⟨(R u103 Z2066 103),Z7469,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z4990 u32 32) u79 79) u96 96) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,Z6926,Z1358,Z1358⟩,⟨Z2354,(R Z7693 u110 110),Z2354,Z2354⟩,Z3488⟩,⟨⟨(R u65 Z851 65),(R (R Z5441 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1531,Z7105,Z1531,Z1531⟩,(R u53 Z2726 53),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R Z5584 u124 124),Z940,Z940⟩,⟨(R (R Z1600 u79 79) u96 96),Z7153,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z174 68),(R Z4284 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,(R Z6348 u64 64),Z1108,Z1108⟩,⟨Z1939,(R Z7306 u64 64),Z1939,Z1939⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z418 65),(R Z4578 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z6791,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z7530 u64 64),Z2140,Z2140⟩,Z3317⟩,⟨⟨(R u78 Z679 78),(R (R Z5125 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1393,(R Z6978 u110 110),Z1393,Z1393⟩,⟨(R u114 Z2599 114),(R Z7737 u110 110),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1743,Z7181,Z1743,Z1743⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z249 u14 14),(R Z4386 u107 107),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1129,Z6513,Z1129,Z1129⟩,⟨(R u103 Z2004 103),(R Z7388 u110 110),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z4640 u109 109) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1291,(R Z6852 u110 110),Z1291,Z1291⟩,⟨(R Z2184 u110 110),Z7586,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3375⟩,⟨⟨Z706,(R (R (R Z5246 u32 32) u96 96) u127 127),Z706,Z706⟩,⟨(R (R Z1442 u96 96) u124 124),Z7029,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2646,(R (R Z7793 u64 64) u110 110),Z2646,Z2646⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4076 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z7232,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2884 u64 64)⟩,⟨⟨(R Z304 u39 39),(R (R Z4450 u32 32) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1165,(R Z6568 u64 64),Z1165,Z1165⟩,⟨(R (R Z2051 u39 39) u48 48),Z7439,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,Z3067⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R (R Z4953 u32 32) u79 79) u96 96),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1331,Z6908,Z1331,Z1331⟩,⟨Z2258,(R Z7656 u110 110),Z2258,Z2258⟩,Z3425⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z5362 u127 127),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1495,Z7071,Z1495,Z1495⟩,(R u114 Z2695 114),Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4202 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R Z6100 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),Z7263,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2909⟩,⟨⟨(R u68 Z361 68),(R Z4478 u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),Z6733,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2071 112),Z7477,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R Z5013 u79 79) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1368,Z6934,Z1368,Z1368⟩,⟨(R (R Z2374 u14 14) u48 48),Z7700,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3495⟩,⟨⟨(R Z887 u50 50),Z5471,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u78 Z1543 78),(R Z7114 u110 110),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2731 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,(R (R Z5593 u32 32) u96 96),Z945,Z945⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z7159 u110 110),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u1 Z186 1),(R (R Z4318 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,(R Z6400 u64 64),Z1115,Z1115⟩,⟨Z1949,Z7343,Z1949,Z1949⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4591 u107 107) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),Z6824,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2154,(R Z7553 u110 110),Z2154,Z2154⟩,Z3327⟩,⟨⟨(R u78 Z684 78),(R (R Z5195 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1398,(R Z6988 u110 110),Z1398,Z1398⟩,⟨(R u114 Z2605 114),(R Z7755 u110 110),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3583⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R u4 Z984 4),(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u114 Z1750 114),Z7188,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u78 Z256 78),(R (R Z4422 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1137,(R Z6532 u64 64),Z1137,Z1137⟩,⟨(R u103 Z2009 103),Z7406,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 Z2982 121)⟩,⟨⟨Z490,Z4704,Z490,Z490⟩,⟨Z1305,(R Z6873 u64 64),Z1305,Z1305⟩,⟨(R Z2188 u110 110),(R Z7601 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3382⟩,⟨⟨Z711,(R (R Z5314 u32 32) u96 96),Z711,Z711⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7036 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2661 u113 113),(R Z7817 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4118 u79 79) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5705 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),Z7238,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2894⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4457 u32 32) u96 96) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1175,Z6636,Z1175,Z1175⟩,⟨(R (R Z2055 u39 39) u48 48),Z7444,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,Z6915,Z1338,Z1338⟩,⟨(R u112 Z2281 112),(R Z7672 u64 64),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3443⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5396 u109 109) u127 127),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1499,Z7080,Z1499,Z1499⟩,(R u114 Z2704 114),Z3727⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4222 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,Z6164,Z1087,Z1087⟩,⟨Z1871,(R Z7282 u64 64),Z1871,Z1871⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z371 68),Z4496,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,Z6743,Z1215,Z1215⟩,⟨(R u57 Z2086 57),(R Z7482 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3199⟩,⟨⟨(R u68 Z592 68),(R (R Z5060 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1374,Z6939,Z1374,Z1374⟩,⟨(R u112 (R u111 Z2488 111) 112),Z7706,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3505⟩,⟨⟨Z892,(R Z5506 u124 124),Z892,Z892⟩,⟨Z1553,Z7123,Z1553,Z1553⟩,(R u117 Z2737 117),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R (R Z5597 u32 32) u96 96) u127 127),Z958,Z958⟩,⟨(R u65 Z1694 65),(R Z7166 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u65 Z208 65),Z4364,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1121,Z6453,Z1121,Z1121⟩,⟨Z1966,Z7351,Z1966,Z1966⟩,Z2946⟩,⟨⟨(R Z461 u14 14),(R Z4608 u107 107),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),Z6830,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,(R (R Z7563 u64 64) u110 110),Z2164,Z2164⟩,Z3351⟩,⟨⟨(R u78 Z692 78),(R (R Z5235 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1410,(R Z7000 u64 64),Z1410,Z1410⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7765 u64 64) u110 110),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3926,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,Z7193,Z1765,Z1765⟩,(R u117 Z2845 117)⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1156,Z6545,Z1156,Z1156⟩,⟨(R u103 Z2016 103),Z7421,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z3002 57)⟩,⟨⟨Z506,(R Z4724 u124 124),Z506,Z506⟩,⟨Z1313,Z6889,Z1313,Z1313⟩,⟨(R Z2210 u47 47),(R Z7632 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3412⟩,⟨⟨Z719,(R (R (R Z5343 u32 32) u96 96) u107 107),Z719,Z719⟩,⟨Z1470,Z7048,Z1470,Z1470⟩,⟨Z2666,(R Z7836 u64 64),Z2666,Z2666⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4139 u32 32) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R (R Z5814 u107 107) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R Z7244 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2900⟩,⟨⟨(R u4 Z340 4),(R (R Z4461 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R (R Z6697 u64 64) u110 110),Z1179,Z1179⟩,⟨(R u103 Z2060 103),Z7459,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1344,Z6921,Z1344,Z1344⟩,⟨(R Z2319 u47 47),(R (R Z7684 u64 64) u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3471⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5434 u32 32) u96 96) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,Z7093,Z1509,Z1509⟩,(R u53 Z2722 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4248,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1097,Z6253,Z1097,Z1097⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7292 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z378 68),(R Z4504 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),Z6752,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2099 57),(R Z7508 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3209 u110 110)⟩,⟨⟨Z615,Z5113,Z615,Z615⟩,⟨Z1384,Z6944,Z1384,Z1384⟩,⟨(R u112 Z2498 112),(R Z7717 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3534⟩,⟨⟨Z901,(R (R (R Z5513 u32 32) u96 96) u109 109),Z901,Z901⟩,⟨Z1567,(R Z7133 u110 110),Z1567,Z1567⟩,(R u117 Z2743 117),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R (R Z5520 u32 32) u96 96) u127 127),Z917,Z917⟩,⟨Z1572,Z7143,Z1572,Z1572⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u68 Z171 68),Z4268,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,Z6312,Z1103,Z1103⟩,⟨Z1924,Z7301,Z1924,Z1924⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z392 1),Z4570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u96 96),Z6782,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7520,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u78 Z631 78),(R (R Z5122 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1390,(R Z6967 u110 110),Z1390,Z1390⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7728 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,(R (R Z5615 u32 32) u96 96),Z968,Z968⟩,⟨Z1734,Z7177,Z1734,Z1734⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z4372 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1126,Z6493,Z1126,Z1126⟩,⟨(R Z1974 u110 110),(R Z7366 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z472 78),(R Z4634 u109 109),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1280 121),Z6837,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,(R Z7577 u64 64),Z2178,Z2178⟩,Z3359⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5243 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1422,(R Z7023 u110 110),Z1422,Z1422⟩,⟨Z2634,(R Z7786 u64 64),Z2634,Z2634⟩,Z3603⟩⟩,⟨⟨⟨Z88,(R (R (R Z4070 u32 32) u79 79) u96 96),Z88,Z88⟩,⟨(R u68 Z1008 68),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1803 103),Z7200,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R Z2880 u64 64)⟩,⟨⟨Z295,(R (R (R Z4439 u32 32) u96 96) u109 109),Z295,Z295⟩,⟨Z1162,Z6561,Z1162,Z1162⟩,⟨Z2030,Z7434,Z2030,Z2030⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1326,Z6902,Z1326,Z1326⟩,⟨Z2250,Z7643,Z2250,Z2250⟩,Z3420⟩,⟨⟨Z758,(R (R Z5350 u32 32) u96 96),Z758,Z758⟩,⟨Z1476,Z7066,Z1476,Z1476⟩,⟨(R Z2690 u50 50),(R (R Z7845 u64 64) u110 110),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4176,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z5989,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),Z7255,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2906⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1192,Z6725,Z1192,Z1192⟩,⟨(R u112 Z2067 112),Z7472,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z577 68),(R Z4992 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1363,(R Z6928 u110 110),Z1363,Z1363⟩,⟨Z2356,Z7695,Z2356,Z2356⟩,Z3489⟩,⟨⟨(R Z859 u113 113),(R (R (R Z5442 u32 32) u96 96) u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u78 Z1532 78),Z7111,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2727 53),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R Z5588 u32 32) u96 96),Z941,Z941⟩,⟨(R (R Z1601 u96 96) u127 127),Z7156,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u53 Z2761 53)⟩,⟨⟨Z175,(R Z4303 u124 124),Z175,Z175⟩,⟨Z1110,Z6361,Z1110,Z1110⟩,⟨Z1942,Z7337,Z1942,Z1942⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),(R Z4579 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R Z6792 u64 64),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2147,(R Z7535 u110 110),Z2147,Z2147⟩,Z3319⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1394,(R Z6981 u64 64),Z1394,Z1394⟩,⟨(R u114 Z2600 114),(R Z7740 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u114 Z1744 114),Z7182,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z250 u14 14),Z4416,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1132,(R Z6517 u110 110),Z1132,Z1132⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z7393 u110 110),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z479 78),(R Z4644 u109 109),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1299,(R Z6855 u64 64),Z1299,Z1299⟩,⟨(R Z2185 u110 110),(R Z7587 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3376⟩,⟨⟨Z707,Z5275,Z707,Z707⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7030 u64 64),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2649,(R Z7796 u64 64),Z2649,Z2649⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4092 u79 79) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z5651 u32 32) u96 96) u124 124) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z7233,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2885 u64 64)⟩,⟨⟨(R Z306 u39 39),(R (R Z4452 u32 32) u96 96),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1167,(R Z6588 u110 110),Z1167,Z1167⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z7440 u110 110),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,Z3072⟩,⟨⟨Z546,(R Z4954 u79 79),Z546,Z546⟩,⟨Z1335,Z6910,Z1335,Z1335⟩,⟨(R Z2264 u48 48),(R Z7659 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3427⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z5380,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1496,Z7076,Z1496,Z1496⟩,(R u114 Z2696 114),Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4204 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z6112,Z1070,Z1070⟩,⟨(R u68 Z1862 68),(R Z7264 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2910⟩,⟨⟨(R u68 Z365 68),(R Z4480 u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),Z6736,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 Z2073 112),(R Z7478 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z587 68),(R Z5019 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1370,Z6935,Z1370,Z1370⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7701 u110 110),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3498⟩,⟨⟨(R Z888 u50 50),(R (R Z5478 u107 107) u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u78 Z1545 78),(R Z7117 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2732 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,(R (R Z5594 u32 32) u96 96),Z952,Z952⟩,⟨(R u1 Z1663 1),Z7161,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z202 65),(R (R Z4320 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,Z6409,Z1116,Z1116⟩,⟨Z1954,Z7344,Z1954,Z1954⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4592 u107 107) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6827,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2157,Z7555,Z2157,Z2157⟩,Z3331⟩,⟨⟨(R u78 Z686 78),(R (R Z5209 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1403,(R Z6991 u64 64),Z1403,Z1403⟩,⟨(R u114 Z2606 114),(R Z7758 u64 64),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u114 Z1752 114),Z7190,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u78 Z262 78),(R (R Z4423 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1141,Z6533,Z1141,Z1141⟩,⟨(R u103 Z2010 103),(R Z7407 u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2999⟩,⟨⟨Z493,(R Z4721 u124 124),Z493,Z493⟩,⟨Z1310,(R Z6877 u64 64),Z1310,Z1310⟩,⟨Z2191,Z7603,Z2191,Z2191⟩,Z3384⟩,⟨⟨Z713,(R (R Z5327 u32 32) u96 96),Z713,Z713⟩,⟨Z1447,Z7038,Z1447,Z1447⟩,⟨(R Z2662 u113 113),(R Z7822 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4120 u79 79) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),Z5781,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1833 4),Z7239,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2895⟩,⟨⟨Z334,(R (R (R Z4458 u32 32) u96 96) u124 124),Z334,Z334⟩,⟨Z1176,Z6656,Z1176,Z1176⟩,⟨(R Z2056 u48 48),(R Z7449 u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3076⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1339,(R Z6916 u64 64),Z1339,Z1339⟩,⟨(R (R Z2292 u107 107) u124 124),Z7673,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3465⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5418 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1500,(R Z7081 u64 64),Z1500,Z1500⟩,(R u114 Z2705 114),Z3729⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4238,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z6168 u64 64),Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R Z7286 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z372 68),Z4498,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,Z6746,Z1218,Z1218⟩,⟨(R u57 Z2089 57),(R Z7484 u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3205 u110 110)⟩,⟨⟨Z599,(R (R Z5075 u32 32) u96 96),Z599,Z599⟩,⟨Z1375,Z6940,Z1375,Z1375⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7708 u110 110),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3506⟩,⟨⟨Z895,(R (R Z5509 u32 32) u96 96),Z895,Z895⟩,⟨Z1564,(R Z7124 u110 110),Z1564,Z1564⟩,(R u117 Z2739 117),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R (R Z5608 u32 32) u96 96) u107 107),Z961,Z961⟩,⟨(R u65 Z1700 65),(R Z7168 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u65 Z212 65),(R Z4368 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1122,Z6456,Z1122,Z1122⟩,⟨Z1969,(R Z7352 u64 64),Z1969,Z1969⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4610 u107 107) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1274 121),Z6831,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,(R Z7566 u64 64),Z2166,Z2166⟩,Z3352⟩,⟨⟨(R u78 Z695 78),(R (R Z5237 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1415 u32 32),(R Z7005 u110 110),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7768 u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3935,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1779,Z7195,Z1779,Z1779⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1157,Z6548,Z1157,Z1157⟩,⟨(R u111 (R u103 Z2018 103) 111),Z7428,(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,(R u57 Z3003 57)⟩,⟨⟨Z512,(R (R Z4727 u124 124) u127 127),Z512,Z512⟩,⟨Z1315,(R Z6897 u110 110),Z1315,Z1315⟩,⟨(R Z2212 u47 47),Z7634,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3413⟩,⟨⟨Z722,(R (R (R Z5344 u32 32) u96 96) u109 109),Z722,Z722⟩,⟨Z1471,Z7051,Z1471,Z1471⟩,⟨Z2671,(R Z7838 u110 110),Z2671,Z2671⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4140 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R (R Z5829 u109 109) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z7246,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2901⟩,⟨⟨(R u4 Z341 4),(R (R Z4462 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R (R Z6700 u64 64) u110 110),Z1180,Z1180⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z7460 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,Z6922,Z1346,Z1346⟩,⟨Z2320,(R Z7687 u64 64),Z2320,Z2320⟩,Z3472⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,(R Z7094 u64 64),Z1518,Z1518⟩,(R u53 Z2723 53),Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4252 u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R Z6280 u110 110),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z7296,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z379 68),Z4506,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1230 u96 96),Z6753,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2100 57),(R Z7511 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z618,(R (R Z5115 u32 32) u96 96),Z618,Z618⟩,⟨Z1386,(R Z6945 u64 64),Z1386,Z1386⟩,⟨(R u112 Z2499 112),(R Z7719 u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3546⟩,⟨⟨(R u114 Z903 114),(R (R Z5516 u32 32) u96 96),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1568,Z7135,Z1568,Z1568⟩,(R u117 Z2744 117),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R Z5550 u127 127),Z935,Z935⟩,⟨Z1573,(R Z7144 u64 64),Z1573,Z1573⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z172 68),Z4274,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z6336 u110 110),Z1105,Z1105⟩,⟨Z1935,(R Z7303 u110 110),Z1935,Z1935⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z398 1),Z4574,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z6787,Z1235,Z1235⟩,⟨Z2136,(R Z7521 u64 64),Z2136,Z2136⟩,(R u112 Z3304 112)⟩,⟨⟨(R u78 Z633 78),(R (R Z5123 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1391,(R Z6970 u64 64),Z1391,Z1391⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7729 u64 64) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R (R Z5616 u32 32) u96 96) u127 127),Z970,Z970⟩,⟨(R Z1735 u50 50),Z7178,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u53 Z2807 53)⟩,⟨⟨Z225,Z4376,Z225,Z225⟩,⟨Z1127,Z6496,Z1127,Z1127⟩,⟨(R Z1975 u110 110),(R Z7369 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z473 78),(R Z4636 u109 109),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1288,(R Z6838 u64 64),Z1288,Z1288⟩,⟨Z2182,Z7579,Z2182,Z2182⟩,Z3372⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5244 u32 32) u96 96) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1423,(R Z7026 u64 64),Z1423,Z1423⟩,⟨Z2635,(R Z7790 u64 64),Z2635,Z2635⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1815 u107 107),(R Z7201 u64 64),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2881 u64 64)⟩,⟨⟨Z302,(R (R (R Z4440 u32 32) u96 96) u109 109),Z302,Z302⟩,⟨Z1163,(R Z6565 u64 64),Z1163,Z1163⟩,⟨Z2042,Z7435,Z2042,Z2042⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4925 u79 79),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1328,Z6906,Z1328,Z1328⟩,⟨Z2252,(R Z7648 u110 110),Z2252,Z2252⟩,Z3422⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5351 u32 32) u96 96) u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1485,(R Z7067 u64 64),Z1485,Z1485⟩,⟨(R Z2692 u50 50),(R Z7848 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4194,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z6061,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),(R Z7256 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2907⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1195,(R Z6727 u110 110),Z1195,Z1195⟩,⟨Z2068,Z7474,Z2068,Z2068⟩,Z3158⟩,⟨⟨(R u68 Z580 68),(R (R Z4994 u79 79) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1364,(R Z6931 u64 64),Z1364,Z1364⟩,⟨Z2365,(R Z7696 u64 64),Z2365,Z2365⟩,Z3491⟩,⟨⟨Z864,(R Z5451 u124 124),Z864,Z864⟩,⟨(R u78 Z1534 78),Z7112,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2728 53),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R (R Z5589 u32 32) u96 96) u107 107),Z942,Z942⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7157 u64 64),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u1 Z176 1),Z4308,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,Z6380,Z1113,Z1113⟩,⟨Z1947,(R Z7339 u110 110),Z1947,Z1947⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z427 65),Z4584,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z6805 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2149,(R Z7538 u64 64),Z2149,Z2149⟩,Z3321⟩,⟨⟨(R u78 Z681 78),Z5155,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1396,Z6982,Z1396,Z1396⟩,⟨(R u114 Z2601 114),(R Z7747 u64 64),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u114 Z1746 114),(R Z7184 u110 110),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z253 u14 14),(R Z4420 u127 127),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1134,(R Z6519 u110 110),Z1134,Z1134⟩,⟨(R u103 Z2007 103),(R (R Z7394 u64 64) u110 110),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z482,(R (R Z4648 u109 109) u127 127),Z482,Z482⟩,⟨Z1300,(R Z6862 u64 64),Z1300,Z1300⟩,⟨Z2186,(R Z7593 u110 110),Z2186,Z2186⟩,Z3378⟩,⟨⟨Z708,(R (R Z5282 u107 107) u124 124),Z708,Z708⟩,⟨(R Z1444 u124 124),(R Z7032 u110 110),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2659,(R Z7807 u64 64),Z2659,Z2659⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4108 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R Z7234 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2890⟩,⟨⟨(R u103 Z317 103),(R (R Z4454 u32 32) u96 96),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1169,(R Z6597 u64 64),Z1169,Z1169⟩,⟨(R Z2053 u39 39),Z7442,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z4958 u79 79) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,Z6911,Z1336,Z1336⟩,⟨(R Z2268 u48 48),(R Z7666 u64 64),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3428⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5381 u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1497,Z7077,Z1497,Z1497⟩,Z2698,Z3725⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4214,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1076,Z6129,Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R Z7271 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2911⟩,⟨⟨(R u68 Z366 68),(R Z4482 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),Z6737,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2076 112),(R Z7479 u110 110),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5026 u79 79) u107 107) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1372,Z6936,Z1372,Z1372⟩,⟨(R u112 (R u111 Z2486 111) 112),Z7703,(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3500⟩,⟨⟨(R Z890 u50 50),(R (R Z5485 u109 109) u124 124),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u78 Z1546 78),Z7119,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2735 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R (R (R Z5595 u32 32) u96 96) u124 124),Z954,Z954⟩,⟨(R u65 Z1689 65),(R Z7162 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z206 65),Z4330,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,Z6432,Z1119,Z1119⟩,⟨Z1957,Z7347,Z1957,Z1957⟩,(R u121 Z2944 121)⟩,⟨⟨Z436,(R Z4604 u107 107),Z436,Z436⟩,⟨(R u121 Z1268 121),(R Z6828 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,(R Z7556 u64 64),Z2159,Z2159⟩,Z3337⟩,⟨⟨(R u78 Z689 78),Z5210,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1404,Z6995,Z1404,Z1404⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7762 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3886,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u114 Z1755 114),Z7191,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u78 Z263 78),(R (R Z4424 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1146,Z6537,Z1146,Z1146⟩,⟨(R u111 (R u103 Z2012 103) 111),Z7409,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,(R u57 Z3000 57)⟩,⟨⟨Z500,(R Z4722 u124 124),Z500,Z500⟩,⟨Z1311,(R (R Z6880 u64 64) u110 110),Z1311,Z1311⟩,⟨Z2193,(R Z7604 u64 64),Z2193,Z2193⟩,Z3385⟩,⟨⟨Z716,(R (R Z5340 u32 32) u96 96),Z716,Z716⟩,⟨Z1450,Z7041,Z1450,Z1450⟩,⟨(R Z2663 u113 113),(R (R Z7829 u64 64) u110 110),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4137 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z5786 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),Z7242,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2896⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R Z6660 u110 110),Z1177,Z1177⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z7452 u64 64),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1340,Z6917,Z1340,Z1340⟩,⟨(R Z2316 u47 47),(R Z7677 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3469⟩,⟨⟨Z811,(R (R Z5431 u32 32) u96 96),Z811,Z811⟩,⟨Z1505,Z7089,Z1505,Z1505⟩,(R Z2717 u124 124),Z3730⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4240,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,Z6193,Z1090,Z1090⟩,⟨(R u53 Z1888 53),(R Z7288 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z373 68),Z4500,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,(R Z6747 u64 64),Z1221,Z1221⟩,⟨(R u57 Z2095 57),(R (R Z7485 u64 64) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3207 u110 110)⟩,⟨⟨Z612,(R (R Z5089 u32 32) u96 96),Z612,Z612⟩,⟨Z1377,Z6941,Z1377,Z1377⟩,⟨(R u112 (R u111 Z2490 111) 112),Z7710,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3530⟩,⟨⟨(R u114 Z897 114),(R (R Z5511 u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1565,Z7126,Z1565,Z1565⟩,(R u117 Z2740 117),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R (R (R Z5609 u32 32) u96 96) u109 109),Z964,Z964⟩,⟨(R u65 Z1703 65),(R (R Z7169 u64 64) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4369 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1123,Z6472,Z1123,Z1123⟩,⟨(R Z1971 u110 110),Z7353,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2949 57)⟩,⟨⟨Z464,(R Z4616 u107 107),Z464,Z464⟩,⟨(R u121 Z1276 121),Z6833,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z7567,Z2171,Z2171⟩,Z3353⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1418,(R Z7008 u64 64),Z1418,Z1418⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7775 u64 64),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3939 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5643 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1788 u39 39),Z7196,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2859⟩,⟨⟨Z277,(R (R (R Z4436 u32 32) u96 96) u107 107),Z277,Z277⟩,⟨Z1158,Z6549,Z1158,Z1158⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z7430 u110 110),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,(R u57 Z3010 57)⟩,⟨⟨Z514,(R (R Z4728 u124 124) u127 127),Z514,Z514⟩,⟨Z1316,Z6899,Z1316,Z1316⟩,⟨(R Z2215 u47 47),(R Z7639 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3415⟩,⟨⟨(R Z728 u47 47),(R (R Z5347 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1472,(R Z7052 u64 64),Z1472,Z1472⟩,⟨Z2683,(R (R Z7839 u64 64) u110 110),Z2683,Z2683⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4142,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1058 117),(R (R Z5835 u109 109) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R Z7247 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2903⟩,⟨⟨(R u4 Z345 4),(R (R Z4463 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,Z6716,Z1181,Z1181⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z7467 u64 64),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,Z6923,Z1347,Z1347⟩,⟨(R Z2321 u47 47),Z7688,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3473⟩,⟨⟨(R u65 Z845 65),(R (R Z5439 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7101,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u53 Z2724 53),Z3737⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4258,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R Z6289 u64 64),Z1100,Z1100⟩,⟨(R u117 Z1907 117),Z7297,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2927 57)⟩,⟨⟨Z384,Z4508,Z384,Z384⟩,⟨Z1231,(R Z6763 u64 64),Z1231,Z1231⟩,⟨(R u57 Z2102 57),Z7512,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3233 u64 64)⟩,⟨⟨Z619,(R (R Z5117 u32 32) u96 96),Z619,Z619⟩,⟨Z1387,(R Z6955 u110 110),Z1387,Z1387⟩,⟨(R u112 Z2500 112),Z7721,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3547⟩,⟨⟨(R u114 Z905 114),(R (R Z5517 u32 32) u96 96),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1569,(R Z7136 u64 64),Z1569,Z1569⟩,(R u117 Z2745 117),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z938,(R Z5557 u107 107),Z938,Z938⟩,⟨Z1590,Z7152,Z1590,Z1590⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z173 68),Z4275,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,(R Z6345 u64 64),Z1107,Z1107⟩,⟨Z1937,Z7305,Z1937,Z1937⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z415 65),Z4576,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z6788,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2137,(R Z7527 u110 110),Z2137,Z2137⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z5124 u32 32) u96 96) u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1392,Z6976,Z1392,Z1392⟩,⟨(R u114 Z2598 114),(R Z7732 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1736 u50 50),Z7179,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u53 Z2808 53)⟩,⟨⟨Z228,Z4382,Z228,Z228⟩,⟨Z1128,Z6501,Z1128,Z1128⟩,⟨(R Z1976 u110 110),(R Z7387 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z476,(R (R Z4638 u109 109) u124 124),Z476,Z476⟩,⟨Z1289,(R Z6847 u64 64),Z1289,Z1289⟩,⟨(R Z2183 u110 110),(R Z7584 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3373⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5245 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1441 u96 96),(R Z7027 u110 110),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2645,(R Z7792 u110 110),Z2645,Z2645⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,Z7225,Z1818,Z1818⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z303 u39 39),(R (R Z4449 u32 32) u96 96),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1164,(R Z6567 u64 64),Z1164,Z1164⟩,⟨Z2046,Z7438,Z2046,Z2046⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R (R Z4939 u32 32) u79 79) u96 96),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1330,Z6907,Z1330,Z1330⟩,⟨Z2256,(R Z7651 u64 64),Z2256,Z2256⟩,Z3424⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5361,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1487,Z7068,Z1487,Z1487⟩,⟨(R u114 Z2693 114),(R (R Z7851 u64 64) u110 110),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4198,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z6088 u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R Z7261 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2908⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,(R Z6730 u64 64),Z1198,Z1198⟩,⟨(R u112 Z2070 112),(R Z7475 u110 110),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z5000 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1365,Z6932,Z1365,Z1365⟩,⟨(R (R Z2370 u14 14) u48 48),Z7699,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3493⟩,⟨⟨Z885,Z5452,Z885,Z885⟩,⟨(R u78 Z1536 78),Z7113,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2729 53),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z5590 u32 32) u96 96) u109 109),Z943,Z943⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z7158,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u1 Z180 1),Z4314,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,Z6384,Z1114,Z1114⟩,⟨Z1948,(R Z7342 u64 64),Z1948,Z1948⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z428 65),(R Z4587 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),Z6823,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z7552,Z2151,Z2151⟩,Z3323⟩,⟨⟨(R u78 Z683 78),(R Z5163 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1397,Z6983,Z1397,Z1397⟩,⟨(R u114 Z2602 114),(R Z7753 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1749,(R Z7187 u64 64),Z1749,Z1749⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z254 u14 14),(R (R Z4421 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1135,(R Z6529 u64 64),Z1135,Z1135⟩,⟨(R u111 (R u103 Z2008 103) 111),(R Z7397 u64 64),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u78 Z485 78),(R Z4700 u124 124),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1302,Z6869,Z1302,Z1302⟩,⟨(R Z2187 u110 110),(R Z7596 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3380⟩,⟨⟨Z710,(R (R Z5289 u109 109) u124 124),Z710,Z710⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z7033 u64 64) u110 110),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2660 u113 113),(R (R Z7814 u64 64) u110 110),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4116 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z5700,Z1023,Z1023⟩,⟨(R u4 Z1828 4),(R Z7237 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2892⟩,⟨⟨(R u103 Z323 103),(R (R Z4456 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1172,Z6632,Z1172,Z1172⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z7443 u64 64),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1337,(R Z6913 u110 110),Z1337,Z1337⟩,⟨(R u112 Z2279 112),Z7667,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3441⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5389 u107 107) u127 127),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1498,(R Z7078 u110 110),Z1498,Z1498⟩,Z2699,Z3726⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4216,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1079,(R Z6156 u110 110),Z1079,Z1079⟩,⟨(R u68 Z1864 68),Z7278,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z367 68),(R Z4484 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,Z6742,Z1212,Z1212⟩,⟨Z2083,Z7481,Z2083,Z2083⟩,Z3183⟩,⟨⟨(R u68 Z590 68),(R (R Z5034 u79 79) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1373,Z6937,Z1373,Z1373⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7704 u64 64),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3501⟩,⟨⟨Z891,(R Z5486 u109 109),Z891,Z891⟩,⟨(R Z1548 u96 96),Z7122,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2736 53),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R Z5596 u32 32) u96 96),Z956,Z956⟩,⟨(R u65 Z1692 65),Z7165,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z207 65),Z4354,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1120,(R Z6448 u64 64),Z1120,Z1120⟩,⟨Z1963,(R Z7349 u110 110),Z1963,Z1963⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨Z440,(R Z4606 u107 107),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6829,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2160,(R Z7562 u110 110),Z2160,Z2160⟩,Z3341⟩,⟨⟨(R u78 Z690 78),(R (R Z5222 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1409,(R Z6997 u110 110),Z1409,Z1409⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7764 u110 110),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3915,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1760,Z7192,Z1760,Z1760⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u78 Z268 78),(R (R Z4432 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1148,Z6541,Z1148,Z1148⟩,⟨(R u111 (R u103 Z2014 103) 111),(R Z7410 u64 64),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,(R u57 Z3001 57)⟩,⟨⟨Z505,(R Z4723 u124 124),Z505,Z505⟩,⟨Z1312,(R Z6883 u64 64),Z1312,Z1312⟩,⟨Z2198,(R Z7622 u64 64),Z2198,Z2198⟩,Z3388⟩,⟨⟨Z717,(R (R Z5342 u32 32) u96 96),Z717,Z717⟩,⟨Z1469,Z7047,Z1469,Z1469⟩,⟨(R Z2665 u113 113),(R Z7832 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4138 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z5794 u107 107) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),Z7243,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2898⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R Z6688 u64 64),Z1178,Z1178⟩,⟨(R u103 Z2059 103),(R Z7457 u110 110),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1341,Z6920,Z1341,Z1341⟩,⟨(R Z2318 u47 47),(R Z7681 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3470⟩,⟨⟨(R u1 Z814 1),(R (R Z5433 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,(R Z7091 u110 110),Z1507,Z1507⟩,(R u53 Z2721 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4243 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,Z6212,Z1093,Z1093⟩,⟨(R u53 Z1891 53),(R (R Z7289 u64 64) u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z377 68),(R Z4502 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,Z6749,Z1224,Z1224⟩,⟨(R u57 Z2097 57),(R Z7488 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3208 u110 110)⟩,⟨⟨Z614,(R (R Z5102 u32 32) u96 96),Z614,Z614⟩,⟨Z1381,(R Z6942 u110 110),Z1381,Z1381⟩,⟨(R u112 Z2497 112),(R Z7711 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3531⟩,⟨⟨(R u114 Z899 114),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1566,(R Z7127 u64 64),Z1566,Z1566⟩,(R u117 Z2741 117),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,(R (R Z5613 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1706 u113 113),(R Z7172 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4370 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1124,Z6476,Z1124,Z1124⟩,⟨(R Z1972 u110 110),(R Z7358 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z465 u14 14),(R (R Z4620 u107 107) u127 127),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1277 121),Z6834,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2176,(R Z7574 u110 110),Z2176,Z2176⟩,Z3355⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1419 u32 32),(R Z7015 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2613,(R Z7781 u64 64),Z2613,Z2613⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3963 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,Z7197,Z1789,Z1789⟩,Z2872⟩,⟨⟨Z281,(R (R (R Z4437 u32 32) u96 96) u109 109),Z281,Z281⟩,⟨Z1160,Z6552,Z1160,Z1160⟩,⟨(R u111 (R u103 Z2023 103) 111),Z7432,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,(R u57 Z3011 57)⟩,⟨⟨Z515,(R Z4732 u127 127),Z515,Z515⟩,⟨Z1317,(R Z6900 u64 64),Z1317,Z1317⟩,⟨Z2242,Z7641,Z2242,Z2242⟩,Z3417⟩,⟨⟨(R Z729 u47 47),(R (R Z5348 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1473,Z7062,Z1473,Z1473⟩,⟨Z2684,(R Z7842 u64 64),Z2684,Z2684⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4150,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z5837 u109 109) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z7248,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2904⟩,⟨⟨(R u4 Z346 4),(R (R Z4464 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z6719,Z1182,Z1182⟩,⟨(R u112 (R u103 Z2065 103) 112),Z7468,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,Z6925,Z1349,Z1349⟩,⟨Z2353,Z7691,Z2353,Z2353⟩,Z3475⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z7103 u110 110),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,(R u53 Z2725 53),Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4262 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z6305,Z1101,Z1101⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7298,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2928 57)⟩,⟨⟨Z387,(R Z4512 u127 127),Z387,Z387⟩,⟨(R Z1232 u96 96),Z6768,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2117 121),Z7513,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5118 u32 32) u96 96) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1388,(R Z6958 u64 64),Z1388,Z1388⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7722 u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3548⟩,⟨⟨(R u114 Z908 114),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1570,Z7139,Z1570,Z1570⟩,(R u117 Z2750 117),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27681 ok27681)
