import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s32022 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 8559964871516177481748) (lf 155653)) (node (lf 15637749927) (lf 1117018059967332359) (lf 1044956066809086000) (lf 15637749927)) (node (lf 117112149942421) (lf 963882476215320652) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 124805575901216) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187973) (lf 123156980359214) (lf 8117306065240637866006) (lf 1187973)) (node (lf 93696104730989123407855654) (lf 1080980466318344236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265118743802991411352) (lf 9371972926716181774420) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 9372063017957162926262) (lf 124809065988144) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1812127763) (lf 9060335674) (lf 882790193923866650) (lf 1812127763)) (node (lf 56630687948871) (lf 1026920777309929524) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1022401787203895308) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 5682272791614206427148) (lf 3178773) (lf 3178773))) (node (node (lf 2214780943) (lf 123159530078213) (lf 990910671452045344) (lf 2214780943)) (node (lf 8707854109071898132676) (lf 8855392018564662329398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 81370504740884) (lf 893003) (lf 893003)) (node (lf 3440975) (lf 693632410088325134) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597573) (lf 9060335621) (lf 8117306064141126238228) (lf 1597573)) (node (lf 11068532857727317475340) (lf 1144050653720461432) (lf 990910671452045368) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 8855419052257054507084) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 118753900298272) (lf 2007267) (lf 2007267))) (node (node (lf 10403029131) (lf 116557158711348) (lf 990874387568066582) (lf 10403029131)) (node (lf 11511308765289750265880) (lf 1080989262411497516) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224362949183415074970) (lf 9150611998930776129622) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 127558583386168) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235091) (lf 136347495383045) (lf 90163174998048) (lf 117108257235091)) (node (lf 5973286981) (lf 136347495546932) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 1022431474018287628) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 76969035431948) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 981902375437156438) (lf 1044925280483262500) (lf 11476983971)) (node (lf 62127843434569) (lf 8855464076158700388406) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958091) (lf 82470016122902) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 1044913185855111182) (lf 3277145) (lf 3277145)))) (node (node (node (lf 565253) (lf 117656804573228) (lf 122055723302932) (lf 565253)) (node (lf 130853629149350) (lf 131948911951916) (lf 999907982081310788) (lf 130853629149350)) (node (lf 135804653068487) (lf 9372062994310682837068) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131093) (lf 882795693562429476) (lf 8121131093) (lf 8121131093))) (node (node (lf 13758505101) (lf 139646432870407) (lf 999907978994302998) (lf 13758505101)) (node (lf 8523341871) (lf 7822239238048180518958) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 9371981937213971415130) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678942) (lf 1022438074846249028) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1253401) (lf 1026932874152804428) (lf 114354578391072) (lf 1253401)) (node (lf 5302231115) (lf 126458870415412) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 1022407284896333838) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 76969975152652) (lf 3260721) (lf 3260721))) (node (node (lf 125355399856260) (lf 123159933132890) (lf 1044926379994775590) (lf 125355399856260)) (node (lf 1080987069898653840) (lf 1144026463994478650) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 893005) (lf 1130517865746268182) (lf 893005) (lf 893005)) (node (lf 3408231) (lf 891790796243009550) (lf 3408231) (lf 3408231)))) (node (node (node (lf 335879) (lf 136348502523948) (lf 8559982887014198624278) (lf 335879)) (node (lf 3959840787) (lf 131948912001068) (lf 3959840787) (lf 3959840787)) (node (lf 12691900403601361141784) (lf 1144040757645852750) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8121147447) (lf 1022425978204897318) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957263) (lf 1026920779524898870) (lf 1044919782924877850) (lf 5435957263)) (node (lf 97926681115943860034904068) (lf 9371900848231422787630) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321425) (lf 9372026978707803340900) (lf 15101321425) (lf 15101321425)) (node (lf 3416479) (lf 1044959922616074328) (lf 3416479) (lf 3416479))) (node (node (lf 14698111123) (lf 119855827861582) (lf 120952453578784) (lf 14698111123)) (node (lf 51132458639373) (lf 123157516599350) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404901) (lf 122055320952846) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391803) (lf 666610814337318926) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 126458870669414) (lf 127550328602672) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 1117012562409111610) (lf 14698569875) (lf 14698569875)) (node (lf 8523735087) (lf 124804904910874) (lf 8523735087) (lf 8523735087)) (node (lf 3457393) (lf 7969885230639977381902) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 81367618813972) (lf 155655)) (node (lf 3154485291) (lf 1080990363466727526) (lf 118753161887800) (lf 3154485291)) (node (lf 134704738771141) (lf 7896161338824648720460) (lf 134704738771141) (lf 134704738771141)) (node (lf 958563) (lf 15234105376) (lf 958563) (lf 958563))) (node (node (lf 1253521) (lf 1080959577006932014) (lf 8117315072439892623382) (lf 1253521)) (node (lf 135801968320663) (lf 1080981565829988396) (lf 135801968320663) (lf 135801968320663)) (node (lf 9150593986187708924056) (lf 9150666041026793046100) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496543863466164312) (lf 127550328954928) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 117656670355514) (lf 1044919782925123610) (lf 14161191059)) (node (lf 127008023044291) (lf 116553870164020) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132933) (lf 1022407284762116108) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293461) (lf 675616913677795340) (lf 3293461) (lf 3293461))) (node (node (lf 4228079639) (lf 1026937272199315540) (lf 1044956066809085984) (lf 4228079639)) (node (lf 8707854107422429315212) (lf 8412679167994082541622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 891794096724164628) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 7969687072256372719630) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 15033491461) (lf 882786895388868628) (lf 1597575)) (node (lf 34637904994343) (lf 981880382318559276) (lf 936857579513495614) (lf 34637904994343)) (node (lf 12618104419007622332438) (lf 1080987069562355788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 16846143520) (lf 2023635) (lf 2023635))) (node (node (lf 11476787339) (lf 15033491508) (lf 891795194289569814) (lf 11476787339)) (node (lf 1414164371814563866) (lf 1144040757645852716) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6241869909) (lf 9371981935014948159574) (lf 6241869909) (lf 6241869909)) (node (lf 25502318684) (lf 124808529051710) (lf 25502318684) (lf 25502318684))) (node (node (lf 1237015) (lf 139646432919559) (lf 936838887815544864) (lf 1237015)) (node (lf 7047159881) (lf 1080980466318344244) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 124809469067276) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 936825693675978764) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 1026938371710943318) (lf 7674737337554715590692) (lf 1351717)) (node (lf 12396576851988690042896) (lf 9150620988537844842550) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056395) (lf 747680008159674390) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 8560027918612425900046) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1613957) (lf 15033475116) (lf 8560181044298291658772) (lf 1613957)) (node (lf 1071952929991475342) (lf 918834384642424876) (lf 8560226106682844512324) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 123159664312398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958517) (lf 972867686110003236) (lf 958517) (lf 958517))) (node (node (lf 5301723147) (lf 918834388467810358) (lf 8560226081394077073430) (lf 5301723147)) (node (lf 14161584323) (lf 954858784151781422) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 1035953273654001764) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114734817) (lf 1044959921273897028) (lf 17114734817) (lf 17114734817))) (node (node (lf 5972893719) (lf 1080976069681348684) (lf 127550328537120) (lf 5972893719)) (node (lf 14698520779) (lf 1035953265466703924) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243913) (lf 78071969808398) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473717) (lf 882782497342472204) (lf 3473717) (lf 3473717))) (node (node (lf 88858040197222780681601030) (lf 1080983766262743130) (lf 882796790993633318) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 136347495546938) (lf 5839167571) (lf 5839167571)) (node (lf 16175177933) (lf 122055857823766) (lf 16175177933) (lf 16175177933)) (node (lf 3178857) (lf 1044913185855307790) (lf 3178857) (lf 3178857)))) (node (node (node (lf 335877) (lf 139647037456428) (lf 82467533094934) (lf 335877)) (node (lf 31339638579221) (lf 981896874993221676) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764505) (lf 1008923978502946900) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798679) (lf 1044926379995193382) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1080963973643681799) (lf 7674593216869081333786) (lf 3288604689)) (node (lf 117111747322053) (lf 9150566940944269787182) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 9372063014101892137072) (lf 15101272273) (lf 15101272273)) (node (lf 3211529) (lf 5534662810227242549260) (lf 3211529) (lf 3211529))) (node (node (lf 1269909) (lf 125353251864654) (lf 936856480001851424) (lf 1269909)) (node (lf 114912724082885) (lf 1144014369366425654) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915945) (lf 1022399588717477908) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 5682272792713718054926) (lf 3522875) (lf 3522875))) (node (node (lf 1384489) (lf 131956428636167) (lf 14898675760) (lf 1384489)) (node (lf 48933972369429) (lf 131956428636218) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 882790196004290586) (lf 16175194287) (lf 16175194287)) (node (lf 3424627) (lf 999913476015652878) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 972858889278324756) (lf 286731)) (node (lf 3154468875) (lf 1144040757645852677) (lf 936856480001851448) (lf 3154468875)) (node (lf 134704470204565) (lf 8486457149184428113996) (lf 134704470204565) (lf 134704470204565)) (node (lf 974931) (lf 15234220064) (lf 974931) (lf 974931))) (node (node (lf 1646745) (lf 1144009971790233646) (lf 82467533226006) (lf 1646745)) (node (lf 1107986125593821334) (lf 1080983764853276716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558296054712582170) (lf 8855419057754612645974) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 13872496542763149099064) (lf 124807723647032) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013756563) (lf 15033475130) (lf 7969930273233320935450) (lf 12013756563)) (node (lf 1035945575462789254) (lf 139646432919604) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474179749) (lf 124803965386764) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 999881590043754508) (lf 3326231) (lf 3326231))) (node (node (lf 1288063580033433614) (lf 1080980467727859796) (lf 990882084149395492) (lf 1288063580033433614)) (node (lf 12322920481182758551622) (lf 8855419040162426601526) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13355938164704931299370) (lf 1022435872601735188) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3424597) (lf 78068547059726) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 3892674565) (lf 1044916484390125588) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 1144009971319816236) (lf 122059749982270) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 8855464088253328293964) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 747687704741068836) (lf 2056371) (lf 2056371))) (node (node (lf 7453250302387237781643) (lf 126452763508788) (lf 122055857520662) (lf 7453250302387237781643)) (node (lf 4228341815) (lf 95661404356654) (lf 4228341815) (lf 4228341815)) (node (lf 123709890978005) (lf 1026943874973335642) (lf 123709890978005) (lf 123709890978005)) (node (lf 210015244697710) (lf 16846143550) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 84023517546404981246148614) (lf 954875276826345479) (lf 91262686642208) (lf 84023517546404981246148614)) (node (lf 15638012103) (lf 1080981565829988404) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 1022398488803180558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 7231862344203410636812) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 1080981567239487574) (lf 8560226089090658467876) (lf 55528894341157)) (node (lf 132505178579145) (lf 9372062982216054931510) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941613) (lf 137998776008726) (lf 1941613) (lf 1941613)) (node (lf 3195229) (lf 999890386271125518) (lf 3195229) (lf 3195229)))) (node (node (node (lf 319495) (lf 125351036813319) (lf 693636808134836246) (lf 319495)) (node (lf 11215841098488869093392) (lf 981884780365135916) (lf 999917877820325958) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1080983764853276750) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 1044959919126413348) (lf 16712114405) (lf 16712114405))) (node (node (lf 783705509597364358) (lf 954863185486839862) (lf 1044957169407819798) (lf 783705509597364358)) (node (lf 1613893) (lf 1144009971319914542) (lf 1613893) (lf 1613893)) (node (lf 123160269373654) (lf 1117019166458445926) (lf 123160269373654) (lf 123160269373654)) (node (lf 2040049) (lf 124809469542470) (lf 2040049) (lf 2040049))) (node (node (lf 3825475609) (lf 1117004866834595916) (lf 118753161838624) (lf 3825475609)) (node (lf 981896882577490058) (lf 1080990361923141684) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454227529) (lf 891790798189281294) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 7969876222341210996748) (lf 3424567) (lf 3424567))) (node (node (lf 100616656707747) (lf 1117012563415990362) (lf 999907980068044838) (lf 100616656707747)) (node (lf 14430150867) (lf 1080980466318344250) (lf 14430150867) (lf 14430150867)) (node (lf 7584211047) (lf 1044959918186889238) (lf 7584211047) (lf 7584211047)) (node (lf 3309929) (lf 972855590743687182) (lf 3309929) (lf 3309929)))) (node (node (node (lf 335897) (lf 918829990421299246) (lf 972859988789952534) (lf 335897)) (node (lf 11363716797751741530132) (lf 1080976068271767596) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136903762043081) (lf 9371927890719907987540) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 15234220080) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940559) (lf 1144014369366392837) (lf 936833390257504282) (lf 14026940559)) (node (lf 8412670170696942895236) (lf 1080987067549089838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811075) (lf 138001863434308) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 7305550241306580729868) (lf 3326217) (lf 3326217))) (node (node (lf 1810587) (lf 131950455947342) (lf 936857579513495584) (lf 1810587)) (node (lf 121510062301381) (lf 9371864823832450269238) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 124804502126612) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 675618012652552206) (lf 3227973) (lf 3227973))) (node (node (lf 7046766631) (lf 139653010145287) (lf 1044942872669356080) (lf 7046766631)) (node (lf 51132995510293) (lf 1144039658134208570) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144046262788341934) (lf 1022435873004388378) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3408249) (lf 1044957168870948878) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 95666437472263) (lf 738671706507608084) (lf 548899)) (node (lf 26941055131685) (lf 1144046255673950320) (lf 122059078811704) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 1008923977966075980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 108858295500832) (lf 679987) (lf 679987))) (node (node (lf 1006739467) (lf 8925954100) (lf 122055857405974) (lf 1006739467)) (node (lf 66524279136281) (lf 126458870415404) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245001371) (lf 1117015867252473942) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712114409) (lf 118753900298296) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182836929063844724740) (lf 125353251864634) (lf 8560262112390119358490) (lf 10182836929063844724740)) (node (lf 5436416071) (lf 1117004865827602484) (lf 5436416071) (lf 5436416071)) (node (lf 8707908163813707907236) (lf 882782499422896140) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211553) (lf 693631312589963276) (lf 3211553) (lf 3211553))) (node (node (lf 3422871587) (lf 1117009264881107028) (lf 990882084149461028) (lf 3422871587)) (node (lf 1712209) (lf 1035951071812173878) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 1044916484390543380) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 936826793187606542) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1089541) (lf 8926117932) (lf 990873288056438804) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 119852807651372) (lf 1044956066809086014) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 9150621000632472748108) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 90166597713956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 136347495333893) (lf 8560172038198548529174) (lf 81000834017446539126980612)) (node (lf 8523341883) (lf 1080959575597154350) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1144037465285181530) (lf 14832853205) (lf 14832853205)) (node (lf 1720444884563640382) (lf 1022431477776384068) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963853893275631750) (lf 981896877879017548) (lf 122056931065888) (lf 963853893275631750)) (node (lf 14564335817) (lf 1080983764853276724) (lf 14564335817) (lf 14564335817)) (node (lf 8781695141208057757862) (lf 1022401787338113038) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359023) (lf 76969572433932) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044227608580) (lf 1117010364392734806) (lf 8560280132286187012132) (lf 88255274414894044227608580)) (node (lf 132506252353681) (lf 123158993141818) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194605) (lf 1022424877619511318) (lf 7584194605) (lf 7584194605)) (node (lf 3391845) (lf 990869989521489934) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 131948911886343) (lf 7231817313704694988822) (lf 1368199)) (node (lf 1466419) (lf 1144014369366392876) (lf 999920077514702928) (lf 1466419)) (node (lf 66526426865689) (lf 136354475212878) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023543) (lf 124805710282790) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 981884783385329718) (lf 882790193923620890) (lf 1187857)) (node (lf 55531042086981) (lf 123156979892270) (lf 55531042086981) (lf 55531042086981)) (node (lf 139652943790294) (lf 1144050659827368056) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162371) (lf 124809469624400) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 116557292929102) (lf 107756703432736) (lf 14563877015)) (node (lf 42336231399437) (lf 1144046255204073524) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 972855591482097678) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227961) (lf 8560226075896518934540) (lf 3227961) (lf 3227961))) (node (node (lf 127005338427555) (lf 1144034161180262490) (lf 107756703383600) (lf 127005338427555)) (node (lf 14698602707) (lf 1117010363385823290) (lf 14698602707) (lf 14698602707)) (node (lf 8523735143) (lf 738675007928172570) (lf 8523735143) (lf 8523735143)) (node (lf 3457387) (lf 7305793436785970806798) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187975) (lf 954858787574546478) (lf 738672806019235862) (lf 1187975)) (node (lf 34638441930791) (lf 131948912164908) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622493337) (lf 1144037464882528340) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114783927) (lf 124807857881136) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 112155286781957) (lf 84666556547098) (lf 1543675923)) (node (lf 47834058006599) (lf 9371972905825460846638) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 1022398488668962828) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 666609712812425228) (lf 3260685) (lf 3260685))) (node (node (lf 120956615032972) (lf 139646903238734) (lf 972891874627551264) (lf 120956615032972)) (node (lf 121510062301325) (lf 1116992771199713334) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579047833768) (lf 81370504626196) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260743) (lf 7674521152677973508110) (lf 3260743) (lf 3260743))) (node (node (lf 3825606697) (lf 1080989262411497479) (lf 990906273405468720) (lf 3825606697)) (node (lf 102762974726248130400518164) (lf 1117024657037197370) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510992464) (lf 138003608715290) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3187075) (lf 675621312126959636) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 7674539170375017906196) (lf 286725)) (node (lf 15637749925) (lf 1117018060974129252) (lf 127558247841840) (lf 15637749925)) (node (lf 121510599237829) (lf 123158993158220) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175145169) (lf 91266109194272) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253509) (lf 1026916381478387758) (lf 999889287296352278) (lf 1253509)) (node (lf 93696104730989123407855638) (lf 1117009263874179116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9150593986187843240088) (lf 8855473099850629562452) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2039929) (lf 124809334456368) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 116553870163973) (lf 936833390257618970) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 1080963973643681844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 76972457984012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 675616912067182604) (lf 3195157) (lf 3195157))) (node (node (lf 4228128791) (lf 123159530479700) (lf 122060286918688) (lf 4228128791)) (node (lf 8117504253868195217548) (lf 9150539923744552026166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 124804502372372) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 693632411162066958) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1138823) (lf 116557292929029) (lf 8560027921910960783380) (lf 1138823)) (node (lf 1433647) (lf 1144050653250650119) (lf 122060286918712) (lf 1433647)) (node (lf 47834326425623) (lf 9371927886321861476428) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 124809065988128) (lf 2007251) (lf 2007251))) (node (node (lf 11476770955) (lf 117656670355508) (lf 122055857471510) (lf 11476770955)) (node (lf 11511308765289616048152) (lf 1117018059967332396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956382669815962) (lf 9371972927815693402198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 124807723647038) (lf 2056411) (lf 2056411))) (node (node (lf 14295408787) (lf 136348368306234) (lf 90163711868960) (lf 14295408787)) (node (lf 7047028805) (lf 139646433083444) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 972854491970469900) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 76969572302860) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 981902375571374166) (lf 7674728330355460833316) (lf 12013854883)) (node (lf 62127843434513) (lf 9150611981338590085174) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958059) (lf 124804636344342) (lf 1958059) (lf 1958059)) (node (lf 3293529) (lf 738668407972724750) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1155205) (lf 119855693643820) (lf 1044916484390240276) (lf 1155205)) (node (lf 1071952929991475342) (lf 136347495333932) (lf 8560181070686570725444) (lf 1071952929991475342)) (node (lf 122609976533143) (lf 123159530078286) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 1022424878559035428) (lf 8121131061) (lf 8121131061))) (node (node (lf 918813498284261508) (lf 139647037456436) (lf 7969930271034297679894) (lf 918813498284261508)) (node (lf 4765294659) (lf 1008906383766503470) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 9150666044325327929434) (lf 14832804045) (lf 14832804045)) (node (lf 17114800369) (lf 122058944831556) (lf 17114800369) (lf 17114800369))) (node (node (lf 1677910037) (lf 1026932871938015239) (lf 118753161773088) (lf 1677910037)) (node (lf 6107537483) (lf 131956428636212) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 747675610113163278) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 882782497342423052) (lf 3309873) (lf 3309873))) (node (node (lf 125355601207428) (lf 123159932780551) (lf 936839987327336486) (lf 125355601207428)) (node (lf 1080987069898621072) (lf 116553870327866) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 892973) (lf 972859989528608790) (lf 892973) (lf 892973)) (node (lf 3424615) (lf 936826793187803150) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598023) (lf 139646432804869) (lf 738672804677025814) (lf 598023)) (node (lf 12282388643) (lf 136347495383084) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 1117024657037197390) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800679) (lf 972868785621631014) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 738675005445144602) (lf 2214731789)) (node (lf 117111747289283) (lf 1008923975952810030) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961617) (lf 9372063007504822370404) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 124809469722716) (lf 3514795) (lf 3514795))) (node (node (lf 14698111115) (lf 15033475150) (lf 14898675744) (lf 14698111115)) (node (lf 100344827939109294114947140) (lf 1026920777309962294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835916005) (lf 1044913185855660046) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440955) (lf 7674512145478718750734) (lf 3440955) (lf 3440955))) (node (node (lf 8486322021408760414342) (lf 126458870415367) (lf 114354578505776) (lf 8486322021408760414342)) (node (lf 1744981) (lf 1144034160575987770) (lf 1744981) (lf 1744981)) (node (lf 7449731119) (lf 84669039575066) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 999907978457432078) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 3359103) (lf 81368021467156) (lf 286727)) (node (lf 3959791659) (lf 1117019159478976517) (lf 120952453578808) (lf 3959791659)) (node (lf 119311307415701) (lf 8043735291414593568844) (lf 119311307415701) (lf 119311307415701)) (node (lf 958547) (lf 16844718112) (lf 958547) (lf 958547))) (node (node (lf 1384593) (lf 1080959577141149742) (lf 999890386807996438) (lf 1384593)) (node (lf 100617260679318) (lf 1117010363385823276) (lf 100617260679318) (lf 100617260679318)) (node (lf 1794139) (lf 9372026969911710318676) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 127558583386160) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403111059) (lf 117656804573242) (lf 8560172040397571784730) (lf 10403111059)) (node (lf 963880284776317062) (lf 15032860724) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307766132901) (lf 747674510601535500) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 675616914080448524) (lf 3162391) (lf 3162391))) (node (node (lf 4228079631) (lf 1026937272333533268) (lf 127558247841824) (lf 4228079631)) (node (lf 8707854109071898083468) (lf 8855401025763917086774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 1022425976996937748) (lf 811083) (lf 811083)) (node (lf 3293521) (lf 999883789201260558) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204363) (lf 136348502523909) (lf 936830091722620948) (lf 1204363)) (node (lf 26941189316623) (lf 123156979630124) (lf 122059078811710) (lf 26941189316623)) (node (lf 122610110882003) (lf 1117015866581385292) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 127550328954912) (lf 2023603) (lf 2023603))) (node (node (lf 13624270987) (lf 125353251864628) (lf 936831191234363414) (lf 13624270987)) (node (lf 1414162721943142426) (lf 1117024657037197356) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241869901) (lf 9150666042126304673878) (lf 6241869901) (lf 6241869901)) (node (lf 25502253148) (lf 118753900298302) (lf 25502253148) (lf 25502253148))) (node (node (lf 5838675991) (lf 139647037456442) (lf 972867685371379744) (lf 5838675991)) (node (lf 13490512069) (lf 1117009263874179124) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777095) (lf 1044912086344032268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162407) (lf 990868890009731084) (lf 3162407) (lf 3162407))) (node (node (lf 29140078338083) (lf 1026938371845161046) (lf 8560181053094384680996) (lf 29140078338083)) (node (lf 101553901283135817486237712) (lf 9371981917422762115126) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056363) (lf 1022408384944848918) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 7305658328797149446158) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 15032745991) (lf 999913476418306068) (lf 1105927)) (node (lf 62125695688749) (lf 100060793061420) (lf 8560262135479863541828) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 1080981565829988430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 1022435873675477028) (lf 7852564565) (lf 7852564565))) (node (node (lf 5301985295) (lf 918834388602028086) (lf 999917874599100438) (lf 5301985295)) (node (lf 13624729795) (lf 123156979728430) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 1080989269927788644) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089201) (lf 1022431477910601798) (lf 2089201) (lf 2089201))) (node (node (lf 2214797333) (lf 1080976068271767559) (lf 4161208352) (lf 2214797333)) (node (lf 13758980235) (lf 1080989262411497524) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243881) (lf 124804099670030) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522869) (lf 936825693676224524) (lf 3522869) (lf 3522869))) (node (node (lf 88859811084653856798556166) (lf 1080983766396960858) (lf 936839987327385638) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 139646433083450) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 124809469149206) (lf 15906676941) (lf 15906676941)) (node (lf 3211625) (lf 882783596854099982) (lf 3211625) (lf 3211625)))) (node (node (node (lf 598021) (lf 95666437521454) (lf 882787994900365334) (lf 598021)) (node (lf 31339638464533) (lf 123158993141804) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1008926177526235220) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 1044959919260631078) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 84666153828378) (lf 5436088337)) (node (lf 125908377247941) (lf 9371927869829187059758) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 137998105337868) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227913) (lf 5682236762817187397644) (lf 3227913) (lf 3227913))) (node (node (lf 14832328853) (lf 126452763508814) (lf 972885277557686304) (lf 14832328853)) (node (lf 121510062301387) (lf 7822338321638029361206) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803301) (lf 693635713119502356) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 675618011578810382) (lf 3350935) (lf 3350935))) (node (node (lf 2751782949) (lf 131956428824688) (lf 127550328651824) (lf 2751782949)) (node (lf 51133264076869) (lf 136354475212858) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718439) (lf 1022424877887946778) (lf 17114718439) (lf 17114718439)) (node (lf 3506547) (lf 999917874062229518) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 990873288056242196) (lf 548875)) (node (lf 3959775267) (lf 1144040758115811430) (lf 972885277557686328) (lf 3959775267)) (node (lf 9003002018649834406084) (lf 8855392030659290234956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974899) (lf 16844832800) (lf 974899) (lf 974899))) (node (node (lf 1646761) (lf 1144009971924451374) (lf 882787994900496406) (lf 1646761)) (node (lf 135252212498582) (lf 1117012562409111596) (lf 135252212498582) (lf 135252212498582)) (node (lf 12765561280206010400794) (lf 9371927891819419615318) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130793) (lf 108858295500856) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161240211) (lf 15032860679) (lf 8117504225823265783834) (lf 14161240211)) (node (lf 1035945575395639430) (lf 954875276826345524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497435301) (lf 76972458180620) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408159) (lf 8559964867118130970636) (lf 3408159) (lf 3408159))) (node (node (lf 158331889188880) (lf 1080980467862077524) (lf 1044925280483147812) (lf 158331889188880)) (node (lf 100949364581849158054887438) (lf 9150566945342316298294) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958125) (lf 1022438071625023508) (lf 1958125) (lf 1958125)) (node (lf 3359063) (lf 78069083930638) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 8925954092) (lf 882786895388934164) (lf 1597587)) (node (lf 91277957880799342247591950) (lf 100059182432300) (lf 1044949469739221054) (lf 91277957880799342247591950)) (node (lf 135804653084887) (lf 9150611993433217990732) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 1022408385884373028) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 126450682724359) (lf 1044917583901868054) (lf 1155085)) (node (lf 69823216705591) (lf 954858784151732270) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890977997) (lf 1035951074228093018) (lf 123709890977997) (lf 123709890977997)) (node (lf 1720444884563640382) (lf 127558583386174) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782161559) (lf 954875280248963148) (lf 91263626166304) (lf 118209782161559)) (node (lf 14027399365) (lf 1117010363385823284) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 675618016075104270) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 7674584201973245181964) (lf 3309863) (lf 3309863))) (node (node (lf 88253503491431971867082756) (lf 1080981567373705302) (lf 8117540260117842952228) (lf 88253503491431971867082756)) (node (lf 132506252353741) (lf 112155421147194) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194661) (lf 82470016319510) (lf 7584194661) (lf 7584194661)) (node (lf 3318163) (lf 78069486714894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 126450682658821) (lf 693636809208578070) (lf 581639)) (node (lf 91882494582086001678942224) (lf 123157516566572) (lf 8560262136579375169606) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 1144034160575987790) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114389) (lf 91266109276198) (lf 16712114389) (lf 16712114389))) (node (node (lf 79174434898054) (lf 954863185621057590) (lf 84665616826394) (lf 79174434898054)) (node (lf 55530236715075) (lf 1008918478394589230) (lf 55530236715075) (lf 55530236715075)) (node (lf 1144037465621479638) (lf 1144040764222718054) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2040033) (lf 1044959921408114758) (lf 2040033) (lf 2040033))) (node (node (lf 5972959257) (lf 1144026464464650316) (lf 120952453529632) (lf 5972959257)) (node (lf 1679437) (lf 1117019159478976564) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 1022425976594284558) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473719) (lf 8117450174931155845132) (lf 3473719) (lf 3473719))) (node (node (lf 100617059377319) (lf 1144034160575987717) (lf 8560181054193896308774) (lf 100617059377319)) (node (lf 14698586323) (lf 1144030862041055290) (lf 14698586323) (lf 14698586323)) (node (lf 8523751535) (lf 1130531059885998102) (lf 8523751535) (lf 8523751535)) (node (lf 3342697) (lf 990869989521604622) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598041) (lf 95666437734446) (lf 990874387567869974) (lf 598041)) (node (lf 11363716796102272647188) (lf 1117004865827602476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762043033) (lf 1026943874570682452) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 107758783856688) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940557) (lf 1144014369836744758) (lf 972862187813339162) (lf 14026940557)) (node (lf 8412670172895966150788) (lf 1117015864568119342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811043) (lf 639588119544446988) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 7674485122781442850828) (lf 3178765) (lf 3178765))) (node (node (lf 1220749) (lf 136347495546885) (lf 972886377069330464) (lf 1220749)) (node (lf 130306155323589) (lf 954863182198456374) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 738671709393289236) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260741) (lf 675618013189423118) (lf 3260741) (lf 3260741))) (node (node (lf 3288670245) (lf 139653010219134) (lf 936857579513495600) (lf 3288670245)) (node (lf 102762974726248130400632852) (lf 1080990361923141690) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 990876587061379098) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 5682272796012252938260) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060122629) (lf 738671706910261268) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1144046255204073479) (lf 1044943972181000248) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 9371909871923351961676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13651122103079349665842) (lf 124807857881120) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812045835) (lf 9060171828) (lf 1044917583901753366) (lf 1812045835)) (node (lf 66524279119913) (lf 131956428636204) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 1144037465016746070) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114393) (lf 124809065988152) (lf 16712114393) (lf 16712114393))) (node (node (lf 10182981044251920580612) (lf 125353386082362) (lf 999920073890824218) (lf 10182981044251920580612)) (node (lf 5973286983) (lf 1144026463994478644) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 1022424876948422668) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 7674539165976971395084) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 1144030862511161428) (lf 1044925280483213348) (lf 11208532131)) (node (lf 44535523156041) (lf 1080987068085960758) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941675) (lf 1044959918052671508) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 972855590743441422) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106501) (lf 116557158711340) (lf 1044916484390191124) (lf 106501)) (node (lf 96218744414351) (lf 15032811564) (lf 127558247841854) (lf 96218744414351)) (node (lf 135804250415255) (lf 9371981929517390020684) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 124805576065060) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121270128132100) (lf 136348368306228) (lf 7674737329858134196246) (lf 9887797121270128132100)) (node (lf 4228309039) (lf 1116988373152989230) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 8486529214475047567450) (lf 14832853197) (lf 14832853197)) (node (lf 17114783983) (lf 972885278296047684) (lf 17114783983) (lf 17114783983))) (node (node (lf 7896026202252887867526) (lf 123158993608780) (lf 3758489632) (lf 7896026202252887867526)) (node (lf 15638077641) (lf 1117012562409111604) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 78071969611790) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 882782497342357516) (lf 3457327) (lf 3457327))) (node (node (lf 92370051022980) (lf 1144031962022789206) (lf 91263223595046) (lf 92370051022980)) (node (lf 1080987069898653896) (lf 1026932871938015290) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 893029) (lf 891795196235792406) (lf 893029) (lf 893029)) (node (lf 3424613) (lf 122055320535054) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 131950455947308) (lf 7674539171474529533974) (lf 1630343)) (node (lf 3691421747) (lf 112155286781996) (lf 1044957173300133968) (lf 3691421747)) (node (lf 12691760790363645214744) (lf 139653010145358) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523817079) (lf 124805710331942) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140973581) (lf 123157517213750) (lf 936833390257373210) (lf 1140973581)) (node (lf 97926090784102505085681668) (lf 1035923578652573742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 8855473108646722584676) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 1044959922079203408) (lf 3227907) (lf 3227907))) (node (node (lf 14563877013) (lf 117656670355534) (lf 108856349278240) (lf 14563877013)) (node (lf 51132727140421) (lf 1144050653250650164) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807456308923179341512744) (lf 1022435872199081998) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277113) (lf 8560262104693537964044) (lf 3277113) (lf 3277113))) (node (node (lf 127005875298467) (lf 125359359041636) (lf 114354578456624) (lf 127005875298467)) (node (lf 14430134467) (lf 1144031961552699450) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 1022407285701640218) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 8117450176030667472910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253511) (lf 963865986695086126) (lf 738672806421889046) (lf 1253511)) (node (lf 34638441930775) (lf 136347495546924) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762026697) (lf 8486529211176512684116) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577781975) (lf 114355853721648) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 112159112134714) (lf 936833390257569818) (lf 1812111379)) (node (lf 56630151028807) (lf 9372026949020989390894) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 675616916563476492) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453))) (node (node (lf 2214813719) (lf 139647037456462) (lf 990906273405468704) (lf 2214813719)) (node (lf 130306155323533) (lf 1144014369366589494) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 124804502257684) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342663) (lf 7969669057857863204878) (lf 3342663) (lf 3342663))) (node (node (lf 7046832169) (lf 1080989263955099748) (lf 1044949469739221040) (lf 7046832169)) (node (lf 121510599237843) (lf 1144046255204073530) (lf 121510599237843) (lf 121510599237843)) (node (lf 13577312605488510992432) (lf 1044919782925426714) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3219847) (lf 7674521155976508391444) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 738671705165398036) (lf 548869)) (node (lf 127554691580068) (lf 1144039658604183652) (lf 107756703432760) (lf 127554691580068)) (node (lf 134705007239381) (lf 1080976068271784012) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085498367919587536) (lf 124805710135328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1384581) (lf 1026916381612605486) (lf 8560027923010472411158) (lf 1384581)) (node (lf 93696104703966975552176150) (lf 1144030862041055276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9150562459341049888920) (lf 9150621005030519259220) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 66528305946681) (lf 14898978864) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 116557158711354) (lf 972862187813453850) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 1144014369366392884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 124803965255692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 6051207673089068548108) (lf 3227925) (lf 3227925))) (node (node (lf 4228128783) (lf 123159530078215) (lf 1044953867785797664) (lf 4228128783)) (node (lf 8707800064226900869260) (lf 9371900852629469298742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 882786897469407252) (lf 909411) (lf 909411)) (node (lf 3490127) (lf 693632411698937870) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1204359) (lf 117656804573189) (lf 81367618945044) (lf 1204359)) (node (lf 26941189349415) (lf 1144050653854679160) (lf 1044956066809086008) (lf 26941189349415)) (node (lf 12618104419557713788998) (lf 1026943874033811532) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007219) (lf 124809334456352) (lf 2007219) (lf 2007219))) (node (node (lf 13624254603) (lf 15033475124) (lf 1044917583901818902) (lf 13624254603)) (node (lf 1414164371814629418) (lf 1144039658134208556) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810525) (lf 8855473100950141190230) (lf 1810525) (lf 1810525)) (node (lf 208914994790492) (lf 124807857881150) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14295441557) (lf 136348502523962) (lf 90164114522144) (lf 14295441557)) (node (lf 5973352521) (lf 981901273039798324) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 1022435872064864268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 76969974956044) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 123159664697430) (lf 8117450188125295378468) (lf 12013887651)) (node (lf 62127843418185) (lf 9371972910223507357750) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859787) (lf 738672808904917014) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 7305649321597894688782) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1220741) (lf 119855827861548) (lf 8117450179329202356244) (lf 1220741)) (node (lf 130853629149326) (lf 139646432870444) (lf 8117504248913009967172) (lf 130853629149326)) (node (lf 9076798002144061571270) (lf 1117009263874179150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 1022425978070679588) (lf 958565) (lf 958565))) (node (node (lf 1171471) (lf 100064484081718) (lf 8117504223624242528278) (lf 1171471)) (node (lf 13356277955) (lf 8855256906177794457646) (lf 13356277955) (lf 13356277955)) (node (lf 1008927827197329612) (lf 9372026973210245202010) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114800353) (lf 124809469526084) (lf 17114800353) (lf 17114800353))) (node (node (lf 2214797335) (lf 1026932874287022156) (lf 120952453464096) (lf 2214797335)) (node (lf 6107553867) (lf 136354475212852) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 78071969742862) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375413) (lf 936825693676175372) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 123159933149274) (lf 990883183661088806) (lf 1368103)) (node (lf 8855446076609772716176) (lf 15033024570) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315497005) (lf 1022435872735952918) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 990869989521555470) (lf 3457383) (lf 3457383)))) (node (node (node (lf 139269) (lf 139646903238700) (lf 82466593570838) (lf 139269)) (node (lf 12282388627) (lf 139646432919596) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 1144046255204073550) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800663) (lf 1022435873809694758) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1080963973643681797) (lf 7674584209669826576410) (lf 3288473613)) (node (lf 125907840311491) (lf 9371909855430677545006) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305049) (lf 9372026979807314968678) (lf 15101305049) (lf 15101305049)) (node (lf 3383707) (lf 1044959922884509788) (lf 3383707) (lf 3383707))) (node (node (lf 119857170497674) (lf 15033024519) (lf 127550328651808) (lf 119857170497674)) (node (lf 100344827885064449117683724) (lf 1080963973643714614) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608659657) (lf 1044959917650018318) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473723) (lf 999880490666328078) (lf 3473723) (lf 3473723))) (node (node (lf 8486322024707362447494) (lf 126458870685798) (lf 118753161887792) (lf 8486322024707362447494)) (node (lf 51133264076883) (lf 125359358771258) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194343) (lf 124804904976410) (lf 16175194343) (lf 16175194343)) (node (lf 3359091) (lf 8560181040999756775438) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 882786895388737556) (lf 548871)) (node (lf 3154468899) (lf 1117019160351539302) (lf 14898675768) (lf 3154468899)) (node (lf 134704738771093) (lf 1008922878454431820) (lf 134704738771093) (lf 134704738771093)) (node (lf 958515) (lf 6644236320) (lf 958515) (lf 958515))) (node (node (lf 1646737) (lf 1116988374025961518) (lf 8560036930209727168534) (lf 1646737)) (node (lf 135252212596902) (lf 1144031961552699436) (lf 135252212596902) (lf 135252212596902)) (node (lf 1558296054712647754) (lf 9372062998708729348180) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 13872496543863466033208) (lf 15234220088) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013723795) (lf 119855827861562) (lf 7674737332057157451802) (lf 12013723795)) (node (lf 1035937878814244998) (lf 131948912001076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134705812644037) (lf 1022408384273760268) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227927) (lf 7305586270103599759372) (lf 3227927) (lf 3227927))) (node (node (lf 4228046863) (lf 1035944471454072916) (lf 90163711967268) (lf 4228046863)) (node (lf 44535523139655) (lf 9371909859828724056118) (lf 44535523139655) (lf 44535523139655)) (node (lf 811051) (lf 1022431474555158548) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 8559982882616152113166) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 95666437472300) (lf 990873288056373268) (lf 1335435)) (node (lf 34637904994319) (lf 1035923578652311596) (lf 972891874627551294) (lf 34637904994319)) (node (lf 119311441748167) (lf 1144037464345657420) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 127558583386144) (lf 2056419) (lf 2056419))) (node (node (lf 11476885643) (lf 125351036878855) (lf 972859988790198294) (lf 11476885643)) (node (lf 11584834533905444192282) (lf 1144046255204073516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241820749) (lf 9372026971011221946454) (lf 6241820749) (lf 6241820749)) (node (lf 208914994790492) (lf 124809065988158) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 5838659603) (lf 112159112151116) (lf 122056796831776) (lf 5838659603)) (node (lf 14027399367) (lf 1144030862041055284) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288199) (lf 1044959917515800588) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211559) (lf 1044912086343483404) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 1035945570965700694) (lf 8117504231320823922724) (lf 29140078370853)) (node (lf 12396716465226405969936) (lf 9150666024534118629430) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1663147) (lf 82470016253974) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 7674593210272011567118) (lf 3490139) (lf 3490139)))) (node (node (node (lf 122887) (lf 15033491500) (lf 8560226080294565445652) (lf 122887)) (node (lf 62125695688745) (lf 954863182198259756) (lf 999913479773749318) (lf 62125695688745)) (node (lf 9076798002144061472918) (lf 1117010363385823310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 1022438072698765348) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370723237347941498886) (lf 100064484245558) (lf 999920073622388758) (lf 81605370723237347941498886)) (node (lf 14161600707) (lf 1080959575597203502) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612375) (lf 1144039664711090276) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089185) (lf 1022435875957178438) (lf 2089185) (lf 2089185))) (node (node (lf 3825410069) (lf 1117004865827602437) (lf 107756703383584) (lf 3825410069)) (node (lf 14698504387) (lf 1117018059967332404) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755017) (lf 882783598934523918) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359031) (lf 122055186432012) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120682653817520134) (lf 1117012562409111557) (lf 990883183661137958) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 981901273039798330) (lf 6107619411) (lf 6107619411)) (node (lf 131957302001868) (lf 138003608682518) (lf 131957302001868) (lf 131957302001868)) (node (lf 3228009) (lf 891790796243058702) (lf 3228009) (lf 3228009)))) (node (node (node (lf 335889) (lf 819750798753185838) (lf 891795194289324054) (lf 335889)) (node (lf 64324987297813) (lf 1026932871938015276) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930391) (lf 8855419056655101018196) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 6644236336) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 1116992772072472630) (lf 84666556481562) (lf 5436219409)) (node (lf 7822338331541218279556) (lf 1026943872020545582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827491) (lf 137998642208788) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 639588115048153100) (lf 3260681) (lf 3260681))) (node (node (lf 1269901) (lf 126452897726542) (lf 990899676335603744) (lf 1269901)) (node (lf 114912724082829) (lf 1008918478931460150) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 1022401787740766228) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 6051207674188580175886) (lf 3547567) (lf 3547567))) (node (node (lf 3288670247) (lf 136354475319416) (lf 936856480001851440) (lf 3288670247)) (node (lf 51133264076821) (lf 139653010145338) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 1022431474957811738) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 999920073085517838) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 122055723057172) (lf 286739)) (node (lf 11745452195) (lf 1144040757645852679) (lf 990899676335603768) (lf 11745452195)) (node (lf 8117540287063797563540) (lf 9150539935839179931724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 811091) (lf 107758783856672) (lf 811091) (lf 811091))) (node (node (lf 7379454317793767374980) (lf 100064484048948) (lf 936831191234248726) (lf 7379454317793767374980)) (node (lf 1107986125593821334) (lf 1144034160575987756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558295504352788506) (lf 1035951073959657558) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16712130777) (lf 124807857881144) (lf 16712130777) (lf 16712130777))) (node (node (lf 7748434236364146507923) (lf 15033491514) (lf 999913476820959258) (lf 7748434236364146507923)) (node (lf 1646665) (lf 123158993141812) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 124803965452300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490079) (lf 693631310576697356) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 1117009263874179077) (lf 90164114685988) (lf 1335331)) (node (lf 12322920481182758551566) (lf 9371927874227233570870) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941731) (lf 122055723606036) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 78069486583822) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597603) (lf 112159112134700) (lf 936830091722686484) (lf 1597603)) (node (lf 91277957943850287122169870) (lf 112155286732844) (lf 122060286918718) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 9371972922318135263308) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 90166597648420) (lf 1859763) (lf 1859763))) (node (node (lf 9887652990688889487364) (lf 131950321729588) (lf 7305793441184017317910) (lf 9887652990688889487364)) (node (lf 4228341807) (lf 123156979679278) (lf 4228341807) (lf 4228341807)) (node (lf 15101305051) (lf 1080987070501879898) (lf 15101305051) (lf 15101305051)) (node (lf 210015244697662) (lf 891820485003231300) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118209782145171) (lf 963882479369502796) (lf 891803990382395424) (lf 118209782145171)) (node (lf 14564270277) (lf 1144031961552699444) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1022399588314824718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457325) (lf 8117306059743079727116) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 1117010363385823237) (lf 8560262117887677497380) (lf 88255274378863047984037892)) (node (lf 123709085556881) (lf 954875276826345530) (lf 123709085556881) (lf 123709085556881)) (node (lf 925805) (lf 124804636540950) (lf 925805) (lf 925805)) (node (lf 3514795) (lf 891790796242944014) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 126452763508780) (lf 693636809745448982) (lf 1171591)) (node (lf 11216124826914795094032) (lf 1080963973643681836) (lf 999920076843614278) (lf 11216124826914795094032)) (node (lf 48934106603545) (lf 125359358771278) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 124805710217254) (lf 16443547861) (lf 16443547861))) (node (node (lf 95667176464518) (lf 963870384741597238) (lf 84666153697306) (lf 95667176464518)) (node (lf 55530505183301) (lf 8855355985369596788782) (lf 55530505183301) (lf 55530505183301)) (node (lf 139653010940122) (lf 1117024664016584816) (lf 139653010940122) (lf 139653010940122)) (node (lf 1974497) (lf 1022435876628267088) (lf 1974497) (lf 1974497))) (node (node (lf 5973155865) (lf 1144026464598868044) (lf 14898626592) (lf 5973155865)) (node (lf 51132727140427) (lf 1144040757645852724) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500738633) (lf 936826794463068174) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178809) (lf 8560172032700990390284) (lf 3178809) (lf 3178809))) (node (node (lf 127005875314855) (lf 1144034161046044762) (lf 999913477626265638) (lf 127005875314855)) (node (lf 14295916739) (lf 123159664312378) (lf 14295916739) (lf 14295916739)) (node (lf 7584211023) (lf 84669039378458) (lf 7584211023) (lf 7584211023)) (node (lf 3359083) (lf 122055320649742) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598057) (lf 95666571952174) (lf 122055857274902) (lf 598057)) (node (lf 1499191) (lf 1144026463994478636) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1035951073825439828) (lf 123709622493385) (lf 123709622493385)) (node (lf 17114783975) (lf 124807723647024) (lf 17114783975) (lf 17114783975))) (node (node (lf 114358941237388) (lf 1144014369366392839) (lf 990876586591256602) (lf 114358941237388)) (node (lf 8412670172896167501956) (lf 1144037462332391470) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876195) (lf 1022395190134030348) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 999877191997177868) (lf 3195149) (lf 3195149))) (node (node (lf 1810581) (lf 136348368306254) (lf 122059078811680) (lf 1810581)) (node (lf 114912724033677) (lf 123157516763190) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 1022407285298987028) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342661) (lf 675618013592076302) (lf 3342661) (lf 3342661))) (node (node (lf 3825541157) (lf 1035953267681312868) (lf 990900775847247920) (lf 3825541157)) (node (lf 102762974708232082422267924) (lf 1117019159478976570) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722499121) (lf 1022438072027676698) (lf 62129722499121) (lf 62129722499121)) (node (lf 3449251) (lf 675621310113693716) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 9060171781) (lf 7674584206371291693076) (lf 1138821)) (node (lf 11068532859376786292772) (lf 1144046255808168048) (lf 122059749982264) (lf 11068532859376786292772)) (node (lf 9003002018649834291348) (lf 1008926176989364300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023669) (lf 124808529051680) (lf 2023669) (lf 2023669))) (node (node (lf 1812062219) (lf 112159112134708) (lf 82467533291542) (lf 1812062219)) (node (lf 66524279119897) (lf 136354475212844) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 8486529212276024311894) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016089) (lf 124809334456376) (lf 16712016089) (lf 16712016089))) (node (node (lf 83418980840614172431630340) (lf 131950321729594) (lf 8560280126788628873242) (lf 83418980840614172431630340)) (node (lf 7047028807) (lf 15033024564) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 891789698677653516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 8559982881516640485388) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 1144030862041055239) (lf 936838887815757860) (lf 11476967587)) (node (lf 62127843434573) (lf 1117015865104990262) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958115) (lf 693636812631130134) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 990869989521358862) (lf 3211609) (lf 3211609)))) (node (node (node (lf 172037) (lf 116557292929068) (lf 936830091722735636) (lf 172037)) (node (lf 131403384938639) (lf 125351036878892) (lf 7674737355146901635140) (lf 131403384938639)) (node (lf 122609976631495) (lf 9150666036628746534988) (lf 122609976631495) (lf 122609976631495)) (node (lf 991349) (lf 90166597763108) (lf 991349) (lf 991349))) (node (node (lf 9887797121270329483268) (lf 136348502523956) (lf 7969885235038023893014) (lf 9887797121270329483268)) (node (lf 69823216672815) (lf 1144009971319865390) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890928845) (lf 8855464095949909688410) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114783967) (lf 1022435875822960708) (lf 17114783967) (lf 17114783967))) (node (node (lf 963870386017198214) (lf 123158993141767) (lf 4161142816) (lf 963870386017198214)) (node (lf 15638143177) (lf 1144034160575987764) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 124804099473422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 936825693676109836) (lf 3211569) (lf 3211569))) (node (node (lf 1026913085091496068) (lf 1144031962157006934) (lf 891803990382477350) (lf 1026913085091496068)) (node (lf 1008921229187940496) (lf 1080976068271767610) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315693645) (lf 1022425977131155478) (lf 7315693645) (lf 7315693645)) (node (lf 3457381) (lf 1044913185855242254) (lf 3457381) (lf 3457381)))) (node (node (node (lf 139271) (lf 136347495268357) (lf 7969687076654419230742) (lf 139271)) (node (lf 3959857203) (lf 15032860716) (lf 1044957174105440348) (lf 3959857203)) (node (lf 103972048106303450790821912) (lf 1117018059967332430) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 882796793074057254) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731791) (lf 123157516566535) (lf 972862187813208090) (lf 2214731791)) (node (lf 97926681079912863791333380) (lf 1144009971320078382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 9150621013826612281444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260675) (lf 1022438076188426328) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 117656804573262) (lf 114354578505760) (lf 1269787)) (node (lf 44535388872717) (lf 918834384642457654) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 990869989991612430) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309881) (lf 5534689832924518449166) (lf 3309881) (lf 3309881))) (node (node (lf 127005875364007) (lf 125359358771207) (lf 120952453529648) (lf 127005875364007)) (node (lf 14430134419) (lf 123159932780602) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 747682207182929946) (lf 7449927727) (lf 7449927727)) (node (lf 3375473) (lf 999906878945787918) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384583) (lf 981880385338818606) (lf 7674584207470803320854) (lf 1384583)) (node (lf 31339772698647) (lf 139646433083436) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762026649) (lf 8855464092651374805076) (lf 136903762026649) (lf 136903762026649)) (node (lf 16577781943) (lf 124808529051696) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 112159246352442) (lf 122056125906970) (lf 3422724115)) (node (lf 56630687899719) (lf 9372062977818008420398) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 1022399588180606988) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 666609713886167052) (lf 3326221) (lf 3326221))) (node (node (lf 2214813711) (lf 963886877550231636) (lf 122059749982240) (lf 2214813711)) (node (lf 121509793800333) (lf 8043735279319965663286) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 81370504691732) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 999881590177972238) (lf 3375437) (lf 3375437))) (node (node (lf 7046897705) (lf 1117018059967332357) (lf 1044953867785797680) (lf 7046897705)) (node (lf 119311307530437) (lf 1144050653250650170) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312605488510795824) (lf 1044959918455324698) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375485) (lf 8117243013746342936596) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 81367081943060) (lf 90119)) (node (lf 1400875) (lf 1144039658738401380) (lf 114354578505784) (lf 1400875)) (node (lf 121510599237781) (lf 1144026463994495052) (lf 121510599237781) (lf 121510599237781)) (node (lf 974965) (lf 6644170784) (lf 974965) (lf 974965))) (node (node (lf 1646725) (lf 1035923580867362862) (lf 7674593214670058078230) (lf 1646725)) (node (lf 100617327796375) (lf 123159664312364) (lf 100617327796375) (lf 100617327796375)) (node (lf 9150593986187843141784) (lf 9371981933915436531796) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66527500640313) (lf 15235530800) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 116557292929082) (lf 122056125956122) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 112155286782004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134706081112293) (lf 738667311346778124) (lf 134706081112293) (lf 134706081112293)) (node (lf 3277077) (lf 675616913140924428) (lf 3277077) (lf 3277077))) (node (node (lf 1812127759) (lf 123159530496084) (lf 122060555386912) (lf 1812127759)) (node (lf 8707854109071898132620) (lf 1008923976489680950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 1022424877485293588) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 693632412101591054) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 119855827861509) (lf 81368021598228) (lf 1335431)) (node (lf 26941189349391) (lf 95661001654316) (lf 127558247841848) (lf 26941189349391)) (node (lf 12618104419557713788950) (lf 1035951073288568908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 15235530784) (lf 2023651) (lf 2023651))) (node (node (lf 10403045515) (lf 15032811527) (lf 882787994900611094) (lf 10403045515)) (node (lf 1414164371814629402) (lf 1080990361923141676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 51133398294605) (lf 9150621006130030886998) (lf 51133398294605) (lf 51133398294605)) (node (lf 25502318700) (lf 114355853721662) (lf 25502318700) (lf 25502318700))) (node (node (lf 954846693886673028) (lf 139646903238714) (lf 882795691481792544) (lf 954846693886673028)) (node (lf 7047094345) (lf 123159530078260) (lf 7047094345) (lf 7047094345)) (node (lf 108203214755541699262988326) (lf 1022438071088152588) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260709) (lf 882782497342226444) (lf 3260709) (lf 3260709))) (node (node (lf 8338730055520019054755) (lf 123159664713814) (lf 999906880422182948) (lf 8338730055520019054755)) (node (lf 62127843418129) (lf 8855473083357955145782) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859755) (lf 1022407285433204758) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 7674584203072756809742) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1351813) (lf 15032745989) (lf 999907978860085268) (lf 1351813)) (node (lf 130853629116558) (lf 100059450884140) (lf 999913479639531588) (lf 130853629116558)) (node (lf 8191327264458147414166) (lf 1144030862041055310) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 1022431475628900388) (lf 958549) (lf 958549))) (node (node (lf 5301739535) (lf 100064618299446) (lf 999913476552523798) (lf 5301739535)) (node (lf 13624713411) (lf 9371765740242601426990) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 9372063002007264231514) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089209) (lf 1044942872669610052) (lf 2089209) (lf 2089209))) (node (node (lf 3825410071) (lf 1035940073541779532) (lf 14898561056) (lf 3825410071)) (node (lf 13758980291) (lf 139653010145332) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 124804099604494) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 1044912086343680012) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 1035947770123173978) (lf 1044926379994841126) (lf 56628540203047)) (node (lf 1728595) (lf 131948912164922) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 1022438071759241238) (lf 16175177957) (lf 16175177957)) (node (lf 3506535) (lf 122055320600590) (lf 3506535) (lf 3506535)))) (node (node (node (lf 204805) (lf 139646432804871) (lf 82467130441750) (lf 204805)) (node (lf 100067571941522) (lf 963882476215304236) (lf 100067571941522) (lf 100067571941522)) (node (lf 136903762043093) (lf 1144050653250650190) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523800631) (lf 1022438072832983078) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1080963975053443126) (lf 7969732114849716273178) (lf 5435957261)) (node (lf 125908377182403) (lf 1008926174976098350) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305041) (lf 9372063008604333998182) (lf 15101305041) (lf 15101305041)) (node (lf 3178761) (lf 127558584352872) (lf 3178761) (lf 3178761))) (node (node (lf 10403094669) (lf 15033491534) (lf 891820483057057824) (lf 10403094669)) (node (lf 100344827939107644646129676) (lf 1116992771199549494) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 675621314609987604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 8559955861018387841038) (lf 3506491) (lf 3506491))) (node (node (lf 8486322024707295297670) (lf 131956428808304) (lf 120952453578800) (lf 8486322024707295297670)) (node (lf 48933972369477) (lf 126458870415418) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 124804905025562) (lf 17114734831) (lf 17114734831)) (node (lf 3391859) (lf 8117504219226196017166) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 936830091722489876) (lf 155659)) (node (lf 3959808043) (lf 1117019160485757030) (lf 127550328651832) (lf 3959808043)) (node (lf 121510330671253) (lf 8412670172889455689804) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 15234170912) (lf 974947) (lf 974947))) (node (node (lf 1384601) (lf 1116988374160179246) (lf 82467130572822) (lf 1384601)) (node (lf 135252212596886) (lf 123159932780588) (lf 135252212596886) (lf 135252212596886)) (node (lf 1558296054712647706) (lf 1008926177660452950) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 13872496543862660726840) (lf 107758783856696) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161207443) (lf 15032860677) (lf 8560181047596826542106) (lf 14161207443)) (node (lf 8486466154191170060422) (lf 136347495383092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644005) (lf 76972458115084) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 7674521151578461880332) (lf 3293463) (lf 3293463))) (node (node (lf 1288063580436119566) (lf 1035944471588290644) (lf 936838887815643172) (lf 1288063580436119566)) (node (lf 44535523106831) (lf 1008926175512969270) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 972858890016981012) (lf 614443) (lf 614443)) (node (lf 3375445) (lf 738668406630514702) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 3490021381) (lf 122055723188244) (lf 1597579)) (node (lf 34637770711055) (lf 1116988373152940076) (lf 990906273405468734) (lf 34637770711055)) (node (lf 119311441748119) (lf 8486529206778466173004) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 138004279394336) (lf 2056403) (lf 2056403))) (node (node (lf 13624369291) (lf 126450682724357) (lf 990874387568115734) (lf 13624369291)) (node (lf 34638576148527) (lf 1144050653250650156) (lf 34638576148527) (lf 34638576148527)) (node (lf 1567303803656110156) (lf 9372062999808240975958) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2089087) (lf 15235530814) (lf 2089087) (lf 2089087))) (node (node (lf 5838921751) (lf 112159246368844) (lf 1044925280483049504) (lf 5838921751)) (node (lf 14564270279) (lf 123159664312372) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288167) (lf 666610816820346894) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 738667308863750156) (lf 3227943) (lf 3227943))) (node (node (lf 55528357437477) (lf 1035945571099918422) (lf 999913477492047908) (lf 55528357437477)) (node (lf 123709085556937) (lf 9372026953419035902006) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224444023323630321834) (lf 124804636475414) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 8117315068041846112270) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 125353251864620) (lf 8560280123490093989908) (lf 188423)) (node (lf 62125695672361) (lf 963870381587218476) (lf 8560226107782356140102) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 123159932780622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 1044925280483565604) (lf 7852433461) (lf 7852433461))) (node (node (lf 96216999387275) (lf 100064618463286) (lf 8560280124589605617686) (lf 96216999387275)) (node (lf 8338874188302428700867) (lf 1116988373153038382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479638) (lf 1080990369439416422) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16712081633) (lf 1022438074980466758) (lf 16712081633) (lf 16712081633))) (node (node (lf 5972893717) (lf 1117004866700378188) (lf 114354578456608) (lf 5972893717)) (node (lf 14698504331) (lf 1144039658134208564) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642341) (lf 1022424877082640398) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408183) (lf 7674728317161321299980) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120685952419553286) (lf 1117012563281772634) (lf 1044926379994890278) (lf 88859811120685952419553286)) (node (lf 6107586579) (lf 123159530078266) (lf 6107586579) (lf 6107586579)) (node (lf 1957999) (lf 1044917583902171158) (lf 1957999) (lf 1957999)) (node (lf 3260777) (lf 936826793187852302) (lf 3260777) (lf 3260777)))) (node (node (node (lf 598033) (lf 95666437570606) (lf 936831191234117654) (lf 598033)) (node (lf 11363716797751741530148) (lf 1035940071326973996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622509721) (lf 9150566961834990714964) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130791) (lf 15234170928) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 1116992772206690358) (lf 882790193923751962) (lf 9731956877)) (node (lf 8412634141899923931268) (lf 1035951071275302958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 137998776426518) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 639588116121894924) (lf 3293449) (lf 3293449))) (node (node (lf 14832328845) (lf 131950321729614) (lf 1044942872669356064) (lf 14832328845)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 81370504495124) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 6124994650483552600078) (lf 3195205) (lf 3195205))) (node (node (lf 3825541159) (lf 139653010202750) (lf 990899676335603760) (lf 3825541159)) (node (lf 48933972254741) (lf 1117018059967332410) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 972862188551864346) (lf 17114718383) (lf 17114718383)) (node (lf 3375481) (lf 8560280120191559106574) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 1044916484389994516) (lf 548883)) (node (lf 11745452171) (lf 1144040758250029158) (lf 936857579513495608) (lf 11745452171)) (node (lf 9003002018649834406036) (lf 9371900864724097204300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811059) (lf 124807723647008) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 3892740101) (lf 990874387568001046) (lf 1138699)) (node (lf 66524279136309) (lf 125359358771244) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350171) (lf 1080987070233444438) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 124808529051704) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 125351036928005) (lf 8560226083593100328986) (lf 1220629)) (node (lf 4899528773) (lf 1080976068271767604) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 124803965501452) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 693631311650439180) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 1117009264746889300) (lf 936838887815708708) (lf 2617548835)) (node (lf 12322920480632667160590) (lf 1026943872557416502) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056429) (lf 124809469132820) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 891790796242812942) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 112155286667271) (lf 972858889278521364) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 116553870114860) (lf 122060555386942) (lf 91277957943850287122137102)) (node (lf 135804250415303) (lf 8855473095452583051340) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 124805575999524) (lf 1728691) (lf 1728691))) (node (node (lf 9887797105876965343236) (lf 131950455947316) (lf 999906879482658838) (lf 9887797105876965343236)) (node (lf 69823216705583) (lf 1026916379263402030) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733455565) (lf 1117015867520909402) (lf 121510733455565) (lf 121510733455565)) (node (lf 210015244632126) (lf 1022425980218163268) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 819738705199775878) (lf 963882479503720524) (lf 990883183660941344) (lf 819738705199775878)) (node (lf 15638012101) (lf 123159932780596) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 693632414584619022) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 999889286625263628) (lf 3522861) (lf 3522861))) (node (node (lf 88255274414891845003001860) (lf 1117010364258517078) (lf 999920074561912868) (lf 88255274414891845003001860)) (node (lf 132506252353737) (lf 963882476215304250) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194637) (lf 882787996981035030) (lf 7584194637) (lf 7584194637)) (node (lf 3375461) (lf 936826793187737614) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 131950321729580) (lf 693636810148102166) (lf 1237127)) (node (lf 11216124826914660876304) (lf 1116992771199516716) (lf 999917878491414608) (lf 11216124826914660876304)) (node (lf 66526426865737) (lf 131956428636238) (lf 66526426865737) (lf 66526426865737)) (node (lf 136355885383892) (lf 91266109341734) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 95667109314694) (lf 981884783251111990) (lf 84666556350490) (lf 95667109314694)) (node (lf 55531042054213) (lf 9371864819434403758126) (lf 55531042054213) (lf 55531042054213)) (node (lf 139653010940118) (lf 1144046261780856944) (lf 139653010940118) (lf 139653010940118)) (node (lf 139654621692128) (lf 1022438075651555408) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 10268893333) (lf 116557158711374) (lf 127550328602656) (lf 10268893333)) (node (lf 44535388921869) (lf 1117024657037197364) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642313) (lf 1022431474152505358) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211577) (lf 8560181039900245147660) (lf 3211577) (lf 3211577))) (node (node (lf 100617059360931) (lf 1144034160575987719) (lf 4161208368) (lf 100617059360931)) (node (lf 14295916691) (lf 1080981565829988410) (lf 14295916691) (lf 14295916691)) (node (lf 7584210991) (lf 124804904779802) (lf 7584210991) (lf 7584210991)) (node (lf 3391851) (lf 1044913185855356942) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869320014184452) (lf 954858787440328750) (lf 1044917583901622294) (lf 79791760605869320014184452)) (node (lf 31339772796951) (lf 15033024556) (lf 31339772796951) (lf 31339772796951)) (node (lf 136904298930389) (lf 1080987070099226708) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114783959) (lf 108858295500848) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 1044919782925008922) (lf 1204243)) (node (lf 1630279) (lf 8486529190285791756334) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 666609717308719116) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 1810573) (lf 136348502523982) (lf 1044943972181000224) (lf 1810573)) (node (lf 130306960662733) (lf 1080963973643878454) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150634525732254580904) (lf 747678908648046612) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162439) (lf 7305586271203111387150) (lf 3162439) (lf 3162439))) (node (node (lf 7046766629) (lf 1080989263820882020) (lf 1044943972181000240) (lf 7046766629)) (node (lf 102762974726246480931749908) (lf 1144040757645852730) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 124809469181978) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473785) (lf 675621311724306452) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 112159246352389) (lf 7969732111551181389844) (lf 1335429)) (node (lf 11068532859376786292748) (lf 1144050653250650117) (lf 1044949469739221048) (lf 11068532859376786292748)) (node (lf 1761367) (lf 8412697194487219961932) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 138002668584992) (lf 2056437) (lf 2056437))) (node (node (lf 9597722763) (lf 9060335668) (lf 936831191234314262) (lf 9597722763)) (node (lf 11511025036863824265240) (lf 139653010145324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029609626) (lf 8855464093750886432854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933528) (lf 127550328954936) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10182981059645284720644) (lf 131950455947322) (lf 1044957169676255258) (lf 10182981059645284720644)) (node (lf 5436416069) (lf 131948912164916) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 1022425976460066828) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 738667307118886924) (lf 3326241) (lf 3326241))) (node (node (lf 12013838499) (lf 1144030862645379156) (lf 990882084149510180) (lf 12013838499)) (node (lf 44535523155985) (lf 1144037462869262390) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056431) (lf 1022401787874983958) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 122055320403982) (lf 3227993) (lf 3227993)))) (node (node (node (lf 303109) (lf 117656670355500) (lf 990873288056487956) (lf 303109)) (node (lf 96218677297294) (lf 126450682724396) (lf 8117459212916736180292) (lf 96218677297294)) (node (lf 122609976631447) (lf 9372026965513663807564) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 124805576114212) (lf 8121131109) (lf 8121131109))) (node (node (lf 13758472331) (lf 139646903238708) (lf 8117459187627968741398) (lf 13758472331)) (node (lf 8523341879) (lf 819750793585803310) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 9371972930014716657754) (lf 15101305045) (lf 15101305045)) (node (lf 17114718431) (lf 990899676805562436) (lf 17114718431) (lf 17114718431))) (node (node (lf 963870385950048390) (lf 123158993625164) (lf 107756703318048) (lf 963870385950048390)) (node (lf 1663051) (lf 125359358771252) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 738668410858405902) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 990868890009862156) (lf 3244337) (lf 3244337))) (node (node (lf 1026913085091496068) (lf 123159932780549) (lf 990883183661023270) (lf 1026913085091496068)) (node (lf 1080978823225868432) (lf 1117004865827602490) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7315693613) (lf 1022431474689376278) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 78069486780430) (lf 3359079) (lf 3359079)))) (node (node (node (lf 204807) (lf 136348368306220) (lf 999883789738131478) (lf 204807)) (node (lf 3959873587) (lf 125351036928044) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 1144039658134208590) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 1022424878693253158) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473615) (lf 123157517230134) (lf 122056125710362) (lf 3288473615)) (node (lf 97926681115941660810297348) (lf 1008922876441165870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 9371981942711529554020) (lf 15101321433) (lf 15101321433)) (node (lf 3293443) (lf 124809469689944) (lf 3293443) (lf 3293443))) (node (node (lf 6107389979) (lf 119855693643854) (lf 118753161887776) (lf 6107389979)) (node (lf 51132727140365) (lf 981884780365168694) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205353373736) (lf 1022438071222370318) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 6051198666989325418510) (lf 3359035) (lf 3359035))) (node (node (lf 6715398561535624495238) (lf 125359359058020) (lf 14898626608) (lf 6715398561535624495238)) (node (lf 14698569923) (lf 1080983764853276730) (lf 14698569923) (lf 14698569923)) (node (lf 8523735119) (lf 84669039509530) (lf 8523735119) (lf 8523735119)) (node (lf 3408241) (lf 8560172033800502018062) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646727) (lf 123156980342830) (lf 7969732112650693017622) (lf 1646727)) (node (lf 34638307581975) (lf 123159530078252) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150593986187843240136) (lf 9150611997831264501844) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16577650871) (lf 118753900298288) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 8926117946) (lf 1044919782925074458) (lf 5570207763)) (node (lf 47834057990211) (lf 123157516566580) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731139018789) (lf 693631315072991244) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383))) (node (node (lf 4228128795) (lf 981901276059746388) (lf 1044949469739221024) (lf 4228128795)) (node (lf 130305886822541) (lf 1008922876978036790) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 124804502323220) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 8559964868217642598414) (lf 3457357) (lf 3457357))) (node (node (lf 11342766245) (lf 1117018060839911524) (lf 122060555386928) (lf 11342766245)) (node (lf 119311307530389) (lf 954875276826361932) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 90166597550112) (lf 132507192074449) (lf 132507192074449)) (node (lf 3391869) (lf 999881590580625428) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p32022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14929cfc5e110154e760a692d2a73723ec2568904a72b011402493948e8b19142dd84ed0f6e1d143fe850504e60fc435653998c8a4e5e2dd86a68e6b1f8c39a539588ee10529c9c04300920ecc1c55391868a49aa93bc20f24ed4b7e2b3866f0f01202e35392df10151e0e3f187828ebf125c0b246e58dca1d7a9c1c3ef27054e3e2168638a71b099c31c538b84164ba294fd29f0c354e260f58e6aa6f74dec03b47c380ee4dec05e47818bca14da28ac4f50a2915ae3e187f50f011456328856b0a291ef63f187bca70f176429146eb8fda1bac03b5365a6ca01da9b5c07726d606ca9c2c7bb0fea200a385c7f90e151f9e40087e70c351bb63768076a7074dfc08d879d0e071fec3815381895630b29bfc32108c14df603b80b526f74dbc374479f8f3e1fb49bcc71b03254dde63584ad18394b2625584a918191bd696486f4a6eb0ee404a47518fea1d429b9c64d0fd31fd43f4861aa6e31fb43cf46ff8ff21bfa3ccc669084a1e64291536f8ff61bd29b6c9db13be02529b5c7230dd11d263e287488ddb1bb408d87db0e0d4da623092d180ee4b443d05365a6ca1baa9b3c32502a611841d6879f26cb1fb43c447258fda1c929b1ca05140e02529b0c0f101294d7e10582a8a6bb051c0aa8426a54b49ac32392a4a6b70aa43b48494a6b30f64166830a883b07cc0d94415882a188c20e5357859a0b1420947698ed21db43d7535585664c623cbc7f50f2d4d4e3da8784a6a31db43b447c58fc61f12974c2b325d14d3e12f82b105494d3626f83ba9017202c3af934b8d66184c15253498ffa4d1e406880b0d614d165879343857249ea9a0c5f30dad4cfe153933da5361ff2975c4ef25d54cee33185d90d614ce60ee8240a66f169431984a0a66b0c04291533388860a52998c33701294cbe1a483d3096e1282996d2d100ed4cae38d87598fda1d62994c2030af11d763d9875ca643118c99053278a6215da3d2c5d30f491f662e986b08b231f642c853258bd209023ffc64716551b8637087fea6470e742fe52f58686170497a46e58dca1ff435352ff8d9a2d6a953c2eb07011e9695387a525fd4c861e88448a557189431b84168f4b1e9435886e50c0e4aaa98fc80d0f494bfe248848f0b0e4bfa98ec5df0d6d4c6e0658fd4a633199c35a52a79016203c37286e10ffa1e9c9535317821604fa241c5d3254511fe23f809109050f5e1ea83d7006d11362e086a4888f113431484468d4b1a9497793158cc61764359452989de14a2989c46309d54c4697786aaa61f08040ff8516a61b13dc27d81e08fab1b943ea8590a6171ab43d6c5910ffa20343ea46e38dc61eb2984c5c109564a3e98386a50ffa1b943d2880b251d4c1e1a285df0c0e182c358930587821232981c8010f4d4c061a58347006d0f061e087a6a5db4bb440852ff8c221ac297ec4f909f600da97dc6650d611dfe3f1877ea5f317ec8cac7ff10021f7a3eec1fd03ee465239cd2650fb908c62dc82310bf61ce440687dca5ef0f2c253848ca5eb203c37087a710161b943fe84ab0d4a182c24652f38ba61aca978c399049617f2977d2df10154bb63fa87c28463082412582308faf1f5c2c852eb860214a23ccc7c50fc61e62974c25f05494b9e107825f05594b960ac8136a5c70f2421252e18f4a4b7e40687fc8e771f8c39d52dd81ae0354015808902714b6e0ef85ed03c54b660818126a5af01640ef85ed0eed4b56339869ea5a70a8403b875b25a31f6c37652cf84ca18e4087828ea59b0b1418641bd808e07fc0de52cb8e064b263fd871882130f6424e41078212041c31c52c7826e19fc09c52618cfa4982961c32d077d10ce3158637088910ae21584330c7145ce9619173063245e2962d2c5227607f48a452c583f207ec8ab5185a58a46141939178a58b0ca4192917ea5870c6c1929170a56714c419892b2a58313dc29985ae837b066c0de52bb80b64aea95fd15b063a459295cd2b922de0c7c8bf5167a2ce0c6418b9168a2cf45c418f9166a57b386c18c8e1ca5770b2c18552b9864e0c8c8b452b7a4be0c44195832d07014ace02c92b2a56b0d242d752b383c600d418752b1865a0f0a957c4df0c060f12956c05b06620252391c7fb0e451dde0ff80590336078a3b0c7f90eed1c4e1d7809483230ab40c8876110021c4a955c7fd0d594aa63af87670dca1b8c3fe87ad254f123c248860b254b160435652a38cce0afc35c52a1a5421ab43fe86e50ebe1f94152858d0c354a862bf85830c360a9494fc7e90fea1d8a94ec67108e2111294dc80d0ebd074613181d105194a6612f8667055a4a5e93f86b287831b8440743bb877602341e0527589da19342df9274a52b13d428a52938cfe18e2948c6a306921282947c5df068a1ac4308848ca51b057c156528b89ea0bac28e52898c924a1e2e186a6a50b1ad435b861325071624152527ba4f61b943fe92730ec21b84940c80f0d6a1adc303857d0d4d49ce153860d24e549fe407927d90021d8293dc75f101649e615386130d6949de12e82a4a4eb06c428252738552160c3535271866e15e2937c7a50f4e1b9437087fd101e1a942be86b08faf20043eb526d8c7a1704353526b879612a42465269858a0cac328865305e1499e0af82a8a4cb203440552638dc62052930c4f70bda077429e525f85960c4a2b9c6790d8115c62b880930ae5) (ReplayFast.packedGroup 6 0x8dc106821101d21fea581cb8b17020f24332863b0ca22c0c5d084ed28062d929cbc5bb26bb507435843f5a72e2e8216ec3490b960bac9f384dd070104b627e863d0a3e2394474845307921a243468425084e0c749ae81fd05fe04b42ad87cb0f4e1c0c39586e9018e0b745b78341073e0e5216ec4fd06a60b741fa93fd0231508e0ae934316c950862288688a83f0f4c209541da5de1a9aa0dc5ed0a6950660cf81ba8b9b17342d7541784ba1e6aa0ac2c506154cfe25b83d327ce4f3c175833d090e056c20d479ba67e1a9a30dc79b0c35504e2f586750a7a14d4a08c2010af5503e1e88412819f085c0678244a81b042c96353f38caa4fcaa05c2db0ed601daa04c63f0a011156180866911ca23a422983c908aa10945c88797099220449df8baea80f1f9434494058f7e1fbaa01c2b904ba1acc3f3880ea803029c06853ff8dc21fc29fed28914a91f1e1a283cd0f821f1c98193530f3612541cb81870851115618085db068a0f3433484ef0c8e49ac3d587a90f061f143cb87e9072e0e443f28529084a032c063832703e2066422a86e90e6607229fdc245048e08540f153f98e861ba29fbd3c709214fd605380d6a7e7164c94a53cf8b964f3a9f8c2eb0986104a9f7c6e90e8609529f6c5c30d594fae15c8b64a7d307f40f78784a7cf0f4c25b82eb08254a9698186e125494f96098870b0db94f8e32a9294a77b129425993bd0d594f861548b64a7bf0d14984926b16de2e049eec4bd05d60f44231865508254a9e2e592a6a7b7029c06953d9900e1ab29ebc4b727ab0f4c24d53d38b821ab29e8c5cb0caa4f3e1759294a79b4b8435453cb8c7a4f262e084ab27824f1e97086aca78b03c406a53c38862121a9e0c3cd09560d0c24653bb8966126a9d5c1f925a54e1e1e59367868a123299ad33d24ed4bde0858136a5cf18f435352dd8dd21d0c12b52b7898e0f6424d52af841e0ab2954c79708494a66162830e901b1f5c3e0480182a24b4a3fdc12b025a1b6436e47f988a61a223fac34325ed1f0e01d87c28fe7082c95447ed80aa4eea3ccc4ef0f3108c612582308fd703ac9b347e58cd24cd23f1c339255d1f8602d92b68fb70acc94c478589de1e123e9c6a327551f462779386883b00fc20e47cf80ae4b723e6c2af25cd149e27785268a0313b42804119807a0462291c4ef0a4506d601f81b4836f00fc0db41b3807e06ca16ec04105b90b6e02082da85bf010416f40b9807602e205dc03b017502d601d80b4816f00ec05b40bd807602f2098c04f0261047601e811c819b013406641cb80a2072a0e6c0510399072602881c8823f00f408f42e180820b820dcc03f0371073e02881ce823700f408d430580a60c12183c053060d0c0e02983028a4b13bc29247b990021ee2377c80d0ddd1efe40687be8f2720343c9474d901a1d3200dc7db00351dce3ed87728e631f6c39847278fb61c9a37cc7db0df11ed63ed87ce8e831f6c3a047798fb61de236dc7ed0db51dc63f687cc8edb1fb43b8472f8fda1cba386c7ed0e191c163f687048e971db43a547378eda1cda3cdc7b50f351c563da87148b231f8c2c847bb8fc61f823d9c7f50fe51d1e3fa87468f231fd43c847758fea1eea3b5c76b0ee91ec63b587d28f1b1dac3c6477b8ed61dea3d3c7b30fa11d0e3d987428e671ecc39947298f661ca23b7c7fb0f611cae3fd876e8db31fe436c46f18ff21caa30dc7eb0c351bbe3f2861a80ef1bc403b46e98dde01da373c6e900ed1b76373807680371b7400d46df8dbe006a36dc6db00350aa615c815f054e1864154858f0c261624359880f10021e9c24a450389da140a282c4ed0a094ece02d93b2a76301549d852e580ae4b923c0c4f70f014e4e2e49392a6b3016c9ac52c780ae4b1a96bc1ff25ad4b6e02c92daa61f13d498752d9808a4b62966c05b25994c5e02b9316a77f177c97d41098d460422959c2012565077e02c81de83c301640f041e380b2078a0f3c05903cd0c3e02d830e8627016c189430d80b60c32185c05b06150c4602d8310a4bf016c92f46c18d421b022b9c6a10ae5079602c81e4893f1a8c24f449d8d461272251c6a30945126e351849a89431a8c25041a789f6069a167c4f9059d035e02a80d68a7b13dc29e413980ae04e209dc057027504fe02b813e827b015c09e40d580aa0352068c05501a1034e02a80d28187010c0614127808a049a09bc057026d145e27a85168a3713d428d453b89ee14ea29cc4f70a7114de27b85368a6b13dc29a41bb808e06ea0e1c047038506fe02381be8383011c0e042ef80920bba176c04905d90bce02482f285e3012417842f580920bd228cc4f50a31147627a851ca76b01549da532f8d464cba9d3c047274d14562e38514a66f1a8c99b530d80b24c32934c04924d14aa60af92a924cd4ef62e08b6e8db31b6400d50f7a1ee45240be8fbca777034405493b9815616ba9dbc639022a498a1eec3db07ba00da931c5a724c54e0e0a780412705498e2d280b125f91e162ec85248d73177c1ca86b924c61e129dac0f127614ece165830ca76302ac06952df89ee077496f53af8b7e06c410e53ad80b6111a9d5c65307a618e29d4d12d202a09ac8aa53a780fa009c0df5047a0963d941c79046a74349943db466b89de177433593a0a74b19149d1c20f273d4c2e1a0930aa73f0adc9cf53a1838e)) (q (ReplayFast.packedGroup 6 0x52c47ca830d0a5652b6a5685aea96301bc03a822b013252c40e454ab858a52caa54c32922ca0c848ac831b22b60b1418a82ef0a22449427e832522ba01d418694ab0a3e14c407991331e4a44f40cb822b295152de07d811aa953086c0e594a9036952d60378075045602640e594b181721cb69b7872ca93b0c6c8ad831506424564162916324d3110c185470f862a52748af832522ba02241949165293652748af832122b20c6c8ad832522ba0ca48b28089011e0c5438794b124d20b1418583d1082e0dc4a59d4ab05dd49a6162850d24d20bbc1d9857aa963049438754ab861a15841df470fa93a457c19091590636456c162832522ba0ca48b2807300de01d418a82ed05e20d4c1ba84fd0a220c2c1868f25224a107c28f85312266065ca55900b02ae41a48a5827d039a1cb4399936f0e1e04c400780b6a95752748af831b22b60ca48b2831506424564162830d0a6244cc0cb832522ba0dc48b083ed295652be135914aa95b02a406954ab80e601d40db94a7023d52a63788720a94f1ca438454a580e601ac031870b0db204c40cb827503c644caa51c2c52532158c178549da93a022418a94a122ba528c8ac8323062e45948ad8311294a11e4a4d54a5a94a0224a5384e90785529e1d9856708fd529604494a4a9475274a50915d01120c54a5194a589d20ef2a51d4a3006a0564834815b201603e48a5808f00e60b94a5286f70e0a046413581bf22495296a4e94a122ba0dd479294a306a600bc044806f016e02640698f94a9470c54a4e9415257e52848ae815920d2056c80580f9229601cc037807529460d4c1ba8f25294a0bc427e8511224a09ac08c87070df21c9c05b8011036d5296a4e94a122ba0c54a0a92bf011e0bac23e86030af5528e04483bd08f20bb2a50c31506320c7c8ad941522b15276a4e915908d2107c0ac906902b6402c07c914b00e601d418a94a122ba0c64193915b22ca0b1496682f10a6213f42889133224a09f40cb826b026206dc394870ea94311bc04483150786180ca4b92bea93f06ec28b549d88de022418a8323063e45948ae949b8c060f0aa4cc31506320c948ad915f058a0c2ca4bc43122c5525604f80ef01a5524e31a862705215246359948fa4fe0a9297cd2f90d594cc60249330a91b144417a548b813e030aa44cc75095232caa43c3d9089152163d9868aa90715f4359548184be4a82a3fd3850a0151f606f80dd228151ee07580e11f21073e0f681cea8f30c9476d43ab83d60eaaa3bcecd1cca148477054758976134a2afc6e90f4e157aa39c5c30c8e1a9a1eec3dd089151c6331931525da1f4294cc32b253151be3d98810a8db065c0d9546b8c8a1a92a34c4c3082d519e17b8428a8cb17843595463830e3e52a30c74704e1517e0fb932ca8bb0f24a1353ed8c8e4fb2a2dc6f90e0d516632d86b4a8af077414a54558b821aaaa29c10b0271514612d8282a4f308249f55267841e499a40ac7af0dc64d4440a9278a89f06c43268502a89b0afc98c544b85821ad293cc2b924f1512616085e10d6d511e32e87e8a88b098c0f0544382be0aaaa20c1b104dd29c62e08a70a87f16ec2e18aa0a87b0f2c247543b85b21412a1cc5eb0a7950de1e08490a86b1ab497786b4a867162c24654318c924fb2a17c09f006d50b62f786c0a857199c3308ce8a853177c9515427825e109e2298426a84b17049e3542382ae04da538c5c314e1500e1588bfaa7fb082c9a753eb8196178c11a53e182f605fc85653df8dde1ff29e7c093011e12229ddc3450196178c1ca511b84be0a9a5d6c15902792e462c286b08ff7105c20a865505dd063e1e88416825b2e6c3698bad0d9a2ebc32d812d031e1fec5cd86cd175e4fac5c88b9b0d9a2ebc3698bad0cb61ad4407927d27c12e2e33b86c096ef191c354418f9702063c5c58b9b0d9a2ebc0968b77095a2dbc1a49423093d2dde09686cd175e2ddc0969187246e05fc0c1911b262e43325bbc64707b21c545bb8b6f0b8212b435687fd24ca4fac98e4ba789d22e9c865d0cb03023faa5d3c4e923052e2e0c784b51735239638186e688ab0224244418f9702063c5c843f58b960bc20c7c4a911ca4e1c5bb412d87ea2e6c3698bad098e2e2c2648baf16ee4efc40786e110261f1433284df0c7a04b422a818f0caa2e9c5d083010a861f4222ac6a70b824eea096c3f517361b4c5d684c7171613245d78b77277e203c37088110f661e5c3c888130f0619942ef8b8108aa2e9c096939917414ef6105825d05554eee5b785bb27ce2e829b2c34909761282937c20b05552d960d1826684d31e443d987e907e609a434643aba6ca0eaa1facb9117361b345d78b7709b21b4c5d685df0cb61ac440786e1260618f49ef83f49607196c31e8236958b16ec32286ac91d302a406b48e58c8e4f323fdc3d316ee1c542ef8b6f0d62203c370926c84230f2c108471586924eea17fc563279d0b2616482ec85f314fc29a4237a4de12342c0858726921ab2108c64709524a94937848d101e161c358420d8a7e0bdc29a418f8c762e6c2638b8b277e203c370818f0caa0fd20c7c63b17362e2c9df880f0dc24ef440a871510221ecc3cb88130e761994311861d0bbe23944748b8107922c0c5d684530d121a3421284270a7e07f417b82ff05f214d429d85a10bda07142508ac502ba0b040658239031e) (ReplayFast.packedGroup 6 0xe1a03ac6010bfe16ba036c07500e201b43cf845a8e231dec38852f985860b6a95fc053009e43028b0c5eb0d811dae16d876b0df9456e2bc808f090d44ce044848686f30de41e24f9581e60f0a188c3310621384e1a493d68fc7187431484168e5b164c2d083868e4f1504653470f8126022c1e145698b6a4be21bdc31d0dd50db633e85ed03ba14da169c36d06f616ba149c05902ae040c04a81d3026d0a2e149862b051502e61fe84090c71004689e80b922b60c648ae80111e4a0c5c8ac837501e60b4ca4e915f0fc6458a296c37501e606e601780c2817306e418a80b922ba0c7c966915881731c3ca4e915f062a14b405c80111e4a0b4ca4e869d22bd06e629680111e4a0b4c021949d22be1c3c18a81b9090a528c2b49159255a0c7c079915c8a5b52748af852d22ba525ca50469781de522a296c0111e4a0b4c079949d22be0c542968463293514b60088f2505a61c3c02180f3255a52748af8315062215a4274848685a752748af831522ca4afc193832322ba4564079837500df0b14176941508c60ef2008c3150022459495f832305a64562008c06f00224494023949d22be1c3c18a82030d2e4564a46852d00520b14a5980948d2f01bca4e915f0d3a0c5c8ad949d22be1c3c18a81b9090914b628882f08773044431c406f80de0ee2216c0f902350ee695f91650646456418a82d3a82a06e6a4e949722bd01be0089125040601bc32a81c280df00448928203293a457c38783151c22384c037915b06320c5c8ae915907fa14440dc86970af615dc33d848707660ee41778029266101bea4e915f062a01bc2968437062101be0089125040652748af8e111c2601bc8ac83fd0a2206e631c819f037d01be008912504061c3c02392ad063e45740788f95037602640089125293a457c0378075062a38447098035032a066c0cf91330c7208ac1fd842d22c20c3c1b0851f016e1cb40e5416b8a1e06fa00cc5110af50046a4c9159062e456c0dc821b003200448058727040244cc0cb949d22be1c3c037806b00c601d418a816b080e45841b080bd0dee1c9439781b505a6048c0b490d701361b6c0809069087204ec13a81cd0a3e0c420b5d49922b20044805821b00de05aca4c91590372086c00c801120161c9c1009133032e1c3c035806300ea1bdc3798725036a0b4c09380f7020a1b6404d90d682d702d405e809b06c2435c0b59160a93306e410d80190022402c39382012266065ca4e915f0e1e102ca4c8033024d52660378075062a531a393c045293a457c3878315255a02548ad8059062e44cc8ac819708161c9a008c21b00e601bca4c8011002a02d437b8705295e0462a4cc21b295e1ca6039806f00ea06cc39487090df6046400780b48e4f01bc03a831500aa00a47ca82f1013213f4a60441d80e601bc0088015295106e610d949d22be01cc0378075062a459495f832322b20b140dc83e30816402c20e86f7016a02f4007801106a6046c177870709fa1c9c0da441da93a457c19191590816402c1f180732971094e13a81cc83734afc8b2832322b20b14193915d035252748af870f062a0bc417685cb0a2e194405cc4e90911006610d81a9293a457c38783150032459495f8327064645748ac82c501720bc417685cb076a145c3288488817303c47ca8099293a457c18a840b2956402c07c90690872505200cc019201652648ac831f22ba03c47ca80990116086c03781b905aa02e437b86fb0de61c943a194bb002a52bc20e41b98032402ca4c9159063e45740788f95043601d412994af0371094e04c806f297d0066a4c9159063e45740788f950132086c03794bf011652648ac831f22ba03c47ca8019002a03dc18b915b043652748af870f00ea0c540da84fd05aa049c129851f0a6252d48994253811615dc23383108033026418b915b043652748af806f00ea0c5405a86f70df61bcc3928743297606d40ca8019032e44cc29881e10446094ca5285f30622119c2bc54a58e1e0c5409392d9006641a4187841f294952ee18b915b00de01ac0318075062a13f416986d9032a065c899853103c215d411185f304a5526610d806f00ea0c54a4c800f002202647ca80f122ba0c648ad82c52976531e17882ed09fa0d4c0da87250dee02f2a5dd49d22be01cc03783e30816100c805916102360d7c38386f90179526610d949d22be01cc037949907c6102c80580b50dee52e638294af023d5266a4c949d22be1c3c18a82f105ea0b14a59d15b063245741da94b2a933086c27e94c7297652e41da949922b952ee10d84fd298e0c5417682c522b652ec18c8f9501e24572a64c2870c71531e037807529560054a6054c5836a530e39486faa97713f410d806f00ea52eca60c1b5297f1c94a5ec6f7016952ee05980c501ea086ca4e915f002a52ac27494b9a93a457c387831529671a7424454aba93a457c039806f07c6102c80594a9816a516c08d549d864a4574a4e80f11f2a52a4192915d293a03cc79280f11f2a44f4045832122b20c6c8ad82c50652459418a8e111c260d4c1b48373061a147c29585310b5e44cca5594b5032a065c89294b18a2206faa55c21b224a14440ce81bea93b5274834832122b20c6c8ad82c500b60c948ae832922ca1c3c18a8e111c264cc41008203226644948a5913d032e09f4a55835306ea0da41b98f250436))) (q (q (ReplayFast.packedGroup 6 0x1acc409873b0f0608e42c78396ac3f0cf4244561d8bd64584221853ca66749840ee9332ac3717b429c41b983720bbaae5c2ed2b960bc2ae0c6550a35104619b95c0880310042088638ac3319ec29d5617809e052437556158ca2145ab09c217047a4ee2b08c059006e076c09b560f81e24f6ab06c46d088d523619b948cac1707f4b04c1550dd5581e0aa868708c11ca6020876d0dd6003416d441d883a1ca2b02c26b023d1bd637a8192ac0717cc1df5413a82615c2b00c51129b157fe1b9850905e957f6338844eabf7180c34e857a877303cc1dc55f9815e02b42d755f7806a06faafac0f1077957ce2e485ae86c717041a184ab06c55436a8682daa2670d041b145a3865a0c32123c08d226508fe12385a3047d57c627785d10fa957be2b1836cabdb2bd45cf926119a50fd61fa8386abd720143de8504abd313e427a82f0a96b16cca5a55e7821e514c25055e587b2133424d55e38c4a0a3aaf0c66908a6501a92bc5b5295d494631e935c9fd73fac92b838f24a1577e2f28534abbb0c042a18798885b050c21655dba58e043c31c55d98f42117aaebc0eb29d557569b795aeaba7171c28b43b986ea030a089c113077157461af95cf8132573a945c5cb2515573e06d80b6ab9b048c24455cb8b96145aae4c05329d5571e2f983ba8d2b1a6c34a94a2ab8b026cad855c381e2034a388c1310e220c1aae0c5110aed14be29781e2aa1b543422d55bf8a62078aadec33705e156ee198830eab730cc418555b7858a0cac17655b586ea0ef2ad9c335090156c6073835d016d56be04d80b686070c6418155ad897256ae1e984a0ab53528c09c55a78e32064aad2c1030271568e1e9849c86f7014c1bd55a1833e099aa4cd499023d567e1b080b6ab3b0b1c177559b867210c4185559980a60b0ca055597829652daacac0a3014a16baac9c4352b111c3607c870d026209d41335591807a064c38c871b0e061bac004811aab1f1444177558d83fe5422376c03d0dd9562e01e814f064a1bb2ac4c15928a54dde1e8844e878b0ce427483c4a5934b249bb546d8176530ca36558781f609ac08c5585811e02442988578ab070cc429893b280330cdc00c558182b210d409c557f8dd255f63ae829e887f014418e85210dd21ccc0e6410f887e043c09c557b82164b92abcc1f504f60a7a3bcc3d108ce194c20c40058ef24cb40028302aaef0f0c1de95758b920e22a0ac32b282955ce0f0802d01a155c60208321265955be2108dd0aadb029c97e549380ae0164a494d5781ba355aab5c5f71c3955a66b89567829e388a63dc54718f555761ae80e70179321627b955d190a0b6461e95658a8230e2aaec54f0a8630dc16c8c82969b13d427b8b49169a151c5a5555baab63b2418f8edaa71355749c48e50aac7054c0a58d90aac31c1c08d555581de5552aafc0e31943026c05a472789ea13dc655872719415526aa48b52aabb07dc0f88e32aab70c9c1918eb8a6d7065c9b555598dce1c0c08f5557881e0df41794c9f993a32842a38c9eaaab027c0685553aaa63a2c0f68e6aaaa707ec0f88e54aa5f0cbca97555181f64e0aaa7ced7194b17dc7414c9d89ea13dc64e8ca70a9e3292aa6cd8307de3a8a642c4f509ee322463fcc7f0a823212aa5cc151822150c60755498a822d5aaa3c0db2659551674e86871db9550e6f28ddb04d635b2aa0c4ff1c2d54fe18e87c2aa7b014c0278dbcaa77189c31984f709f20c34225553989ea13eca9bc203037d54d670b83ef1c4554ce27a84f908060bc2a98c7a70dd154be27b84f908620c3aa96c3712a570ccc177551b808a546aa94c5412a4f39446cd826b1d41549689983c286f303cc1bc5523a7f20942a90c0f30779547e7078e0104d635c2a8eced11dbe10846e5551b820a028497e551989ea13dc048808f0ae9545e0b18161006d54562e9865b0d654c9e1989326aa274b4422d55118b26166c122532784024c9a500c68709fe2802a87c2c505e154363b987a0aa17528c09b54c9a58e532409b52d982ae4b62a84c19b0375541e28e8203252952fe31f94beaa0b0d24259849eaa070f3424a55018cce1aca9a3d3470fdd53fe1a4849aa9fb10641be8416a9f71fbc34647e589de1f92a7cd2e1092553de35692e126cd53d635693ff0d114f6637185b527b153ce291868905ee114422254f1899a1b02a03c5d509de151ca0347bf8f7e1ff2a77c8050f7617e2a76c3d9088953ae3759378a9d3153c34454e790221ecc344528b8caa4a2aa72c4c70211538e2638714a9c3039412880b526de1cf2a6fc689280a148a941d2830d650fa63a387b30fd209c41f4868ca9bb19ec29a54dba8de1acaa6cc2030385535e12d86eea9ab0cdc17754d386024efc4098783072153460af848ea99f082c15254cd8a7e4f42a65c19b03bd531e1a4834d05dd49ee0ae927aa983131c2225485a90a2042a5dd4bb0d1552fe2a78500a9771ee43f854b98b960e041c4929501e615bc2b68094a96b150428054b38c521a7aa57c6490d4d52ae1ec9364a95329fc2548a8ea94b09ac0d954a3821e043431c548b842a07642f682408717522c36e4383871616641c154a18232527614f94998eba1c22a4bc0e30076052c08f87070df24cb400380b6a9171bc40e4822301a14f5e284837305dd14ae295830c8f3f038c01d804f01f21bb22ffc59b0b5a) (ReplayFast.packedGroup 6 0x1aa440287fd0f7a4c7cb8b8cb5297e32c2b90c6cb03ba0714320971909525c5c37188070d5a170c2da8a9aae2f5c5cb755719951e5c6459b971f8f7e4a22a1fc641287e1a9cb8dc8050ffa1cec98f971aae3b5c74b56926715dd5c769338af0ae375bacb8b8a8f196a313c57393eb84160ad412593eaae3332d4b568cb2a4cf0ad4933571782be5b0ab88d71116295c5625692a0ae2712b49e9569384c65a4a98cc81126315c465a1839d16395c3e33b8638ae1b082c9a7535fa67a4d7ab85d6f117d15c2624d817109455c1e1ec84cd09455c161ce8c48ae0717bca78c67729e1205689e909103023eca247c15f102a123ab80d33b084a2f9c17b9260ad3f4cdcb4f84a08f0319f43c053678ba616d49ba43c187824d9ab7fc5d324a1589eb139276adfb05b41c356fb97ba2fb4b7cc65b04215bde19a8488adeb0bdcb7256f3869212ecaf256f197aa2f14af08be6addf0fa440156df965e2c745a083c908a6197cb6f56ed95ce4e4456c56eb97ba4e445e256e9869212ec9b293372d3f0f7c1f0969f0b5d0bd619982f4adcf1f14b5645ff8bfe0912b46d61f067a5a32a6bc66129ad5b962f58534adc70124023851c888b19dc22256e180f200da3d7c3c90f5d5b7e1808424adbb0f2421356db86920e1ab6cc8030f665982b6bc68907d61402b6ac56106d9511e2779446ada71aa43a5c74b10110ebe1c383af07115b462d28638ad6f097c32396b6ad9f191cb66c3c924255ade1e496b6ad970e6427556c988da19c4a4356c78a822fc2b21c2632c86075c0ce85a104815b16021804502f15b0e254943cacaf12a4b2b56c182720a3ab5fc6512c9552ce31194b2aa9b0c9c3754eadaa9a3ab2b5ecaa50a822aa2b5dc66f0a695ae62e59614ad6f19b495056b58d120f9ca5f56b380b2016c29e56778ba259daa40c66129015ac604981e0ad5f198412d83e8ad5b17442a3865d0a495aae33b94ecad53172c94a43f7807a01041fb56a78a8e197434556a58b961462b51c5d50bf5484e2779212ad43098cb21538d806600d49c6569f842e085401b5133873a44ca8c0c3ef23015a762df8500ad370f6431c5699898e53b2b4bc5db0fa95a5601a82e52c955a4e13280368ff319043fc56918cfa14eab30c6412cc15a3e2ea968a8ff3197c3fc568d811e15eab45c39d0bf159ce2c587e8a42719a43f450398bd619d429b47af88a60fca156c7a90f5e1fa49a8858d05590fa632083e8894f129cb3947c786021f1c3f25033a42640cc81c40af815e044c2d7821702c95a268b08570ad0f17bc2b95685838a14dab41c3570bf9109e32f8426875f0ebc178568180660592b3fc11302c94ad62e492b4acfb0d041b3567b8b8a16421a8c2c706a1484e81c83ed07e2484ab15d62b22a940ce81983eb206d58aeb1590a2acf305ec84e53238baa4c8aa02c1c7280959de2a385faaceb1214275567387960d0c249474d85061d343f756718b2616841c0566f866a0bc2b36c5d70bf559ae2b1866f0a6d59a616382ecaccf01dcb32c78d0751598e25a94e4acc3197c229868cacbf14fc0d48516acbb056c093565b8a9e4852b2cc05b061200daa2bc1590271488633e9456a42b151c66f5039a44240e41f79214acaf0f2c249565588664b94227565383ae08fab28d5070af24a52a4fd64b01260cdca4f564fa61e0782a02c65d0ba2151c29294050d1559362dc821ea4e34c3c28b92710a39578632095e0ac971474a8381baa60b4bec1e69304ac930774146564783ba19f414656458a7e17eab21c21503ae069a9acc36d24c20cc49ac92bb0941140e2dd86450a05590625a849fac76545c24e849f07c258fe1a78036ac7b076c0d3563b87be0d3424d471389ee263c97e43b5876a1c4a9a7c6a7267a4d3a99cc5ed267158969ba935b8ffa1624b12458782be1adc35a85890b0e18449ad5639a4c256e41b65637a5124bbca2456358c9a153cb1854e387b2538a9fbc34309564fdab19c20904964a249d787378e6e20229bad41d0d650ede1db9374a66b4cd4a5754cf84ba533a63dc54f18f558c614b86610d151c360a1870cab23052cac854b98ca252e29f8c65527e102be2d480aeaa0316d4a80550d86425432abec1f52af9566618b9598a8db07aca36443f83e210fa002c053000952860a694a0a80f19a4a0354278cda509a5d3c4e1174d4a5e3339296ac170ca4b055579828a55e2928c65b24a11e7e0a2879ea9a7177ca69515b867a456a037c33300dd5176336945c8527011414942dd897a0b7299fc655267d08c62eb8230ac3b19dcb0e56078652581ab02c14d2c0957ee19e95faab0f0534ac3562f8296046aa52c1f529494a9625492a48823080c20854b1840652c2affc33b2bfd4f5e19d93d682d7080c0b555a582ae569200cc2030031563e19b958eab7f0804adf54bf8b6652fa295c3310a551f962ed87e4a4d30cb4934547d81c251f2a3dc0ed28f54fa633193e894e316d453842ff8ca20bfaa1fc5b5287d4f9e32a93e68f0b198c3c247d18cc61f42a65c1ff2995543e195950eaa670cd4a9951618cea4582b16c32d27654b5e0cd92d6a59b0cac966529785664a5c97440af822602bc0b2562b83023f1aa80d41d2a0158a60e2828cac4f4d4440486a8ac4b4a6c1525623869212ec24f54918b8629fa2bec57d0b065242b10c67d0a7908e606585e30582)) (q (ReplayFast.packedGroup 6 0xe5a226c6830c361b5cb5596fb089a179427b97190cc2190454f87cd27a61ff493286b30bbe29da3edc683253e186c36b96ab2df61134b8c84ad0fb61a0c1f1847f0cc2190454f8a870792114c75587e910224d523edc5e509ee1f361ec86a3153e29ac53b9365256a177c0ae82070fb5113632086612e325b3c2268c95072f2a7c54383c9072d113632097192d9e0f6454f8a99089a1f32b67d7190c8212b4b678a9f15321f345439315078e484c40856cf87b21f363518a9f109a212454c8a6b0bb24c549b2880f02ba058c0b0927d0fb61f3497e8207145617a495a461badf65aac36597192e2e190454d85b50d5a201440187c52d9e2a648b084cd0c355b3e2a396cf0cd62a1cb818a2aae2f1294b60861b8d060f8c23f861b150d5beeb8b96ab815e097cb7d41ab900a200c3e287b32d562e648b085eb0cea13340d58b86ad5702bc32085470ba21fe42918689170e0bdc22884cd2d55325634183e308fe13bc755845319295c5e057971914a55bee12e8afea53f5c5c94f971d2e365bec33083cb0c8212a4950571bae365c7612f96faa53f5c5c33086410d965bacb8e929f28670f2c3208be9095216d435688030ffa1fa498f9432ae43114c755571dadd65c6e5ee9719151d5ad6320854f2d695c661059473267a0a92b75c64104be2f745f484a90b6a5bac3565717815e2e3c5b097172df22e7ab8bc4a9015e1904a68c6cb173616d435687fd263e0f2ca68567b868259ea94fc2b104be0f2c0af82ad092a4a362c7858b253e4a321cbc7e70fd2203c40183968c37097c22983c90cc2190415894271d56186a156c2b104be057c156570b8cb61f62b80c5d325f55bd615a9276ade3097413956ed8572533ab6fc5ad04891ede94d87b6ad8353c42d095e4ad2f178c1a087d4ac9b4d7c9f652a9a5522042a41c4bb29fd48d60eb828c95c718dcb49834d09450e5ea4186ac815f0e5c571865b0c8259341e48453015e0ae41608b0b1596297494488030ffa1e5c9329700815f114c34183e315c611fc05784d7246959365ea8c49165d58fe17282ceac4b58ecb1f849aabdb058c1a784a2a88f075c120543f978a4d262ef86b095c7511c1cb865b15c61904a1f8bc52e26177c9a45447a88e2b8c1cb86410572196ca1f949f8b8250d2a23cae3072e1904256943f8cb650fc6248bc50bbe1ac440786e125122972a1fc3d916162c5415c927b26c90e5e0578bed015e0e5c64d868307c611fca2343978c8250fc0578b470d5220143c187bd0ffa2b8c54f929b04ba0f6413a820b0b86533c15582b502ba062c57a936518b630b41a0949f19a657b41b682f70a7e0e5ca2785d5199a5b5466b549f89de5a5aa1fc0af0d060f8ca1f847f1936511e5a3825d293e200ca23549f8cbe114c1e486410f66484c3f487f919a63aac29f82b506da2bd2a1fc0af095a30b4a1f8ae307b24d940ae8b4704ba0aac9a88809288f4a2454f543f84162a7a9cfc543289d333e2ec8528992f082c2e1939e95c702bcb7d8641192e12a45714c9799722cdc32d8c49857209742be9625295d2b8e0af93cd2d85159604796c0884f153c6644233869257920d5c65f08a60f243cb87b3084a08343fc40af815e4f7c33c86cb04ea31242b297170b6a2b8c4878a5d16162f145658bd504124a242ea824b01960f24229865f100a200c39a873b0f761e5c3d9964d043a08cc2fe85fb084e1094b3080e70356051c21f4ae3992e200c3cb87b315c60f24229865f0ff2109429f96f495c72cbc6588ae298931b2c2b297170b6a5bc464b880510061ff43e287bb0f2e1a0c1f1847f0c823124b6f83c908a6197c12e87e9288e3aac15a8aee8acb19e436586830bde15940ee964906da4984312826304ca0cc4a0a82410b36592c2bd828b011e04e22b2d70b0d060f8c23f86410aca16d464b880510061ff43e287bb0f2e5b7c12e8c490792114c32f84270fd23aac0c18e20992f52bca398a3a989331245438c950baa082c32e85472be217e41c685228acb2a6c5a18c97199e51cc12e8564a7bf0f6426694f10b425c22283cbe70a8e15a21f9c25d27be52ba134c5b30b2102be13a86cb015e50fc32097170b6a141c1e584a9254a1ab43f888030ffa1e4498f848d287a162ca4f84530cbe1fe4b3083f304d2156407d94a0a93f057c5ea543f815e1344b434565ad9e200a118d29b288502be05782310d9619e42b2961d0515159632097170b6a141c1e584a90d5a200c3fe931f051a5bb412c944717ce4a6c10782b50549141e5ee8ae719622cda118c6cb015e071402c864107c65c64a1f81d503b608c428385cb25925c6a283c2870c6e189436580af038a5c640ed8679287e563402c86410d060f8ca4f85170a62112c244808907865c6c31296e304ca12949649301070e5a5405f9692846345842f584f70cf21a841f1828f026604d422195db0a6a14fc28385650a1a08c404a971d2e375c5c2da971aae3b129496480c126020e22b8dd71b0d5950fe365943eadd71ff498f96ea84632124488887f056a08c44f357198c825c6425497170b6a1ab440287fd0f8a4a6cb56971d17cd5c5e54d8be916862bc42e18cb1856a4cd2057d7210d061b2c2f786790d420f8c146828b0c4a18d413192d92c3a090411f859b0b5a085ca4a80af01a605e4046808b01e21294262857903760e1428b82d10c82) (q (ReplayFast.packedGroup 6 0x33462dd946a99331a8cb4d457d8afa4ba49ad86a6973b5c0c64c82b1173a1b2c66a8c59068217541ce839105ee0c049308cd0aef35c0c64c83c707be484c668963905622e72bacc53d2eb214daaeecf9b031a41c236dc5db2bb9017e38286db00be0462bbbc5430fc95dd61e6815f0929537e32f83010bb6537ab45c5d52d155dc6bb88380aee716eca7b54f38cba53ca259c5c907660d242598380aee305dc1c2576f8ba258a2bb6cbaf07ca2feabb5c4b5256d4ffe9ff92e6aed30ae49ba576789522b12a6fc54329bd5a2e2a7968aaecb0884072821cadaf13a48be54e98b76196c2a1933b1026204440787bd0f661b84b6b8ac48473071411c54c1977a538c5eb546f8c461874a60532b82a2064c995829ea5df196cb85946f29d148de91b81851fd908e617b8238a50b0ae494246b7a5de1adaa24c8132891098607d8261255d4d2e2ef83410b221d94409934aaec7057494857618cca0842bafc66707815d762e986b6a9ef0f2c25494f6aeb715043f247c78cd21f1a253c15f094d16263338588ac5320143e2865d0c4a1874b148524aeb30cc4101857a894f129c97096e4ac93189430e9648a6bf4d7ca3943f9807a01041fc5757a7fe5b92baac43508fd5d4e32e85b50a8e53d23dfc5b52d5a1efc356573b868a5ceaba8c2b9057e2d9aa42c65b290a5c2a641c5d50bae2b7263ecc7d1912150c6414c7f98f631faba7c5b526b95d36197830eae97177c9ae5749a7de07e40fd868aae8f57e4b3f5745a8b610b25f9c02b02712f9e5f98be6ae87042cb7fc0a702c92fde092841497eb1b2c26a4bf38daa2fcc2da86d317ea1b34b7f8bf6ae83107c26c573f8caa0bac1c1950707695cf625586aaae77177c982573987a612c424d57378cb61ac2b9ac53f289d5cce32a8516834b06941335731a8de4bea9b5c1eb26d55cbe09e81370ce2528ab96c2eb07055cae40293d2973350c40d88b9910055ca6281938515895c9e3dd8764ae4b03e4376571386861642154c2b905514e7e2df939ea877192ca1d56958b965a5299fd33f05bb195416e55018cca5402667c663199d5b963239712ad93131cb64563d84c658f2a27c5bf289d0e2e028838aadb3022c2bd56b782961bb2a85c4ad2d6d4ad619c83bc8e9b19d4b7243e5a69e5abc12f80af0daa0f943a696d92a151d36b57874d16b10f961f296af195a2cd42da92b4adb30a5cb6c92568e9b0ac4097874c96970244b92458d8a8e150c5a543e5815e1b342c683e4aa1729141589718a6ab170c9aa54818ac2146222ac08d08a90f961f286830dad0f9615883e529c612d4263810902ba542c320825f29015c9604483beaa171904b57825f187e0ac42e0879aa90316d43cd43e5815e1b341f244338d4219dc31c844f08660564a85534f8d9a02ba1f2c3e50b1b1b5405743e5ad5e52041f28cc50b6a19042c6934e87cb5abca4086410cc2097cb92972b07ca5ca440187b32e4d5cae32086ef0ffa5ca6a398a94ae4f1a3414b8b3cae4b5abca408cc50b6a190435687fd25364ff454a548189520f2c32082b129015c8e94d82aaa64716dc9915721a70a1ab2b8ec2c505dd5c6e2e985f8ae2f19549e882eb0a7e508420956fb8972568a23ac417083611d417754b1833652c216ec2dd1c255bae2d08388ac63190cb1856e7841616e42c854e98c7e53a21e0c3c12a015b3e168841a8b0f0ca437542a9855249fc2c356b5889219ec96656af8cc218f42c456ab8a8e1f92b42c5df163d54062ef86b28b13097c159857d0d4e162497454fb8bca14e298cc2bf2631537634485f908a25b2a93cc24b24f1535e05f834b070d0b962e5930105ca00da3a6c661052e096c3a654d18cf611223e8c5470fa1527e0ab813a85cb0b941c05451852e5142a2ec7b30c8213b4a2e52e98afa4dd22c4c7fd0b124a6c9745461841e509aa2ed6b50fd150ce2f694dca84f4cf41525355a7fa4cf699e86ac8e9b1d34b305319a8ba1e5c98c52b58c820a5ca57934f10061634b57529f8ba6540294bc5eb0cea5a125cdc4ad293d2e663a3826e8fdf596429e47af8c821eba335c5930cd51f362da86ac8cd71cb41c483330785141ea308802872f082c94b420d873a2f120d5c3410bf208341c840af815e19041cb866b03561f342838b8f09525342283c397056219aa0d5c0af0a0e1fbc1588b870cbe1b2c5cd8b99015e06aa3f7c507015e1fbc5c38b9f173232563fe9265277e2dd25ccd47314a51fbe28382b319360acc3f79473153d1fbe15988030f66598414b8b468a0f02bc32087cd2e0653c4b6086cb0b9e17ac252850717362b0c5cc85b50a8e1ab42b4880504525b9a283c2af15e22bbc2da86ad100a200c3e287b30a0d1f36057879385620ae45cf466b8f9a1b2c3e6866b17ba02bc5b086612dd650ca335c0af16c219043358bd50792509c3c987ef2cc20a5c585466bae0653c4b6086cb159617ac2528be917ce16d42a386ad0f7e19aa3edc2bf16c11f365f680af16c20afc1cb4507ad4e09e4b564397815e0e5c5b086610c821a0c1f1850708fe2f541e484531d562c2c14b94d729f5141e1cb929f0c822974283839717da29742e180af16c21984320861b978a177c9ba45078d965c0ca7896c117d22b2c2e785eb094a092c283444d86760ef21cbd29f0c365bec33096ab2e321f6c226868307c611fc3208a872e42) (ReplayFast.packedGroup 6 0xa7c36a8a9eaf5b05d420957959c7e3a341358d82ae43189c31086030d3d55060fc80e904ad1d5e14f86d10ead54a672c85211d294e061ba82eea53b13dc27c8439061d1d5e14f84f50eae1b546664c5988165e7a508ca130a8628823abc29f0daa316427b854319a5129eaa08e00853f5e5413a84fb09f2524c94e93812a5228447508d9b029a5af4a938e5103ea0a7ca50875701ee03ec9b7870325fa37f408f95170142029c59e8b111a5a359425395cead7b13d427d81c094235e5427a84fb242a0704508521589ea13dcb904a11af2a4a7413a84f50c925e04a8f96bd0ffa4a6c5088bf1142b0974a67820b02fe0aaa508d2150d0613dc2a085510aa606c45088a151c7638dc0a880e925a554a627a84f7008e22fc502952914255e6e13594a0a70313d427b85710da614fcbca8b470c925e0440287bd153e4b56a278ccca53b5edc94e80452926048c97e938109ea2d3cbca92d5242a1b5c6718ea1097e0a74bcd8e2ca5ab13d45a78649008a524c09192fd0c424b54203840b08ce5e84b4d8ca3197e4f2461a529d89ea524c313863509ee4a729c0d4930c4e18d427a84f72f6e4e0494ec5712f5e1b4c34e95a5051a5e8c27b84f50ae2011409286330c4208042ba92ad26624a7420984b909a94e0602294932f6e048c97e97ad1d424e0436b84bf1c5a0544bcdd79b012e0d4c05f8d2d01c65eee37a80b6af37054427a84fb09f25e6c1778093062a0cac19981bf1da63b6c728805301d65ee601f81f529d55e6e31986210826137c7735381808a524c09192fd0c424b54bcd840708165e84772969b270232e2b4dc5a50b2a5a6abd6c04529265edc09192fd0c8a5e542d2859509ee4854bd68541080e102c23397a1195233049e4969b18755ede313863525b20a3abd0c4fb09f25e82bdac26b1c955c865a7854116a91406b908500af6703a499557b18ba2175463057af8c4e18d414757adaf2a188429f92d524295eae7658eb706ba347abd4c25d04dd5e9e6bd83ef1ce932966528ee4af4b080498657a389ea13dc046808b0ae9485627b9214af43545c99b56bd89ea13dcb5e579f866a57a2bcec169024605cc9315215a42a153c2a08ce6a42b13d427b921519c55e6e313862108ee1a7aaa7d54f1dc955ae716956b1c115e6672684ff1d815e5e2d2863309ea165427c862106660cd41c3841705e558be007962eaf2b13dc27a97972f2a15c2bcbc4f519c2287450c84f719ca189c31a828f2f2a2aac2a18e2d1d6606140bf8d651bfa55b6085956caf2b1b4c66b579395f60ad45fd579188aa5e3e19c83c2876f0ce41db8488a6c30ce49b057798b6a4a3a667d33b25da333abb1c0af0c2d5d4e01a81db0619539e0578982a5275a4c949490d879a2c0a36dc5c10c7a151ca7793d28d8b245422897790d8a11b423194e3124a241c48694e70c7a12a4108892b2a021b245f39753123d1b16bb1805500b61e6448a890100f601fc228890b2f1e243427286c5124a121436d9255a4b23fb41c792548d8b245423b86c5120e5d84495578f8f325de403d807f1c2612143698914aef32404bbc891f11fa01e403f83bf073a24543cc805500ae3fa486381812dad5df631e9752aef31b5448a576389d22452a7fc3d929fd5c1e33b83d926a55aee03d807f0d86121c244867707a24d4ab2ad33b17cd53c61a094d2a9cf196c32e892b2a022f9aa66c65b29ce246e2ef97368f33137c48a46db879a12ac47e94f1125654045f383010bb61b6c3cc94cd123554062f586752d6553c631e865f079a016c02c85df25f620443cb87b3084a1a24180853f17ce53ec9e8891f25de246a2b3c5672d75508e09496c915554d4e02b805b089d4bae4b8896f006d4abe12d829707d118ae3159654a4e712c4ad14ce98cfe098c31c4cd98572512c93f92ae8fa719cc3e94cc384fa073265bc10328452fe6b8385a129e12aae5fc8cb70c2e2aac1548cc2996f185c3668ce89957082c15b8c638bc2202a5cec5c326e92d5e25593d2955712d43668ce9173a131c6558c6317f20ae4555950116ad3226332935c987b58f42878536973b30f40ae86cd19d22fe415c8b9d101e49f43709272987b1b3467494e52b4654146558c89187a318c3329349101e1b84b724c2b899259025f5c17d1fa92e7698e8c62968b19943594af38c1a1a9a54ec66925d5185e66c8b4518b2185c65b8b9d09762fac12e8649295e32c440187fd15e64a6c54e820b299e0aacbbc9762973b2fac61585c1168a52bc3fe929b18b2185c65b977d26a632c45798b9d299e2a72b68c6a32da2128abc6c25d2e315e2e99b86a3093a12841a6834f09ae5a4c33c8638ae1b170cb865501a99e49fca80578984964c8a134c4ed04d15a6e05f83888dcb13b42dd87ad2731185e54e85c317d6082c5a2825d0c925a6c30ac6e50555182630a86090c1e185c95057878a0a1dd44019398af0713dc27a857698b3316466cc5c31539316666c978318b15e16402948f8f7a513a62cccd918b233645f5880b04162a72405c80b2f0a1834a4757858d66181c405578385722faabc0c5b50d4d5dfe30682aa98b3177c62c577d953a201c9448b44859714f429b82cb2b715dee17386550376592cae085990b8e15e419882cead37057c5f5507b843641ea975c5db25d551ae331935c89230d14248535b85ce592a66ac0a1006d))))) (q (q (q (ReplayFast.packedGroup 6 0x386a07ed2cd1d95033600a80fd01990c160a1972486070c6cb0440cd89ea13e470e83331b0e0bbc68283530076026406d80b70dee1bcc37f80cd04460c0cbd28e0504563822181c04d1c5a0c741818e2318b235c4707814d03fa1baa181c04d060503f600a86fd1c4a390c07e95331c5a388c070804d09ea13e4179835306fa341401d8099016e1bdc181d60b1c1d03f600a86fd1c4a390c71695331c46189c27a862101fa383c34f868718b903f600a86fd1c4a103c6b883e32a66390c7168e2301c201340a7803d0632191456295eb100607dcac58077002e03fc07e877b060a484c1814e4389ea13e419b95bd1c67130c1774deb9dba10846e346fd863237ac37e4e17809213d427d84f900fe024c19b8335006e06fc6fe8df101ee376c0a783ed03ee1bb2708c63309ea13e431082f305de0cd420b46fd9bae05b40708d0501320d7c05b96650df937ae0c58e109bcf13dc9664d8789ea13e419993808a0319142dd85008367015c08581b29a9f1a742b84baf8c6613d427c8621066e53f4ade4127865e4a7200ac0151b0e05d400a8d87175e040c0ab8d4f0c66188420981269b73189c319805700b6112a6a7cd4f1d8a10d45d74d4f802a361cad28baf9b722ebc70b4d4780aa50ba68dc15b0672121a5d7c0151b0e05ec0c08deb0e82353a398c14704fa2ebc15087310eb5337e081958099ab180c2b8474180aa5fda187c45b015e117a00ac0151d463a4200ac7411d22053400a8db901f23b0408c8de701f2013c75c8e91029a00f427b84f90e021c1c385932d062a556c18c8eb7061e107c098827504fa485472f40158e823ae4748814d007a015c66f8e5b0e0e351c00a8d4f009a1b9c9b796bd1c8609acac381191bd603dc0d98d1b2b9e5f2c71941b389f613e40218cd4802b13d427d8eb31cb61c1c73a87411d72351c66f80571d22053401e826b2b0e04646f58009002a55b437380430e46346c10d81b29cb71d046f387411d72337c748814d007a189c2ce85950c424cb40298eb71cb60cbc1988ebd1d921a7c3438e750c0a17dc5554e5b807a1d0475c8cdf1d22053499680532fb63ada66fc315064a0c6466f8ebc8e83396c6f580fb1d223a8c0a6803d09f23b0408c87070e82385c73a80e9294209d40bd817d1d8a36e46a79269278a03c40698eb7044600ac0298255026e4b9499685f32a325f8a8cac09b01ca02d2760ce9109ea13ec7604e5b9cb6385a760c26b1d6707047214ea383f239d272dcea3030a396a738c1fb06f539ae04c80b49cb7583c6a74e3382e23b026f3ceb91a8f03ac70b4cdfa53a3ada5d7c1ef04fa07222a2c0dd01d2351a293c0452fb90b5e2a1854115550a7ebfc817b02fa34d20f3c29f0a8a079c15d82b115a25fec27b8be7162213d45d78a650a4e06c414b97e505ad2ebe1588bf09757086ca7048f58bf623c68ca9780900309fc6da452794ca13d45f884fb0382396c58842d79c76394413c92151c65079e6f3829f09ee2eac47888f509ea2e9427d864505ae2ebc3688bb10a8619747508e8b1cd607140f38223273238b4402880302a203a43e287b32e92149c18d868885af0a7c6f384f7175623c447a84f5174a189c31085411d423a2c0fc8e6b0eee39c466f865d0cd22ec45c68e2d0d3e119c074880118b22e1416b8ec89cd7379c7458545053e16742d382411cd608a45634e71853e13dc5d585d109ea2e942a081c50a4a5f243e04e3f89ea13dc36986d50ae1379e14f8de7053e13dc27a8e3f0ae1337e14f95271609151614f854519be38fe3698b9e99bf0a7c27a854509ee2ec466f85711bcf1b545cf4cdf853e13dc2a28bab09ea2e942a18eb291cb5fa472a48c1823e014c18e88e48a8b379cbe88cdf053e5ff47468e712fde38fc3ee803f1c22054407484f509ee2d545a788c10a895ff614f97fb8b3a169c27b877704815fe66d181871a795f965fe85412fc95fde02284fb09f2029c0828036afeb16d42dd8ce0afdf16742d38241242a3aca6f3ccdf09ea13ec0e097ef1ce25e5471f87dd02e605a468b8de72fe7086cbf8c09b29c15fbe75985a70b3a5f4414f921504815fb612f97eb8416509abe8d6bd19be13d455e97d11c7d5fa613e8daeafa35f4457c521589ee13ec10081e28a8b48542a293eeafcf36ac6e885211b79396e0d88e3a99bf13dc27d829f0446079c66f81c71cb5337e66f84f717cd337e27b84fb053e088c0f38e5b09ea13dc0e38cdf0b764cd45aa57e58da22feabf0d7e11c3551e6a3c8329064e3b52a3cd4791dc15f8e18e831b1dc154b627a84f92a595f8670285211c595f7ea3482eeabd716ec32295eb15895f76bce92d8afb713dc27c830cafb33adc27f8e44afaf4cdc96457d59a3634941f78cf8aa6b54d46b857d3894e38b2bd3d7a71d015f460d88a30af9f2dc460b8c4107ca2f023dbd44f0f6e533abe6ce471a120d7472157cb9a360d7c75c57c98dc24e62a7ed4fd05dd5f1e27a84f92bd20bcc2609796af8b37440bd8dfcadc33414704821b1c014ffe27d84f901025b826cfd3ff0d1534e66cf8d390302375a6f0cddb1bc2086c68057bda89e1dd4bd7c80325114b5619e97828eaf02340459782853f1d5cbd797bd053e13d436a9289100a1ef496a57c39d06393410d8d26af8339bc71d821b1a295efe0fa81f91c6d5ef614f86d5168d5ede1688418af5f) (ReplayFast.packedGroup 6 0x54199953b25322eac5d4953d2bd20f8c6c388010a0234b46928cfd1a3e342421081f72a25140600a8d87100202ec06e84f509f20ccc17783530092167427d95cf0dee1bac0f493890a02016401b80cf01292d3600a806d066657a43198621082e048c0928169017600546c383332bd20f8c3198621082e13dca9d929917562e2402484f517462d349d39262974702ec071803b09ee0054199953b253254f427a84f905de0d4c6c3804909f601540788037012a025c0f48ba2971333d467e874117112ebe07480e31a212e8e5d48ba297575f8c76683291da52ea60a981451b892e8e373936f016e33f45c4c17b1a012d36400953d1aca356c6a08cf51a6a354c194815303ee038c536c4212a251c9e02980511cc111866f58ece80db0054505872700da1182505c09300fa0e2a393c4f509f606fa230c0bb08ba2394a3c801508c235946a58d4103fa00fca7580530096354c195838a88c3118405d845d11ca51e400a85a509ea165427c804d0e4e282c5368df11bfa376c0fe803f265a1e840b99607070e3ada536c16908c1282e0268e971d3a3a846f28e3b03ee059c01f86e71a2a4dbcae848e582a6054474d4801807e00ec684472782fa02ea280c1e9261a4e22230c0bb08ba51e400a863309ea165427d86211c22105ca6b95e9012606fc230804d02fa14046fa8e171ad914062ca80151c221694b7e44618c4218cc20b86270d3e35946ad8d5f1a9634c46a083ed0d0e09ac595445d81d6355a036c01500aa0e2c03694952f2d0ba663a854318e501b600a85a509ea165427c806d05e605cc1c3406d8e82005402a838b0126379c05d86270c6a13dc27d806d05d20a3c0f142e989f6024c27a81bf27125f142ce85950c0a189c31a82910c66112c310869f28f213d4174845d0e4e32742a18b8888bb189c31a82910c421a7c27a84f708ba2aac5d4854117450ba631386210d3e0334a9e8633089613dc174850102a22394230829701d2282ca7547099dc255bc76945019cb220047464461a8ee5f9c210827b1d49117608e845d0d0e3a542108db488bb05ec6e242e9819a1c9c64e82972a5101b63a0805509f213ec00a8049024600dc04f80970716024c17483e31bce5e8465b95a5083e09d427d84f5037e189c310869f28f202ec2ce86350b2a13dc14681e10c0a088c03685010e12118422e82d714da307c5dd815f1bc11c2631386210d3e55146528aaa8a03348473e8e4703f62eaa230c0eb06be347c6928d151a12014c0aa81fd0d0e00fc969445d89ea13dc61b8c390a9e30ba036cee11d1634b4728806d17550e2e024863309ea165427c86212bd20bbc20b94d702464bf2090cbf5078504766f88dfd0d0e3792066c4f7169a117416b854f16a102ee06680150c6613d427c86211a7a02ecade8121023a54b472d8416823b00540668d3d024235c470784f509f202ec19b95bd0a7e18cc310811d2f061a745d7841718ba12941c595391c010e2e27a826b0a0228f208ece0f1c1207e470e80ed1ae2053401e84f909ea56f41f1833705de015402485a50b2a13ec10082031c0a3804a8f80510716388ca998387013e00dc07b811d0e0e1c24996957d257a09f494e8da28717014470480ed1ae200f42288325175e31749b5412189ea13e405d833705de56f402a80490b4a165427d8c59081e388c2308e1d070e0c94077809f006e040c0908da3266254e40a481e9040238047078e051c1200fc13e819701da0e2a230c4f909ea02ec62c8e23066e0bbc1a984f71b0e180c9668d050aea386c7078e0918ba07a4029831b02aa3a4205dc461066657a46c3952d2d7a18cc31096e10176397c20b40bb9b0e5af4b708e2d18b202ec707446188c231647518e229d6f0f8c17944619c3a118468280e71ae238b419396bd1c0207dc01f8055009216742ca956b0c0a5b8442c8eb72ada368c0a184f509f20c143e183e306a60bca75bc8591a0a35c46eb8ca10dee05e437595332acd11866b88461029a383a230ce1d08c23ace0768e0898f718cc31a816d02291186759805509f213ec024809f006e03dc6b88e2d1c3a0c9cb5e8e0103ee13d42308c7b05e5118671696bd1c0207dc01f8e1d064e3acc99687a10dd61e2402a84f909f6012404f803701ee35c41a9837d08c25e7c63dc3e30dd911867128d71064e18cc27a84f70c42388c20b83ed075a31ec2304eb38c6613d427c862100a6013c70d8da30656543c94e94fc9d47383c71686270c421144343869f0b3a1654ab5860515553a4607287c2817713d427c833305de0d4caf483e31b0e3414a9686330c42388c20b87411bae026c05d86f726e2581a73ac6f90f41397e62c84f509f20bbc1a995e907c634140248e5f0e0e1be405e80e51c11397e6b88055085a368cab681789cb7361c1998c5d1a0a382407284f509f20bbc1a995e907c631646b88e0f029a02f437b8705023e54e4a8f4c5d89ea13eca9b96e088bb13dcaa48b4c819b005422e80cc8dff3b6c1c78ed28dfb16fc9d2445d89ee4b3470d838f1c3a389c27a84f906660bbc1a98d871a0a573c37b87052bd20f8ca9686330c4211746b8841702f210b4ac98da288bb4dc46c38d0501b600ec19995e907c6012427a84fb18b2388c18d86fd1b461084b0b814903d211740df86831c025e0c0fb8e2c8dfb031402b979c819b005427b80cd259a)) (q (ReplayFast.packedGroup 6 0x2d325c4c5f721312d36068802f005a02a405592c12d620c32505c04d1efa01448458dcd1b96584c06948e580760134aa3478da94a529cac3478b8b865da23a1c4bf0fc51c9e0fc97b28e0b174c2dd92508aef491c1c792408a8b03f40b980fd0a8a05b4038829f1bad151607e8c7b008613ec27c8d4681fb03f407280711c111406197830c81fb01c468240bb89ee13e42d14071975e52542a2406d89ea13dc66a4015817601c40a5803d002a01b4a998c591c220d4cbcf83e301fa361c5d7850111ca15dc38c871b082234447388d1e8aef02ec00a80fd1b0e2ebc3c545018176005407e8d87175e01c40a585012b4e02ec00a806d18b254cc5d78071029638441a9979f07c61c0c208811f1a2a09aca9c8d088a0302ec00a806d18b254cc07e8d87175e01c40a58e1106a65e7c1f18d2d2b4e10469b787032c5e02da07ec01500da54cc62c8e110b4a16541c38743082203f476d8e8b0a0215da07ec0fd0e0a07f40fd8e6e81fb005427b8327063a03f2382c743002a01b4038979f07c6564405d45778aee014c18c80bb00e2052c00a806d2f3e0f8c40083051bfa06cc6e8457780da3b4ca978ee688231d0c05d8071029600f400a806d2f3e0f8c19a84f509ee1a74208857703d2080496687270f1a1c143758a0b06323a5cb028e46941701c400a806d2f3e0f8c72296051d291e3638d874301761e2e038814b03251d0e05d80eb01d239f212ac0e9032501c600a84f7259a0054036953318b238441a980bb1af603a46c58a0b1b1a0c645a683ad0f1a1c7c3c587430b2a16941c3819300e2051412a8d69044606cc6b6817d2aaa34c25a6c01500da31646bd84f509ee17cc2fb8d4f1b35282e05d801500da31646bd80e92a6638441a984f509f6361c67c8a0b1b3635fc0a881930e324dbc05e821b2a6e35d2505c01500da31646bf801500da31646bd81fb1b0e33e401d80bb2a6603a4708835302a20dec37b95cf2b5e34c4b078d6c91cb379c00a47eb81c6565ca2d95ae8e8302cc216440f86324cb21bec31d26590bce08f80b38e06569a036c06d002a390c0594119abaa1b9a059c01500da54b4a3c80bb09ea13e44728741016604647708edb1a5a03acaab837d1b360bcc177803d07c60cac76980532a261b9c38487030366565c6fe4119802a01b43a080b301762394a96947909ea13e43f583e3081e046474d8e971a2a35fc075837d007a0bbc1958e9500a6544c37384210e0636d4acb81b31bc9046603680150fd6103c1f187410166189c310869f01762394a969479097e04645058ed51b223494075816f0dda03ec6f84a0b8d0e185a08cc01509ea13e431987eb0c4201b4207946905de0cac313869f00a60464766480181f61bb23f5c01500da1d0405986270c421a7c27a84f905e60df46928d150d0e130430b474189ea13ec0f4874103fa07dc0df8e3a8e8307a427a84fb1d4207d41d5c1bf1ca102ce05d80e311ca0054036952d28f202cc1d583e3081e56446cd43ab8176038c01d801509ea543cae48ed281670054036952d016602ec071803b11ca51e43a095c91d2902ce05d80e30076189c310869f11ca005403684f509f202cc08c8d91081e0bcca8783531d9a0dec37b83aa82331a1c30b801509ea13e43f584c105e502ce05d80b30c4e188434f88e5002a01b4a969479022e1d0408c86870c2e5f1c3f5c4bf0c2d046608c8ecc8e8313d427c832b1c66543a08cc1fd0176038c01d801509ea13ec029837b0dce1bdc381811907c658140e08e4a823300ec373870309ea13ec27c95e905e6024c1a980b7001e04640df97b48df70ca434381fd26d1117627a84f708ba5e0a293c1fb0a0307e4750445dae4215d21d5c0b72b9e026c6ad87411be10e2ead28dbe852713d427b854f0a8e27d2036c0bb002a012431984f509ee13e4310806d066e56f417783e3082e04941a995390526361c0b380c114160e2cbc18575255a015c02a804b00b21a0c2f98ba908ba140476a8e4b1d9a356c7328319007e0e3c1d545018fd637b40bd8dbe852701b431984f9002a13d4ade95390c42105c0918125017620045d782930a4e3a0471b81530df6485428081eb1ca9140619b8e8109f213d4ade83e309ee485409b8e552a7636bc02892990a0239e237dc015066e13d427c82ef01762ebcade812306a6012427d9493006e025cbdd4527852602ec0368015066e13d427c82ef175e18ccade8621082e048c1a9804909f6149c02b8037012e02dc9b7871911ca064a293c01500da0cdc27a84f905de56f4a9c86f5052602ec5d7880106a60f8c27b953b17524a642938dc51c96086c05e86fb0e863a6caa082510be606040bd82232f46356ca008df08deb5efc0f98e3a8a4f54f4293821b1b4e140472245278dea02f2149c06d05263492280c31b14d90a4e68895391a1207cc40080bb02a600545d784f7259a347c029831b29d501b605d801500da361c5d780bb11ca0054024806d1b0e18cc31083332bd2105c09281230a0204dc29384f909f6015c01b809709ea0bbc1a983e305261d046b28d5b19ea569419480b7083e39d422d4293802a012402b83330c661884af484171b0e189c31a926301e24f14149828c8a4f005403683332bd218cc31084170a02015c06285268a03005403683332bd218cc31084170246049427a84fb169a070405d80dd09ee) (ReplayFast.packedGroup 6 0x4ce42fc860f040e166c2d683990faa0e144ba8341129d16f61b6853f1076513c45042f993b612fc17c89390b8a243431d85bd0d4e1ff4932865513b60cac12488ff0bbe0d049df89091352082c37248ff8492008447f96af119a58e499d896a921b276c5058cfd12720be42e282490b7a196c31e890d2e96257a486c249261212ac486895a9417011402483d108c6106217cc2490b7a196c4ed8045004201240438c9d0bd231ec427863d194a210c2588839082a282c1958451107e0c2c9df94df18720be442a4c9d9272276c1248cf50caa33f464e884299fb011402483d30962106a67ac2490b7a196c4ed8ca510ae210c427854f096230e441c832b277e20fa66ac3d309621282652c9390492327698488388b7b276c25f893913b609240228049065626dc2de89ff0caa31ec20d8aab07a6174c5cc89ce8b7b24e42de89db0492191419589b70cca2ebeba5897497330d0c25593049273276c0228043009224e45cc894e9273276c12480470092335464e89412b82195463d853f175e252431e85d3126a12942588ca5127124d632d8045009210541958451126a5cc43444cd593b6011402180491732092466a846319ea1ff441a9289113933d649a824924ca4efc4964cd5808a012420a84a5096224e42dd8ca5a51e24b2137c29704b609ba508c04f27c9278642a88b103625ca24edc9db0c2e09244b18cd513c2329429f8a10994b092432d8ca499ab092432d8543194b4d2461cc63f008a0124408880f0f661b843448ac508a2129420a49db84921abc4ed8c7b0dad2eae48d896894230db448896af11b5180631e826b1b3d09261248bab1872284430089530dae3276022804300922e6625e841511e713a41c1460184922eac45f82491756284450c8c39144218f462e8085010e2e644ea834309562d5c40187fd0f664c7cb18860111e619542bd836d2ede284a62ec0830102011c0248085010e14fc2a795c126c518061248bab1872288431e8045009212341e386110c012e661248bab142230e4022804907a62e6432a841b096227ba5ccca210c7a28645cc87cd100a1eec2db8a052d1625e25ccc3d306a628645108081008a010c0248085010e129420d8655140a15ec4bc83bf0a9e0e7492483611eb128461248bab18f6281445f8a111732254c62e84ab13a92e66252939313dd28461248bab1872288463d8a050c7e2194a1888050f7a513c29f8a1106da23cc12d8297173131ee02380490caa171c28e4c5d84922eac4328045008e012462e84b1082a22fc0d88c7b193a46948db835d09ba46b264ec04700920d841af91a709ba468a63dc043008e012479a8f311e6e0d6c26e8f3298bb09245d589ee987309245d58c3913dd31662769372987321641244baf8b6216ec2da96e313ed2eae5d78a0b008a012420a80830102010c04386c70d9a50b43658487099a0f0c1c18baa975f130c25f84b90d8e2eae30b89c1122224ec0af863d175317049fb4ba3830e41d25a6c6370835282e022804913071874314841a8f3f435ca3190688aeb07dc191879e84930924363857490a3191c2da94f68cdf45b48c090128aeb266c45f824910ca15d4502866f13aa27bc25a96c503620574493825d04165c8c3a2466f90ca06c42e1864f09521ab440287bd24ea513ca1d895313de14fc0228021008e021c2609393204221441f785ed0cde14d48d9846d061515d645f88650b86193c00f80470092145432896bf0a3628642e5853f0ac6254c50984ad0ba21ab440287bb0b8617e41ce8978849309244c1899b0aea1b544f749ed82a240da2bac8bf0aea1ff498f86d72d8a130425a89530fea27522bad28910c909264c1899b14421904493815d13da1b5450c97810ffa4a6c2ba8249055527b64f7898393061b344f64983a69e260a4fcc3c30705260e36689829297170cbf54859897e4e52428ca190a82284a41bd7570ff11806a1084188a67097432784ad0b8214ca2bac20b10c914ce99e82a686570114024846308290a5615c825d25d1092612e88be81df016402b86370c520a52031c05900aa16b42d0824880bb014495f908b01de0174788832b0b92172c0de80632106434484c821b10b221445c484ff218e0dcc85b432b81de4afc19585c70a6615d48638051211603bc19585c7037a420c02e88371e2115d6028908b01de0cac2e381bd2106017478892bf065a1804b8e909921a242dc10d84ff10a10cae0268f7d257e0cac863837f81e24b0a195c05d1e224afc1bf90d11712252c195857486ff0dfc02e8f1101de142428590b7210620de1ae8837043642622bac05d1e224afc4a5835d06be42dc86682c505da12fc4f4437f80ba3c44028908b257e06f4031908321a22e244fc894b09fe0cacb8e90b680c7080419885310ae901760268f7d01de017403180610d2e05dc0b9837f219a41d47ff90b707e25642195c32d0656431c1ae90b68a6742dc11ec32b2e3903be0268f7d00a2422c95f8dcd1b96282c04680f1218e03bc11d823d216216bcac193b321a218141b69161171204b415f8a1a81df01347be8a0b01e2431c0778f112132022c028908b257e2d340f294cb0a6614c484190d10c0a086c5c48858969b01347be8a0b01160234028908b257e37345a6804d11d23df25a6d75303c24b04055c0ab01ad282e0268f7d00a2422c95f8dcd1416))) (q (q (ReplayFast.packedGroup 6 0xd663fe92652e1600e217cc85905f2195425f80390ba62e640228049082a0cac22889b725de26a217cc8590ffa499401c85d3141633f416a8b992e1626da16ac7fd24ca00e4b8589ce807300e445a864910a900e63fa85c10b9200840238049113a00e427e851518f6171c28c82f91142265c43b883b0a3a14fc4c692890cb617849ba82bd2c52234201cc5c9113a1fd42e08039274620cc48c84ed0bc2170410486a7192e201444c87bd0e6a16440d8927506b2088201cc5c90dfa1fd42e0802100722064435882d110621bc41a92890362082c2c4825d100a200c3de87350e8e1ecc93a944f043a5d94bd4827305aa07f40a6974925a51bf601088771076262437e8904913b191432488a0906b008402280490cb61994446877910f51fd62e487f5113a20d441d88ab109122763fa88569087083c63147f5908622742e487f5004222c494487fd24ca22ec4cb88c910ed22ee94487fd24ca008445d88ab129e232443848bba5121ff493286171236196c94487fd24ca0084a25887291632274010886b192e2262455c4bd2725227631e86491175210e2e4889d0c8a192442188a1914231ec455489d8da21fd22e4c8b10da21722359c64729ed1726010889d0d66196c331888d117628342e4894f2dca1ff494d88c5124522562e382f88b93191c2e482f912ea27fcbb98895139d2276407927d0dc25b94466802110e2227446288fa919b203c3708b772ec612949c946b380422334a3286b30bbe21ca466c02128960ae443748c98cb6512a462c2b724ed22c6323885590ae1fd60108889192e247217cc04700925202124c4a90c8e17049e387f480430084323824911620be43e687fd2536215445288492dda244217cc24900420f8c25682f9273620d42de889c85f301242528043070622c42f982f90102021c36983c291630be436889e710ab1b4c17c484f85b212b41f3484393ee25243288566907f0ae49af4785a536499494245bd85725e322b3c0470092172c28e45258ba617ea1f4c2b32fd90f9ea18938524e9008601083e70b7a0fa42b385b500920be4022877907d2149436986a70c9222922dec3e905f2012402287792732149612487fd24ca4cec42a85252e0220fa292c2f925be215a1f4c2f9009201143bc824907d2149499d89ad277e25aa292c04905f201143bc83e90ca609240238813101e1f143709289114622c433285d9273222acae0851d0a7e164c2cd8525038a09021f4c2f904924b7caf7836d0a7e0fa440786e125124e6445543e987d25ef445a970111450fa64fb970113510f9e17c80210492228441d9289100a1ff43de926526762634af7836d2e6a2622010c02107ce0fa417c8653009201143bc8249008e238446a928b0a2a232447385d31732235c67e88da87d30f9c01083e90ace213c12485d305f2194c02480450ef2011c945883f106a2e644218cfd1091159e17c8049109e145442b43e987ce00842b385bd101e09243c285df00920be402383e912d2158cae04785a54609222dec2f90492012493e86e127164a2448e85151155159e2b385bc860b013c18245bd8492174c1cb88988acf09242e985c30cce19249ae402180424e621f3c24911a20f9c468880f24fa20ec124938b1209008612487fd24ca008446883e78cce1ac42ef8956804309241f3866705f2012402287790ffa49941f480210fb209243fe926513624efc4b743e98492199c358933b0bbe25aa010c049010e008417c80450ef217a4185856687cf0be402480450ef21ff4932824911aa4efc46642f984920be447683e707d22344b57890487d30f9c1f4824905f2256c40287fd0f7a499499d85bd13190f9e1f4824911da18f43c2895b29d21ff4932891b07ce14fc1b6896a87cf092447687850cb6256c40187b3100a1ef41f4863d29d213b447f969d0d120f9c1f587e904b2591c4f0478591fe0924476878528e61ff4932891b119922560218049069212ecaba478591da0fa4124865b11fe13b43c296af11311e16944829704b65bba1f4c24911da18f432d82f9009224e44ad88030f661e144c488e111560a5c1f4868c8f0b24e44ad87fd253623fc12488ed0f0a5abcb7688948f0b256c3fe92651272092447682f9008e01243c285190b8e2eac462895f112923164ad88030f6624e412488ed0c7a196c46289db0d19231649c895b10060924476863d0cb6012446283e98e8e0a5c12d83e904e20fbc7474babae1626423c2c95b10061ecc476863d0492196c29f868b12721e144edc29711891e164ad88ed04921ff4932878512722254458856112bf22d415f95148f0b23fc2e188ed0c7a507447f85c311da18f4353824911da24e432d82f910061e144af898911c20f9448c4785849223b449c865b26921e124afc4ef008e012429f85470a32171c4738991255e22d23c2c8030f6620143e2824911da4c5431e865b0d161e1413c88cc927309244ad87fd24ca4cec476824912b61ff4932891b1272257cb6a896a92bf23b4124895b0ffa49945d5495b91fe170c97388ec92730924476970b123625ba47fc24911da18f432d88ff121b174cba748ff91da0be442b86d529cd23b642f85c311fe23b4124866705f2265c3238bae91ff170c17c89970c8e092402180490d4e20143fe87bd0f76499499d8a0d06da14fc45d944f13fe5b5455585d30fb2) (ReplayFast.packedGroup 6 0x196c14a879890330f6441f861700b6015c225867f1032237a41fc05b00ae119c338844a818f0d041cf80c707292066b5789148a2b0f643a0805b00ae5d8c338844b107e20641f1802900aa015c03f893f05da12b442c82d913be14544f5839d1fce0604862483f8e8220fc426976307c600a403f893f05da216416c89df0a2a27ac1ce917a90b3016c02a92451fb60e3c91f484da52221343cc815d0572593241fc4ad127e2066948884d0f32057441f4741903220b402d805500ae21547f48f7d01d605ec0a28f8b10b20f8c709893f06be3bd40b38741208d216602a80571efa016c7f1807b00fe261cbb18857134e12042108fea90af016c02b83d92bf9210e26a8967105a210c42ac05b00ae0604424d0c1071e431a421c0250046015402b8f7d02f605947c5483b830a060c7be48399fda43340c09186906b016402b828a90673fa40c090c6905b016c02a917d1f3e0e3c8ba481980b6015492a47ff84165dfc353478d832e1e323fac0151a2e0d74754476787120e1c19980f10785178e9da80d501a60f0c1de80a90bd257ca2e4c31d0105046601d811885bf0b0c18b82de8ad7023404585788723197c2ea83010a8e148c2b583908b8b0a2ca22828e8ad318f43238c6e8a5f18f432487fe8967194c20b439381c656ba195c31f064e490a16ac03d00763be20d5c5d50f761e0c1ce81aa851314fc94b426d868217541c8422d845a08ac8e642279f723ebc1148fd283c316e4104824b0439021e64085bf010e513c3ba8803295d021e64085bf133a52bc042c20b04ba06c432685bf100a200c3fe87bd0e6a1d1c94d9275043a5d94bd4827305560c8c0fc814d1001020e01f945e81030a2429740498ece4d4437188090926160435540478c8e12a49e39656808b01041ae831f2815010e89e8f91045e44c201cc1811dd500867de91eb045e470200fc64928c1007600e80390b9212cc0408043008e012404386cd0786007c4a4864907061294010804513ee4a2c2e58991070a0cfc1a489c9279a49aa022c049008600742598949070612942e497290362215a010c4b3003a007c4a480211112172429f82d513ee16ec658891c803f007c0408087096600e436683c30d8e00742e4802100860124041888d129e19241c180450a7e0b544ff963310bd020e01c86cd003a24ec01c86cd03c2153c29f8081010e020c04282d526d9078601c86cd003a078449d42258dc2495a0f0c5c90c86007c0408087096600e436683c3008601241c18045894a1754010856910fe092c424401f8102021c25980390d9a0f0c363801d0b920084021804910e625bc49689750c92175c1c184a5003e15a41258838803f14fc2a782d512d1007601c801d0d9a258a00ec01d004200e4366887e803b007c01c84b3003a0e7436689e6803b02042598021010e0d4c1df801d01a2010c02281e10436089477940458b8a082404084b30bc6021c1a983bf0b920114023902b231e39ec136967b100a1a9a00fc4b3003e215a112c0431e7a08b47a541e1896602040438353077e007401080d1008e032c7d3401f8b6e172432486a7073a16dc2f183410102021c2598353077e00e400e802101a2007c04288050ffa1e0c3dd85fd0bf214fc11383931aaa0bdcb4b874d044a07847d64227873a16dc11682271d4e5a5a01cc03913de00e42598a190b6a008444885d712f2172402180490fea201440187830f761ecc195899b10321294256895307064bc44324819807212cc50c89790fea20143dd85c9105a20643698a20903300e401088910a7e153c50282d512a62064991482d8072192401088910bae15a440cc24b10c90cae01c86490042224419584bd0962254c4ea839d27750cae01c804500924e541958415144226ec2288c5d0cbe1a223fac039096628642da94af0b911bf62da8cb08bbb06140c690648b9300e445f86cd114912ce2e4803910321b2c50289270c9231ec44a825d1336284c25989d509521bf443244b380721b2c3fa85dd09de083c32489ef00720124259897912a61704256930a90331b2c3fa85c90072249c2dd8cb08feb00e401086cb11211de613d91ce8dfb00e401088910412170c15a94268b9300e436588be8aef1934a2045678aee3f721acc35f23d90b5602380492d4900e616a83590ace00e42da85c90dfa4e8c41946fd804220b42e4c0390b6a174c01085c910de082c15c880a8b930b541ac8567007216d42e980470092325c12588990d4e58cc40289190f76172cb2285188acf18ec32386450ace26221acc02106b221c4437886b0572008416a88772dca1ff494d94cf10590d6601c85b505f20d6448882c100720b5448296e50ffa4994a8a86d312450d6601c85b511f60be615b884285ab0b5401c85f30d5e1b5c01c82f9094a0d64b808021008a01243bc887b114619243e687fd2536231448443598b6a4c4217cc2d5007217cc35786d705f2011402482d50072194c3bc841b07a60d64b8089a486b34bd44e042f985aa24ec16a80390be602040218049010e27e216ac0450086012425f841511e6011402484bf082a114416a93950072174c023894f0c7a24d4977853f2b82250216ac03905aa0be431d978085f30b5401c85b50ba633f417c8b992f0218f442c89ce85f333f4505973d13410b563fe926510b20be416a84b106560d644db93bf12e9)) (q (ReplayFast.packedGroup 6 0xdf6029837c9427052c08f92cb04a90bce0a582f2941b3c0c7938a0b86460c12502cff302fe3fe24ffc695027127f60c18f6093f30534a4e811e93ef405c182907693df0cbc21c89e782b2121a4f0d7710989276e0298051226927564ea89db03f607b48e349db93aa46ec0f891e093ab07bc0fe81f92381273e0a897b8939b07f4aa649c9a2be3f440c090ac938319ec22549bba86e5cda14cc2990506052434649b7a0ae435c0c08f86936b26d40c5817f03123daa4dac79f02fa05ec7ba496f802e25bc0bd8f7c802f437c4b78f9e801f4e0c1f7800f002e1daa4d8cfa51f6a086c77849adae8a02d24d4c31f0089269617180369343082c2e18af3054926762a394f2933712a4b6192e127d9202e105880a8dcb0d142ea86e4932f170c65548f380aa23ca4cac19d037526463128637082526360fe803d029a0dea4c4c14f02a6055480449799e4e086c89340ad814e02b412245118a2257dcac7497581e60cccada49738676526a4b7c17d174525ae51b824b15651f9e8cf920b04d640fa3cac3010fce1e54971494d805a25324b4d16906c23ca24b1d1af04d648724afc25d04be2c124adc1a30a79252612e894892af4404881835d1e31254e558926f144d253e2e99684929b00ac133494984b62d824a0d27f2eb924ee02c8201012924e61258ab6926b067c0e0492d8bae17542e88ada924f2bc41ce8ad892470e7453b492197d208361068bb8810f2cb4542808717a50af61588b70856f010401f803b1e610abe15b8bed173e0abc57a42b7856e2b2c15e8b60856f0adc1598ac285770aec15a82c116d1247656882bf157d2466ac68240922f07d49ce4909a2964494135900a920b00cc01a82669207417c0c08f8a8abf410c135920e89ff13fc191855e91ff2da412d8b1091f7297c47d8aa5057223fca2c975d15461b4455048ff901e219451e41eb869a0d3c01b4197832e07ac0da94a7085923ee3668a9683bf035c06a802d0116077a47cc1f929d522e631c841305a20052457c541289d225e14b86610d19217698781de90635acc507482f84ba316240ec46708c6185a02fc21b2abd003607d979a801700340058009000e017ca5e47d586ea0bb23d1c03b01ca4cb23c7c1532a191df62db87bb2d0616423b5d5b106ba1daa38fc0590336127a328c4f50ca218e2352c15b081656ca2b7c32d2be915b61a18b57095653e21fcd64f05150fdeaca80c286cf092cb364221807601047aa8f430d0e3d42035c06b105e1a94418406b807600fc2e1806b07ee225a035c5c300d600ec01f80410c9250c440288030efe1cd43a383f9044215bc481858f103a245c2b6836711f11a9632496d30add0fde10583f70d5515be32489088adb00ec020803d27a20bac261856f0ada3d4c82280c1024a0252294c0f3077d141619983be88bf2d2c27543f9807e00f448243f78e6e0882035c5bb11fe2b12034c7e525da4efa001c6d30005019e083965c80cb1ec438f4005901e1b84bc040038a0a214c4fe87d50d9a287c4da8663000626549ee894d0b8222bc002877c8007198c001878f000b49949a489728007191c2ec8663136a000c032806700d601a41fb89cd29c625342e084ad27a61a941fc88050ffa117c3bf87c524ca1e8c3d088fb0e660014294944b057e07223eac50513fa214c3ea89950c8e25cc3668a1f277e20443a38921121222e23eac9730faa253416e93d1139a14fc3e347d58bb613bc2e0834112321df43ea89210416217248cc3410b8200ec0208365073a1b5455548af915e2734263803b008212c42319739067e5b2c1b249118ce25a62457c03b00820d0c25583668a0b1b4c28243f789520fda282c5bb0a0a1dd440188af10b9242601f803d2de122be94488b887ef0f2c1fb4853915e214c2e1803b007e4a2440287350442082c5f349058f221d1c1fb861904e523fe9c2850491f700ec020967c8a0b00fc02086450a09007600e979c91e700749b048ed803a5e821dbc01d076d239e00e8c2a91c3007494948db803a5e2a46bc01d2e7d1fbe00e87ee85cb007417248d5803a5a4a468c01d2c49233600e8ae291930074b4f48bf803a5ba245dc01d2c8122d600e9658876b00741da449f803a127a389c01d0e2522c600e961091570074a8b48a9803a52e21eec01d07b9229600e93b69147007498043d7803a0f5a450c01d25f900de00e8036812b007404a489d829229b21acc89d06b247e41ae91ee86b30d841ac489d9e7e3cf41ad8f3a913318ccb678014912b1a84b8743c5848e0f1235bc6b72f01017e01e805e881f014c20747ff8b861ffa208c0e308210fa62e183e8803f097400f430380a60c0a398c1ef0e6118ae31b862a9123192cbb945c980a61722136c39d04d9117619d845c85971684165488d89f633a23e3c5db0f8d1efe31e87be8103080404048898ba6320a41fc3d1107d0176027805c91071334b83487f83a608fa335c5a10cd521ee160931a90ef1924b1348738cfa4cca438c0412b3121be642801490d716dc899404586ba1ca437b80b7000e004c022440f81d6103a432c6e124fa0974a5785830549217e33d96b290b35c2c9d094be909b0f4423384b28a2b14544f94843830a063483748198c3a188c22547999e5645ec1ae916c8e8305749a145159086259c3a084d707b214544c3883f0c2e20642ef88a90c7a) (q (ReplayFast.packedGroup 6 0x456c28b8ef71de64fd478385f524b53c1e2fb88329e0b48ec2fb92309dfb45942fb915c9def17cc8b0915b078a091c1f18c7b1de64fd46014ef3a7b6544263dd2c513fa450463d8f209dd73e8477590769de30cbc9e14eefab5a1342775c18d22c90cae18c832a99bb15442ab854919b93ba60c1909e9af735ec0fa81fd23713b160b68ec49a831b9c1828d409133188444c4ec987a61342762d4950f3d09fe13f9207215609f48e5427f84fe427c13c908684ff09ec13f91c2990b09ec13f91c48f3f32143cf4b4d8c4a2d32513c5f30ae208344938d25056a45945138fd6906720cc8be45f58bea0834493824b124632c451a4ec19d520c326b8c5f30ae235c467e91569d7b05140a8909e9d7319e42e24eb7822a2282754c4f927193a9eacb842d20b53a8e88a817b218d3a6e8a690091d230c7c1824e8da0ca17dc83b4e81a28a17dc8c44de79bce27f26c3c04f1b0d1bb6376830501f641426f3d2b9258a36366f38d8c9cfb3de442190aa9cf703ac19394ea9c1301040758e089bd742ec0bd910c9a6303a407591fa936b45842f7968727f51e7e3cf89b51f02063482849fd9bd6403a4fbc9f701be27f24fbc9f71a6139e60bd8183220d317633b91611cf126de62e89b71cf531660a58c58936f26d40c289b69cf73de42fb8f7e9cf34b342274c5d82f6060c4db4c0398ba426251ec3a1180527de4fb917120de403c51e917e9ceb164c3604e7184f60032732c1f303f2448a4fbc5f713ed3986ad0863881bf03b406f4e5fa24207d489d4e5b83f607cc0fc8e1b2335327664e8ee89cb33c3c2fb8f129cab4b142f98e55028e37341dd914e9cab0f8c182804f0be6011400983bb201e101c8bd401380821bac37b83612b3e004ca054e1781b203a407680e507863ca26cfc04f000e02dc7834cab9e4244fc8329149228a351c7c8803b028e0c8c6cf42e19872013c0038f07212a426c17090929873385c655472982a20d6472a80410e52502c37b8013187202dc79e4c3982a2011461c8f169cab3cec08c90ee9ca33c8489f9065257234448a04e438732385c64b83051c863c1a725ce1b1c21390e1828045212527de4fb8e3b863245da71bd5f9006d31ee1cc80e718f524d649a81c109f618e2719d0b902f6442a70dc1e92a12275270bc31f064e47c2708c1f503fa464a704c31f29d537c60f9919a9bd7401c2fb90169bcf0e644fb85f718f53796847818323ad376e81285f720752006075908f231a4784875804f03ee0c9c4004dcda27617dc8ab4af383ea2bca6e2d2c5201e44a4579c26b15e515d684f9035243e48448cb85751e89369e0a88da69b5f25340b24da7a0fa407479991a32362013c07c80e3064607f4376411f84d6047a6cfc6eb01321bdcacf4d8da5720c148374d8780a201347b74d7ba33207dc912403982f600e26bacf03008a41aa6b8c1f503fa44ba6a3c04f1a8d35b6135855f1ad3060c8524d5b809a1bac37b81811ffa574477b4d579aae40ec0fb90189aaf07d40fe90229aab0c9c52f406180c20c9c6ab826b010742940c08fc880c335540308d5b010642940fb9078810710b438381811f92020c7d14d5b83ea07f46abd08503023ea26aac03d060a355413590a11ee63c24ae8804d26f53556182803d1e0a3db4840835f009a10443734d539f7e060c7b94d4f883e50526a5d14121e205ec84a4c399e4205ec783455398723dc40c18fb285c30d74ad880450dee154c3b682e09a8f01347b54d41809a3de269ec03d2ab127b64c489ec9a6b41740c191049a63401c898914903e231ea692c4270c2d347e016803102c9050e0a6814b0286419a505d02b23f647b48ed8a0b212934460a3804499fb15642a9854b19b933d67ac8f4f14163c3a674c1ef2261325e81590311dfa409464b9028995747ec19191ec994b2ebc8a0913f257244ec80392c51e4205340224a0b83fa282a64ec1851e15325e0a881fd06460112642c9b5136e06140c18f68958f0ac45634c83874e0e8c6014baf975e038c0758f3c975f3c84073914081b72ebc7c880db1e4132066408c851905318e6318f98990b039c0708eec99073ca406d8f989903038c07580dd1de531ee8a0914920ca0c9c1824c639086457262ec1811f7531660a881451fed2886350813d027219e496749fda8fa51ec7db44278a8e109a2e4ca2113fa3d7208fc11f0b921c1a61cc5dd03024242615c5b50bfa1f7c93e86e127325e0447d863d0ffe2fba5d7c0e301ba3bba5d5d5010bd62eac01b48f58b6a18f447a4563866e0b1411e856306192eaeaca95f902f12e8e2cb85a9070d2e669cc864528fd26b68cb8f45043626b25bbd00f1ff606047b14b57924629aa5a5ca73073a29ea4d6d0351e8a3f0c4d6909e95e70534a4c82a295e3403c801817f20792b8e10b93b90485249e2f9892715a5037e06f8f9895b715e4a80809495b30dd4ac74ac38632494a55fc43105992ace864818324652ac6867818324712a96787907d00be416a460c03d03f603a40a588c0954740f40c18ffa954303a4076917e817b086c05e4a97809a3dda20ecf2d01ca1072536c0df01ca3bb252fd00103023d9a098c0f90261107689790771e5a07cc10d841d060928f618e8304859b505418582cd08352276027889c935b02644d64a2783024342510c181030a3fe250fc1831efd28660c081852165) (ReplayFast.packedGroup 6 0x1c1c37c8773154a0b7c0c1890982f64402376d00f22ba453c894906f21b607e47384045867a17cc02286ed120b10c4778958505162412376cc59121228144ad86ed2b21256e18c831f216924260c1817b1e32438c88081f313511bb60fc81f320f10116022831f074a25e4535404582862424027895b03f21bb4022900a92b7448c0f98e9a8287050c7fa81472011011602281891213419c0fc8d748e53352c5d783e310021ca2482c90506151ca689d912120ca44fc80381f51d2101862f986c70282137c0058b772516195427a833d0d7e1af476286a107c601841ff840b02b6048c0b48639056e14747788599059e1ca470b890912b617362e6905b02fe42aa4fbc27516ca09fa4adc37d22ce45c48b4917b1e52453c83782c306c207e40a3940a9213166c3cf80550bea090449d81a3019e00da022cf1521aa43640fc80448e53352c3948801900205fc0bd9090900343b40c190528e532ebc89d91211e42419489f916703ea3442030c5f30d8e050426f800b16ee195427a86bf0d7a3b143508061169a154e20d842b1d910cbe2ba820d124e0974125820f1696190c30a423b8aa608ea170c575041a249c12e85d7041e17ecb9382aa847744f4832818d1f2101865bb84f50caa1a840bc811305ce142405c95f9157e3bec4ad915a8017050426f8ec507c608ec03084c3080e05c44fb8d5b1caa002c7888ab31cb62424197843125763bba005ce550016282c64b8e4303fa2002030c23b2b823b1415b814109be1b1c1f1838313ee356c72a806102b605a4778874d1d7a0b843948909222e05ec8644909865638cc0228f1302f63c72394c5f719ba0df437586f7154a17360c1817b22050df6029804f21750b8672a8d5b05c230e43948e5123b50186762814109be08ec1c189f71caa356c15b86c707c605e41be800b156639546ad840f0862091c9ed857500c235522bac5f32e21002e0fd85f70aea2a8c6d38cf515e609ac10d800b0aae34f21bece551ab6282c7888e4303fa379211dc1410d7e1af426f8ec50d420f8c168840b0806102400a817902261734afc8abf1df608ec20796db09a108ee48486c70282137c19a8ec50806102c0bc86bd08121a84168801502261afc2e695f91df6121c0478abf0e9a0df41f18c7b1caa356c1fe86391ada17dc171823a92130504762840b157e1d341be83e318f6137c3638d251e2117362f986a1066a050435f859b06fa173417183e31d8a102c63d8e551ab6100c0bc86bd08120b4400a811307fa18e426f86c7157e2eac6a08a5f099a5bfc6d782751211297e12393db18f62acc72a8d5b14bd35065d5874d18f639546ad8a2702f235b42fb84cd2dfe35045514bab98f639546ad8f111756047a55fc409066a100c2058abe975731ec0bc8d6d17561334b7f80f4921324245598a5f94be018417949ad94323fba484c1fb0bee26b455189f904d624240c1907c86fb102419a84030816050455f82e725160f8c762840b18f639546ad840302f2050435e84090d420b4400a811307fa18e4513833509be1b1c2078d6d08d2133477d8daf2dfe008c13a80f5012a07a45d5811f06fa2a8a6b6c4df048e121c03d8dc4881f31ec72a8d5b144e3c44559840f03f237c2207c40f0e3a064a207c5f3081e5c448248d6d23553c468f58183213537166e281fd03f63c1e0fb918c9b8b31ec72a8d5b144e05e45d5811f154613449ed88ab034609fc1bec9ad1b8a27e4383826b06fa46a208fd02b23e6463c08f91da975717dc9ed855296ef0cf42bd9413011e3bc24adc95b175508ee51382d1002a0bbcace8ea90b5e1714145823b16ee2acc6a0ccfd19ba0c146a0909f0e06371277dc4cd02c93bce7f48185246136366ab92b91b1a27f20a0c6cd02813af62f985711d79394672a8d5b1ca23bca2e6c2d1002a56742e64ebd9cb633f472591e09cab395475e4ef3a3b2011479c4e4b9cb6392a72ac14502a2423c2fb90a49ca3356c17087289b8b10b4b02907c9ab703a45d74d57975e03b40728f2898f731ec96289fd083a17dc794914f20de03946e28557060935566ab8d551ab63d9a550ccfd19ba1baa0a0cef31d4605c42f98ec502823bcc75181691542260c36085930b420e241dd4aa18be61b1c0a0833907fa3174a924a27807a00fc01d8efa9427060c820441da25e455c8a4901704d610724fbc3e325722a8472885f722d23ca483780e51ca905063638ef31d4605a48b08ec50282260c1c1942d27ea289c419414187c63b142f98ef30d8e45842b88ea302d20ff419a8c5d1e0e091c94c8487011e050478782ef0e5a15cc9ed8c81136a07944ea89f70b92300c419806114253c3e01796809d473b1436385f31e2e130c20183bb0be645847874b899d4639e45c48f109e2f458476286c70be605e42058f170672346c33b93770d824ecc1dd859307113c5e8b08ec502f2102c1c185f30d8e3c3e2b88f0f0be615c46928f109ca34b145d78e5122753c4688f817b21a13c3e5508f09a28e17dc8be4aa1a57245248b78f2d20ee2a8472a4f07a98e5c22782d7d32dc223ea655ccab22753bce3668ef29def3c148f4490982863204484806123393bce2f986c71716102c2018ef29717458432a95c10a3a456c2c98b8a9de717cc36391610caa3b140bc8ef32b82106c1e8915a9de717cc8b0928b0caa0ff462e8247078a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd4b34451d80a6013c836451780a601448e94513811a022424244658aa2152457b443b9c96396c8c681f723c110ce9628dcd1d1a013c9ce440d9d0245ea204c5452a7a0054996887108121d6c7528e451d2a36f41359578881300546c58d7f02a221c2203c17f03064182116c22d044d101662a839d18490ffe2a78547185d050e62c814287fb2a9483743d78d1e181c34843c5833a0702179c5d32f610bbe5bb968885c3082c372420582be2ea20cfc55f234104ee49a95a10ca1047e2f9858d0a9e2d22061c31d273902ce01b83d7059d024e0a580928087550c0bf97948017002c0ac804309be10d436382472b265694ac0810f09a200ac25c9365018605e2049c1511bb5010e00585f3023e1b1c366809307a210ec021840d08161a848b086c102764fcc49a40438086002c08f86c70d9a024c21d81590be64584360813b0b264f8c0e081c30062074409b40a18296054481a40438016047c36386cd012610eca1683d100ae1a841f185f305a2102400a80b92946563449a819f28320bac173808b03d21c3c01b80d5008602840598ef28143010c0ae80a11de6320417085f5064e56448174043a2fa249c2fa8042812705642438093037600c409c413b8d3a104208fc2050d8e002c0ac85f322c2047c2b886551716147425f84630b2615cc360813b0246260a08fc2050d8e002c2f995c10d9a047c232843b0d82164c2d082df07760bbc92d91611a490bbe36085ef2b82458469289270be6248415a923a823f002c08f812328ad047e2f982ef097e130c1dd82ef001610140ac811f0c4e19dc510411f840a0bbc26184bf0d8e002c4f7942d05e615d4ae083e302ee05c408f923322fe0cbe0bf9116823f05041e2811f194a052c81542f385de0814363942d22c21144ae084bf098612941798d2507f10bce4938d252406092c4918b4b2efa29ba177c2050be6260c36085930b421b34177833905be0eea177c2ef0d9a08144c186c10bde16842c995c10d8e0f8c1c0857505e605b419783fa85e70504179832f878a496a177c6cd040a260c36085ef0b42164cae091610d8e002c1f185f3065e119416f83bb1a4a0bbc1fcd21f236209ac826432f93061b042d0859302b2121c1238339070256240bc8bf301850b862da832f05c108162f9800b0d8e4584168801508120cd41fe84030816056402b83e31442118c21c843b112a5b0421986c104b20a1ca168e7504ea16842e782050a7e504c2bc856b12e64a2c0f485b505de17e43ef927d0dc20fe40ae816d02820ffc4b1904a87ff0bcc4a9824b148649b451a43f987c644541ff8af113f2453c0bf920685df16d42fa80b302ba0b82059c5f519060bbc8a3902f029602ccacb42ef924e08342fa82b521d908168b082d107c6145c102809501b20bbc060838702f20e640ae83f91a4a0ffe2da94ef24ad0fe62da8c2b078a2e6449c88fa878b0f1412588fb0a9e290a1e2cab70a9e2aea177c9d50be6458417783bb005e3c3c06b83c515e2258c1fc43fba3c645040bf90f087f30bcc4fc9217229e230490f42f3a0560bcc8a043c59a4a17d487b42df89860e241c080c1078503460298051009a3eaa005c00b0d420b7c35e80d1081a0ffc0918305ab1a24d414584f51cc1034616f85f3060a130c9a683fb080a1a84762800b0d7a0f1435f83e302e2563449a8141051613d431c819f28322534b25808b03d2080c2cd8d8d0482316406889b7080d0c1635086c71d8a002c16f86bd078a05e41fc84df060a07042668d1e87f32d3444c84df0d4219542a943c585a2102c20183fd081200540bc863902265684ac6828a85bf1b341e282df02d23a8a16fc3c502b6103416f800b0be61b1c8b084112b1a4a542c9859b0d8219dc1238487012606ec016824102d20fe21e2c6cd0789101e7218a0a878b458400586c7078a0c14232867726ee0c3401a81c0860b0c1404981c2878b17cc36382df0016458420883c502e2101a208c33d2651101eac68655252a164c2cd86c1048219dc12380d50f3d0fe6068879e878b19548b0898308361b041e8859322b64a52195c03d008200ec77f42df80161b1c1fe833518ba0b7c3668305890e023c0e142df8d9a102c762800b0d8e100c8b083fd18ba05e416f86790eee0b4400a85130d421aecafc8335048e121c04783050376067412080d0860b1b1c1fe8c5d066a121c047800b0be6006417583051dee26d4419820d056a249a182c4e907890b7e289916105a2005420486a10d8202e408985ef033e0fe413341e5a76252b20a0cd5b1aad018666e832b249e0c5c9244045830606047e7400b8282137c2f9800b05be01842f986c70282137c005934d25162ddc022874d09860d4c19c86bf0d7a3b141f18a2702f2583c2038b4d051e1bb470b8c590b920c140f489d527f60792182c74d0822060c0c0830519ba3f5a208c74d0df2104466e8a191efd1be60298a9688231b9c2088c9c8ddb289c6b8841d0286351c5368aa10dee1bb405e95cf1f1d1bb65068ef8880f130c0bc889906721a842048373022657e41e18efb048d01862f9814109be002c9a684c31d8a018416fc1692f1e03c43cf406182f2583c11d40458862091c958400b82821af426f8ec50d8e1a841f185f300160cf45bb84fd09ea19549458061080e0fec20181710c721ca470b8045120a1bb45788deb1d4e) (ReplayFast.packedGroup 6 0x30b2098c37d15662a8c0fd813107eb3ba4903424d8ce232643518179022611c428a827b086210d4513849902c605041ec848b08ce1a0cb6d83830b62172c09d8275049a2a944fe92c50a3a4e7451f83271c75093623384710ce205e408983830276223413a872d0a6a0bcc1688353144e050c0a085150d06107c12680d704460fd423281930e321c6c9b7876f1b3e12bc32386a7100a1eec2fd8e7b139a3c1a232d1e3030642521fac3f50bee064c38c876f095e2e643238cc928d633321faca2706fa2acc55181fb026220548cb821b1e8909361a98a27028619c40bc81130d06107c11d824d0e6217740f4824b0f8509ee1ec86a30936127cb1d85a1111a068c5d4862a83c7022c0f141958d8e2ffc26a8c0317fe1b1c34d84d50a2a4b2413d9495018205b40ca80950e1621fcb97823314bd09ee5d183f500ce59fc0bc402188ce11c42f9827b00410abe7578df702fe389a13dc3bb1f2a30ca119ceb102fe37e20cac0cf159247a415a82c117c612a45e9402188e217cc1dd8bab1f2a0f0c38780790042065462a4227a246086c7914195886210d42af86a30ce20f649488169069208cc06d835308e6119c2388683083e2ffc34d81430856044c0b18305144e09346bd87550c62065413a888d11c258fc386824b11f61f0c2a8873125a6454a0cacd7b144e050c2af80db0ce21a0c5a58267027606540d196a92c32089c3e3846516921ba4969875d04f61f9c151424d944e050c06d835308ce11c4341841f055e09d444688e12c7e08ec386824b049a1f0c16082b514c91f0e2af87c30b9224140c080f90fba3f32482cf0b215254fc859470d944e050c2af80db0e1a1cc49628eeb102a2ddc0c68eed04363e3a40acaf311f51cc62af818503063ddc6a98f7f063a4eaa386c1430abe036c38685dd169a1f0a2eec70d144e157c2e485dd0e62060407c89b10fbb30ac7eb4731a0f63c2a386c7dd03e646822eec2510e7e1d6438682a121390abe2af80db06a619c43418b4b04ce04ec444819503465aa421d9619055e20545d785dd12a50abe1578a0d02861cc412589a511f61f0c2a089268e6325e45608731169a0fc42e44731a40a429c39891c88c6326b440a4597857225021edc2c105722472010c5f307761c3c23883c31f2a2eac01040cfa952092c564402188e6119c2388bff0d361b1c26a80210b2e167c2d5862f0c6216a412280cf25b205e47878d1f0376572a067c67108ce113c14783db259a5854a65966a80431b1c26a869b08e6119c5ff86710be6019c067842f08721a54a649619047e17c40bc97470b960084419d237230d008611f84d529522b24a44824b23d2008416082b52d8d033e36384d50d3611cc2338bff0ce211c40bc81131e1e347c0b281bb2b9620cc067883909aa52a4564824b120926b62ee8fb88eab26b4775470b9712005a098c03d25a60a843aa870b0262432418e90ba98bb11cc62e40c39fc63fc47b280c31f8d31ee9159041241a030c91d4a1f9dd6286450f4c5d80ae5cbc21788e0928325041534c598be62eaa564cac915bd3156a7f83ba987303a407591f882773aa409d46bb80a61aea2d4c5970b520e22619d79f0d2130ae18e93e487b759bca8783db089d302e4c384a91389300e92c91ff0bee49725ffc69d2c3d2fce31e9780975f4b146554bab81e25e3a5d4c53706192e2e2f9800b0dad10ee70d843a931b48a481e9207131a48ca3e1cf2500221f0a5bbcf030436418a5a6cf25043644925a5c23f28364fec96d92d7106600d4ae5427b84f609e48444ac989522b9a560cac115c20e5c5644b49a14206047e24af384a215449fc4a059fbe0c747ec48c9adbe23224b1c3270ab9028604980a08e73399472f43ff87fe2812292d2f30e7214923ccc9630f3128f651e911295df164c2cdc59b04812bb6ac69419051925a6784918a92c7258c4b44abf81d603a48784ab7a1a643842fb90da801b437c8aa9163202a44e4896827900192a966e6914e954316d49284a97a05a17dc8274a6f81d603747f44a6d8bee434251ed0f50bee44720f5c1eb2b5510ce96289fd147e00f421983a51479297e70f8e0b0bee38ba51fd171229e27f48bf831d145b00f49ce4a2189562f72506c5b30b7223ea4dad1e7190a425a49cc939049626d2505c0f128012816ab28c3293df0cf4b288570920b300c8a340db920a036a4dbc4e3077526d647d8541153126965f38a3f266a28b24bcca2b147632c452e496386be0d6c793495b8706172c28696db2e8d210e91788431fcd254e0c18f7092732bbc2a08aec924f28647eb413b8276572a491c6210c6a18cc452429f853e34e2482c0e914d9228e0b983829067164cb75448780fe01ec24347dfa92a05e23e3d14520e63e7489b915304561cc23bbcc0b17fe30243e38c10845f057c3cd422d84065062113c22d044e08bc8f3477397121ca2203c407221205ec85947298e521d6e8ae906f0312436a394ce8d0df217dc77e818921c11be689e818921a511fe005847e8ddb5e7c1c043f5870600bc1a583f481630d2c05846e5a5164a9cac682ca8d77013c85f43818b2a16941c046918b2a16941c440b391462694059422f845e46fa347c6350c663ada23fc6c70d9a11fa328c103293d163603f807b090115ce964954e8abf013c37c455393fa10346f383f122de44fc2fb91688a93)) (q (ReplayFast.packedGroup 6 0x1e4c3ed8bec8e633954a75472984e61d2c353470d8b761914bc3470b8c92097430a46ed81120f0a36dc14902aa419a35bd0df031241d234cc0f92d6d1a2e3148412886310c4555466b8cd61a2a349c6990d2618e234dc08d2db11a5652c82b114c91a2ea01812c8cd70afc09646318a8e2f9a2ffc1dd0515078e0f197928beb060c0c28f7a8bc7092c57045bd958e24722d5cc1b025e2dc22d3c167082909ee2e1827a84870764121459f89ae384a2b9c65b268e1a2a28bc20b2e2513fe329941e893b49f437089a088e707dc27f447187a610e626b849c831b3e7c0c6907488635db4645442fad5e0f94645442b999a2f94b578b9683c70ae40f1440d802a0d841ad8d20880f03c42f143fd94422ee21fdca0506460c5c7f2437d9a3e3c3c0858e3686d7170c1b54379867a0ce4302436b8416185219ad0c7030648c2197ca131ffd0c6619c95f4860b005419183171da50bbe00a8d291c4e365c6fb8ed905bf0d743f542cf856a21da157c98713be0b6449f401782ca005a150c05700aa1e7a13fc649164d099e363826684f716ec47d426788ce00343688267001a335a133cbe9168631dc0f2c5bd1535078e1608acc810b2014042948e827706c494d874482630ad457a41159a3e05e2067c79907fd028668a8d0119f234243c68d0c80d716d417c40218b6a1e92006c02102e2003403585f30c4213dc2ca80212a66033cab580712ab6005402086270b3a169431986350c5a13d40508435086254f472a8177087624d437586f7080e200409885f707f9033e34e89ee81431b04b6886d708ce2782035c02102e2028400686350be600843198175022a01aa050c00d086a0aba035c3390b4e0f0c06793fe801b00840b8806b171617cc03580210dae0034177833d2c3e028404785cb0af204ec8b041df898626da0cac8b526ed046630b80af181903463b08306816317cc38740178b2e240c00b406b8d3a0036006802100d60ce42f989b72f220ddc1b5837105bd01ae0068b8b001a01ac2f9802101431b5c262817117f101ae00680210be61b5c33b806b086a056436085930b425dc420196f680d700840bb800d004217cc36b8175171605c4035409383ee07f44ea81bd231901ae0a187730862133439484c51002101c09883530bee07ec85d8e5920b60df4058400d804205c406880c301a200840068177028205c40ba869b08e6119c3388683094a046402b842f08725cbc34a94c90c7209d40358233098a02844b489d50126077c28b819526f1077e2fb832723be4b4c0298051237906563ac86eb05420c6490d40a193aa11ccb9782750872050434183fb032a0d4c21c842f0ce202840f181df0dee0794ad780bd126a4392119d5ed1199079621c842f06a612bc05b809718b9077e4c681df065d078e78d817f1e95077e1bd924c832b276c51f411981a2008400681710ee50346010800d02e210d408c8a5f01a204c6400840702f6060c2fb9102823300840ba8435028610c40068177028205c434d8683083e10ac394879f1002101c2fb813104ea27dc13f894d0062077c069943303c503466e98dc10bee36c2058c31d02310036363802102e205d42f9847106f20e6434d84730d0612944db83c30e1e2eac1bb836b06e212ec03c80d9252a10ec0e180b10f3e10bc21c819504ea04d426a832b001a5324061c2331c51003626a80d1001a030c0c28c7a832b222450686712e5e167c29a86ab100a1eec2fc89390bf902c634d8473047e1e7c2178439059e50cc0ca81352d42532401b85ab01610656b97859f27f5019e1258a64804317cc010806709ee13d42d285710dae2e2caf297910dda15ca067cbab1f2a02c41dd4067804217cc03396c10dad019e0108b8b08aa17cc36b86770d42019c133815d02da4f6c067833d2c3e5a3404781590af208ec2f5895b0b6a4b2442185f50c2e15d410682450c8609741038614819f19dc2f980cf086a1b0433581e4819f08ec13d8195259217fc067427b8d7e17bc067883284cf1154133949501a605e4015965c84cf19dc3cf843502b21b0424485930b420cd4bb881e5a59220ca0d1c8d5051d065635b88428277115435097550d7e07943cf4067804217cc5c597908043119c010869d0d8e1454033954f0dda042647692c880cf008436385150d361a74233867108e21a0c20f81950d460f6464c8067021210343188a3d02da058413d843508620c145138ab1027609d44fb82670bee068c4da413b9562028461c813b152e0c9c2fb919123ea477402989168d6f1d542fb823a832b008423984670ce211c40ca463182fe05ec6018435215d039e07389a88c57174c35b45dd8c6e0a322d8c14b13d902f607280bc8b2f05744b7455f8b762e622a9c95f11fd0d9e2dc83668aa307e470840df81d2037a288c2030a21147619987d4895f0d1cb1f449988da2442090c0f102410f561ea977a88cb1dd4a2e411981c6046214ac649052910ce2e886da881f1a8c45f424d8cf61fba09dcc39026247e2084c67108e2119c2398021032a04eca4a816d021210d43cf413b8d8e1a6c338802108e6119c5ff8471032a1a8c1ec806719321454341841f028205e40ae811304f610c421a8305049a103c2a9851d027609d4219440f84b2103c232820d0b2e316c1ce8c2c881f050c0a08259081e27dc098440f841a17dc2cb840f095a) (ReplayFast.packedGroup 6 0x10403894ea8903107ca894473801e13d427b8c7c88bb0fac44e438589ea5f0c47d42af9d06399c1158d5e85472acc00a429f89ea13dc4568cd11165068e00a8317063e3b2a007c1a3002a0b4415182af03461b4c1518173001e099c14f833902b6120400ec339002a0b442d29577063201e400e42af82e61a42151c00f03460a7c19c86d304ce22642c6848102b20a8c00a82d10d2205b4b4d868e8547003c13386d3034622642c68109053e068c27b84f9001e099cba68683002a01047128ecf1d0601c402983171d3a05449d58275175a371c0bd81811bea583c6af429f853e068c369801505a20e0400782a302e6103415783e309ea309449e893f11da4e6458a83fd010a29aa157c1692fad0a8e00a82d10702099c44c858d02110a7e14f8015153a068c27b84f9001e099cba68683008213d427d8e251d9e553c77280531d3a054423981c11c99068e0ba81a284cf11b413341a38b4a18cc0d1970902ee05c400782a309c6099c34e8339002a0b4427a84fb0da2070478283bb098612040ac812083bf3b9c7138e871da223046cb41a382ee05c400782a309c6099c19c82af0d862eac0ef81a2855f05dc0b8833909c60abc0d184b909a50abe271947506310a8e00a82d10b4a1654bb8817702e22a7414f84f709f2003c27282672e9a13d427d843b03823c1415180531da65eacbec894285470abc00a82d12ab61a0c02086e90eba010c1518a211d2e39bc2fb8ea0855f052c0a88d7e853f1a7400741a38c4e18b4240858d02b2248a007c00f02d2068a007c1a30da605c43ed845d0fde005416884f514be0e040b682af0212003a0d1c1a30da61c3a0d1c1a3070a1b4c31687dd002a0b441c08ac302f1068e36983850c5a1f7400a82d107024cdc34181731351048614f81210345229e0f781ed1cdd0e160ba86d30e1e1f6c0bb95390dea2a7400a82d10b4a16541c28a5f0fde1b4c27a8a19130a212c4ee893d109e229a54bc057152d2b0e99b92d9259238946fa817b1b8d2b0603f807907791fae00a8d971dbe37dc69483ef0fd52ace1f583f11b2126a696489a893c3005416885a50b2a2782558c015194255746f64a9d80e23acc70e4937802a13d449b897d05b226aa54bc055053d26de4db8014947b005402086e729d64dbc70e8dd72b8a341250cca3f0d060054020932d29d61e847118a3d26fd1bd637a8a1894bf005418f83211da928feab19568801f1a0c00a8edd1dae364c0078d26947b005416895349443005402086e90eba0a8c73797c125b91c3e3ed845dae421c3c22e4a19af7e39ba509c051009e36aa506c1f919d10ba630b80af05d1281629089ae940300ec78f49fd8c2e277c2a189e493b716742ca89da93ef01fc03e978293df27bc70781471b4527be0a281511b69257e192895e93db05444f649db886a276a055c0ab0b5d27b60a3815520e1279e4f38189030643524f3d06702fe415237cc8010df241924edc37913cd020e0419156939b3f5c50c9164936f0c5c1908ecc936b0f4c3fd49358ff60cdc20a4327864e0c94561400d801a11fa20cc61d0831110632d94db0d1910f64888be280cf019c56842358bc208d220dc441087a24d21b7c3d108350d461b7835093630f4422545c58cfe17121eec44700b60f724d6c61d0c4611224d4c0151b2637d4aa88edc9303185c0578981130a24e221bc437271d269601e803f2009263607892b09283014c02689411fc23e947ec8a011fc9000e11080028fcf1f9c298856a92df25bc8bc832122d125be192831f22d50ea61d4832512dd26268bc868722fd25e68a18687229116c62d8898912f11b6e0a986da832b19ec0ca497992f245424c3cf910bee3e824bcc14d02a240424b7c31f064e492a4afc31b064248f24adc617168e2bfcb578b0a92a7080c0dd494d8a8e153c57b494180a601347e04939864a544a49ac3311d81249e1e98416912f190c44b45e38bc62a1248ec477097a13aa48bc2d12969244666383e51729241663796af16f9087e2dc824b0412087a481ca7b2d5e292a466c513077d090e10a8242883318a420c46098c7a1a222c8c64707d10e3693088cd2441084e304934a839313bc2da863d0a8e1974bc088f5100a200c3e287bb0f665ab429185f92d4e1a240f682fb07460e340aa86e90b22544c399820f04260f940e448bf8b9622fa47fc6e3100e515245fc2eb117d23360949466917f1954b2548b98a9e513a031c34f069a018c01b48b596da0e745ba41ab8b6e06aa454c39d29e11f7631387dc911b19949cb4877838a2a72435d3990d4e170c47d48438a8e23d2419c2d110d50fce32483f284ff191c13f477585d622a2049c5510126466c0f991e08d6f1adc3ba9162834737dc0bd8dca833b20d40d1416b833a05aa40ad11102fe48b23f7c6210c665edc00a47e78662561449d409383f6024a3eec6210c6a18cc45c46ed81221bb23adc5cd0eb51dce3b990dd22be062483847db8c42189c34f47938f263e4a3b7c76f0fb6457a164c33305911f6e3b790dd03163e6a35bc7750d6d1f5620a83330ff51f1e19b893a8beb17d4aee47c391a604bc4be47a58f4a05fc5f547a5a20e06147c547758eea39e482f4793a1aa062c8a5478d80a601347cb477582fe05ec8584773a7c234d23b7c76f220a05f47e8476f82fe06147c447599faa42c40c091628eab))) (q (q (ReplayFast.packedGroup 6 0x399c0a8805101764b749f797c30446555415740bb8016005418b831f1d9e02ec76b4109801601b4021800f09ea13dc9e780fd05d23b9207ec00f25a901b6021800b001e18b427a84f70fba0ba403640a180160422036c06d0c5a002c3ee8043002a010427a859509ee3b947168ee100e20c841f5815318e626144768c6b259212aca5480a12a2621c420f87e11da5028627a84fb03d206bc1d5406d8016003c00a82d1014201b41c040a1801e01b4316800b0fba010c0848043001e18b400587dd023213dc27a84f91c4a3b7476b807102a60284add9327083e399c45389808143002c00a80430c5a1f740078617015e38941ae8d270c4e18cc0508c69089606cc6fa817d292a357a050c043001e185c057862d00161f7400a84f518e60d74693863f08c206cc99b93c918d5010e02180fd09d2003c4fb805b00ae002c3168db90fba047405083b302ea24dc38484ad004a008c00784f50e2626642a1898a81430474316800b0fba003c4fb805b00b2015c00a86270b3a0284aa981df08e60a4c1f594771061077e1828545002a01047708dd108ba3b4a08ecdb9001e27dc02d805900ae002c27b8ee51cce3b3c2308a0481fb010c005801505a20e040ef811d09be03f40f3835b1db1079e00784f509ee25444a385431289077e005801505a20e0400789f700b60c1402b854500b201043168db90fba24dc230817506b6554c76a8ecb08ba36fa0bac05b00ae003c4fb862d00161f746dc89370e12016427b8951128e05d4229947681fb015402d800b002a0b441c0800f13ee3b6c6b2835b0dfe24ba021c0fd09d2010a07ec04309ee13e4280804301fa137c71341a3801e13dc27a83ff18620b5c61b40fd9c7e077c005801505a20e04021863309ea13e431081e70346118c23a86d507c601c400a80fd081a0d6ca8d8ded02f60e2a07ec00b002a0b44aad83811db2003c27a84f701fa0ffc77341a380160054168838103be38fc0f38ee70b4a18cc24d86d50345079e26f804281fb003c00a84f509ee0d6c07e8c31186e1e2416b876d25f23b4a0efc043023b137c08e40438daa010a0bac00f09ea13dcaa540fd86b60eb2021c17509c203f4021862d00161f742d284f50b2a13e40ef8173075d077e2d286330016126c00784f709ea15c431687dd03463b9a0bac0fd001e13dc27a85710c5a002c3ee801505a20e04aad817505ee077c0d18e2d1dc23b6c03883eb06b6303c6088c131262305431e865d0ba2148c3e087c50f721fdc28189cf2d4d077e00585a509ee13e495b831282eb002c00a82d1070203f400784f709ea15c431687dd11da068c7168ee11db63b4c0ba83eb02a60d6c161841f2a19068e00784f508e621bc25684a9183d05d600a82d12ab6002c1c0862d0fba13dc7168ee11db63b4c03883eb06b60b0c6088c0905b60c043958787075103f607e84e1023b002c77140fd8016003c27b84f50ae23b9431687dd0d9a079c7128edd02a60054190804305a20e04437811d1b8e03f402782f709c633f40f88ccf19b50476316800b0fba4b6207ec00b001e13dc27a85711dca189c319844b08c2327a021c00f09ee13d42b8862d00161f7402182a308e603f42708ee681fb003c27b84f50ae218b400587dd00860a8c239801505a20e042758edb06b6303c60a8c1311da1c140f384cb0eed010e00784f709ea15c4316800b0fba005476e8ee51b260fbc239400b80860b7c007807b00f201fc07e848909860ef42ca859d001e010c4fb82df01fa1814007807b00fe122436b800b13d503f602182df023a03f4365812180f201fc1e140fd85be010c07e8db90242125c2674121952e010a08ec04305be003c4fb817509cd03f600789f700b6015c313863309ea13dc9a984872a3a26e44d589af0a863b9a050cdb9001e27dc02d805709ea13dc4d989fb14120b5c384404382ea03f405082df002a0b442ce84f50b2a0474302817702e25af4782812107c602ec02181de8243028416f811d2d7a05dc07e801505a213d478281710b4a18ccb8485950b3a181400784c506a60ec409087eb279e05641db411d801e189c2ce86c10dad03f6007806d01420b7c2d286332e1205dc0b889e107c60bba066c00f0ead02860ba84f509f6070405082df019a05dc0b8800f002a0b44313859d0c6618d431684f50b2a188478280fd06f218144ed88a5063212ec09040fd801e1b5c006817100862d0a050c2df001e0334a9780150082189c31986350c5a13d427b8621067a15c4bc189db03d24f3c10182010a8a27bc50983e302ee05c426188a50632068c373936f01425b846f0840902fe1fd2066c2df002a0b4427a84fb0b1a05dc0b880fd09ce02ec4db81c108763c1408e835309760a7c5fa84fb09ea0704007804302fe03346fe429f802a0b446c18d172f2a3ab4a4b411d887626dc51f84a507761b2c0f3829f001e010c0bf82b9023a2c3a14fc01505a2360cbca8ead053e34f2273c17701fa28fc0b887ef14be10ec273458d85be003c3f7806d14be278424b81772a72050451f86f509cf003cbb1898514790b7e27384e502ea0b7a050cab101410b7e0b88a3f02ee12fc52f801505a213d427d8a9d038238fc36a86f51e0a138c16f8193000e5e9cbea871926de02dc05a821b2f990b7e00a84731db6366c69682df1bf911ce00784f509ee31fc23944e3802a) (ReplayFast.packedGroup 6 0x284224bc1530b0d123e1338488891b0cec49d448787a21f5223ac33307010e16162926883730e142e381b888e704cc33f846908910b3e1679222858721247be400f8586003a178c50929aa384c1784461825e0f6a22ec4570c2d11662a3854117dd115e057827e88ab0bec2a6947080eb01d4275421d8b864a1c39b821c889b015c9d6444b872a1e0ca24427f979e09fc593444587460e849b4427fa92252bc3fe926504fe31e415c844484ff5244a5787fd253609fc226825d14fe082c9fe861516fe0574225444d84ba5244635815f04fe18541058a7e8897310ca4886790d962fe463b8c690d8e32c4a57861715be20142f787c52d5631d49ac81ab09763032222d31d188510f640e843b85d6130ca0744378b6e5a3a21ac5d1108510ce2178c1b0d9a3062217cc010bbe2edc15c801514cd103611884ea88130ae4203c78510ca1ff4940440191d202aa1fbc6710ca60f4417443f38c92141c94443e98cca4bec1e692a887bb037cb3343d5a5124e1445c43c58c3e18bc20b43c186e60da417742cf8842486215dc63d29e90ace32387cc84930aec2de42138c4a0a3203ac2310d9201d425f821307aa0b6c2528bd3170a4d545424213842601d41ea84bf09820924be74213896a01d41ea84bf087a31c203ac3d5096a12fc26084a500ea0f1416783c117060acc10943c1ad5e2dac9848b7284272a0c6228c150b86082c10942cf976a4c245e1407587aa12d425f84c1094a0b3c03a96f92ea101d61e5864700ea0f043f9890280eb0f2cb7c80752ebe2d9a167c647059e0f7432d86ad0ffa4994a1a944d05722d7a1e0c3c11606184c333894b14ad0f765f08b9307d22a4a1eac6cf04610b3e2e185c114d109869df8c5084631b3411884b5097e130413082cf184231b4b7287fd24ca1b4c555865b26923142167c261046212d425f86d3094a15a43e687fd24ca5c2cbae82b917c1098611884b5097e13042528c2318e2274c4eb8cc50b825b9440287bb17c6136c3698911198e09d41308c930cfe0f546608c532d1e14fc1b68aeb059e2cf21ead6e510061ecc40287c50c8e170427785d10cba151c3df977d08665a9ca7981ef08ae11641d383c707e655fa130c2752dca1ff494d88030f661e4441b87af2cc214fc2ac854719820db457582b5059e0984a504231897e130425283d504620f741e5848f16061b4c5df43dd849208c611886d301764bd45e88aab057251621eac4bf0982129436982db07aa092461f8bc10f9a057c3fe931f0922301a1eac2db182e2f4c9e9815f07a90f6e33094508463304c5da815f0041011e0af864704ba1ab402387fd0b1e08c21eac7fd263e124462343c5920a2f320e0c1c115550ede1e8844480eb2de46228bc90b2229ea005c00b00e902ae00580aa8763002c21b43af80161a4a1bec00b06f90eae00595a88753002c4ff438b80162b8a1c2c00b07ed0e06005840686f3002c44a436180161f4a1a8c00b11c10cbe0058c988643002cb09431f80161002089c00b02250c6600595da862f002ca5143138016532205cc00b01710b4e00582d2860b002c3f641078016041a177c00b0b5d0ba6005863885bf04d41ee42db8c7a191c64642d783e2544a157c13f027a00ac04480d2837f0b9c0df42a38c7a223214fc7b52bb10a762b1844a8533042ca0694ed02710a4e5b796af1779090e86c90db06ba3c52119d3d90921079e781906f06ba41aa0efd05906ba3c020e0cb81085e2f420d9d0cb230506be1b68be683471abc1ed41758b420d3c4588536824f0cbc80a411d97960e745e0411982321e9486f818b1f3d04663d29162821318dc119401d897a007207ec6290bb903460528350819b17b412140bb89564bd43ec860706861844a12848c8143544446440738cc20a62038c1f913f101b61e28918808700d41ea401d8b96235a00ac5c31015003e1f5878e8017003c00a82d109ea13dc27d800b00fa016402d89f7003a5f8471689f5037e129a00ec00b001e010c27a84f713fa003c00589f700ae01546e881811ac9004e06886dc8017010c005800f002a0b44036801307020ce4b4d88a1003a056cae6401d8016004c00a82d12d3601b41c083390d22010c0078899091205640b6868e802701c4009804301760284036800b003a2262009c0bb002614fc2ce859500e2103430281a280e3002c02180bb014205cc44c4013817601b4021800b001e005427d84f902120f8c44c80fd0672346c0668e2d00e2048c01b80972a4234b41b080b70dee1db40398ee72a5e10d474583052a7a149c0094073802a01cc0a282db1ba20b0c0938ed2819b010c07e80cd089903f6036800b021222640ad83e30176010c007801509f613e408c8e2d1c3a033419e80fd12760c7c1ad8a9d03d2080c7028e0f1c0201440918037012e05cc68296e1002651b414e8a728233002c44c83e3002a0b4427b84fb09f20464aad8edb024600dc04b81731a5a1dac16185011da50466005889901fa07a41018173081a003c00a84f50c2e24f46128a6b162a5f0414e81b11c12391a084c0bb00da010c0078455279e03f408492b51db50426007801506b6046205dc00b021222640b9800b00da042444c815b01763b9427a84fb0382002c00a82d12f320e1205dc00b1c4a01c40078015008213d427b8571019a0cf407e8e830be624ec0f482031d3a)) (q (ReplayFast.packedGroup 6 0xb445078859261227d49ee894683e3016c02b81f1098e0f444e089c683e3175455089b8830f005c0148167030e26f44dc897d1236203c37094731081061e00b802902ce04ac2638199030e283c4e396f9131d061e02d80592c32217c29f85ed030d06664ec8851133d061e00b84c70096015402b8187104626644bf88790cb60d142da863d01960b041368525290a3dac1d084e6830f061c32d891b10261eec108887d06ce21120c3c9d109525de20b3d501099626ba095c4df00b6015c4d98a091556132c26389c1143a272c1e8865b0422264a014c6cd005228749df880f0dc2216c94488b680531b34014812a828b19942ea864710c21e2c492412b944a4efc40786e1018a4a2443040298baa005c36684df025600a42298aa1133d04ae02d805500ae430c7bd838f217900a600b86cd2e8217540148aa1118500a602a8057005221a494488050f7a22e450382dd12aa0e7473e4029a77e08944074017802e1b3401440e1859e428a014c0170052240402b80550eb20ac415a88cf2d0e21d2014c0170052540402d805500ae27144f28883134e0c041618fe3025e032c46f9687110100a600b950100b6279409589a706020384926893f27960e7401486168257016c02b8677089a4ddcb5d827f10a227aa070c3532a022794414805500b6015c1618345091601641e683010cd23f8c8e8924d01c2061ca8187ab0f521b8c3e28797100e1f94212853f065207c4095961713be1e249e883ad18160acc13f412baa0227943f284fd2eb627f4014c6c313d5005e15d80170052051409589f2828b00a44f98029134e005c15d9309005201ec02d805900ae01fc2268145094a4c1c0b3848917fe19c4b0c9353078e18dc11b82910cce198c4714167894a015402b85df068a130c41f89510b2e26ea0a2c5150053005c15d834500b6016402a80570052059c226960d0a02114427292550952267c41189990c7a196c48d82c3105a20444078a6f028a05ec3d993030d1a1a2424a853f079e58640c1898f08aa140c24d91d082cf016c025805500ae26f44129309085e0b0c2609255095225f441684eb123a29bc0a28451137218f432d891b10221ecc346868903fa14fc9e889ab0aaa53aa014c017057600a436a80170576015402d80570586059c50e88c30c9212fc92a84ab12aa0f8c02c802700fa01fc369882d09d62894537814508a2064ca038719142e1c0c2169047081659c429c88bf0af5059e014899f0daa1acc2da8a1c82575cec252851480530d1402a8057277e0f3440793030b2e125200bc05b00ae005c014812b133e25fc42b83d91332113c33f89072d5e234a095c44d08c6059a014c017057600a409581678a0e2712095c2bb002e00a402d805900aa015c25f816713b2209c4d193bf0cca2044161812b025e13ac416845108ee29bc0c089d11ac23ec47f1863d299a108c21f81990fd1059e02d82bb00aa12fc92a8e132b46150423b86c50a4e200c3fe87b324ca114402d804b00aa015c2a28955137a289432f835b0c7a1a3430482c3105a0e6c1af839f03fa060434c8ef502ce411a2a2c2b92639149e709852712aa1704a5788c28a4f12fcad1854102ba149a2a0c4bf09d5149e9a186c486b7015402d805705863fa4926885508425b5c7f5402980b600a402a805700fe09fc4cf897f12fa12d49df9255101e0b0c3e1927d0dc2149c17689330ace0d041ad94d304da263c93088788a4f541441e815d0ffe241a242c8570911005e15d80172ec627cc4e28857134e4efc40786e12dca24fc25d8514802f0aec242805500ae00940118016890b0f8c03d805b00aa01fc25a9255095a12144aa86d329fe59d2242c05b00aa12d492a84ad0a4e0f8c275807b00fe1b4c242452780b6015cb06844d07b2538c362844f12a25abc33f88ca8a47172cb6d42bb804a008c013802912f6259c15d89610a461b5497545238a4614844ae4523896a015402b844d29c6118c4978959095a20e215dc05b12f6016402b86d512e216d4290895d2c1a11344bb845108c6196c4ac84a905765df429f961912d91486b80880f0dc2495c44f450789721452281c05900aa14847d8838f23a91406231844c89f7016c02c85e52c41071e2a3805900ae071ca028779211908f632a823c89ef428c0bd90fc88b311645f3444b9012495a1cac64f2d990d962f08b4485ef17541a0839d072909b62ef80cb0895033606b887a81934f0425588fe818b2c3c30b80c516761b341548b5a818b185c97f8617096a2c3c0628b330e825392062c617161e1b54555826d1632032417b8665117a22ecb9c8b21067e0ae41ce94f10d722d4c06280cb019a2aea17bcb2b2dca1ff4932970084db032430b950502ba4d1497f40c98c2e13242638b5b16662c849df880f0dc2032458c8a4309ee0f4ca398b2a8193185c2648b5b1642131c59993bf101e1b84b728b2b0682170440987bb0f061dfc2ef84df096a1b545558b0f073a17f42fc826d057253c41ca853f03f60bdc00a8b530196032455d94e128360d9416884a689f311e45fb44f7a6ca1d0458744f5888e26b41e896b5281d139e0a880e911f1011663180451cf909260fc81fd0bf5068e0d1824889c744f47d9817d21d9133e04294ae898b1b1c30b424da672077493085ed2916085c184824d11aa04d491044a78c3a1a2a24dc1ef04fa) (q (ReplayFast.packedGroup 6 0x2f9c33a81ab0ea61fdc14282892c6109f620f96870992185c4908be908fe0e445f396472c724984312935684ef0924565426d8182009a124c6cd15a21b5456685d30b6a4944124424d897e4c4a124cacf0da62b2a11bc3c909de19a43ca42118c3a578a08fc11f018907c60ff828a8333066460b81eb8d9a09fa0e4c6630529071e15c80148367304c3658c1703332c4c2048bb482cf09fc0b386cd18e1065636a8230830f0ae42be4167979a102459241498c86196c5ce41458a5e5e02095c0f106090486133810982b20ea2077c31706250386107870a802f005c12640df802e1dd2066c01706f902ce00b81088143005c0f54095802e0282041c017016501fe00b88e680fb005c1a8407b802e236a00ec017003901e600b82e480d7005c46a4069802e234202dc017081d016600b88ba80af005c1da4055802e127a025c017115500de00b93308053005c01b4027802e0252012d4ef25cd008e2ea81c8802f01a400b86d5004d005e0148027002e01e4011807f077e0094445897109c20332012c0290b6a174c00b8399004a19943ec88130f7617f4025805510e9012e00b80290b6a174c1cc80250cca1f6440987bb0bfa012c02ac24b004e1b4c430806b0051012e01386d3002e138401485b50ba60e6401286650fb2204c3dd85f90a7e1f1402d8059111e5aac2a78887110a14ec9e8862910f2520cbb0887c804b009c0128029002e0e6402a805709c21b543698ba7136626e42e985b52e16204c3dd85f90d0e58aa013c079002e01fc01386d10785009e01289a70052009c4e28017073201e403f83c312ce0d14a69812113c9009e22e802500521abc0414025802e038402d80570096111c03d807f004a01f424240258052005c012933b289a279406f88de804b271402d80570096111c2288029004a008c0138811101e4bd43d992a5127e09fc41f83d1098620740ca865b0c7a1824b8b89fc809703bc025815d00524d0c48a40ef8096009401184c702c9012e00b80e100521abc02594ab09a9038627484e10899037e03c807f09f60f0a03ec01700f201fc70983bc805304ac014801701be138402d805709d2111c4de805500fa2764709899f0366114c077407d8052037c00b897b0766287424581990052037c00b83b312f613a4270839900fa1a0c077407d80b6015c22389bd068a28745128391142e2894461805b00ae111c4de805900fa01fc070829711ee19f4b4882910af618dc9f840e180b6015c070412b802e01e403f83bf0daa037a090c05b00b2180ca7d40df93e600a636686cb005102ee0b4932e8107005c03c807f0b3e0ef2025cac1002d00a609080178052020c26280170052012a041c0290106016402a823f00f61a0c03f86d700f201f456d95010c7a02ec4f589e511be071c44040bb80fa1a0c36b950100ae3ae2041c029002e1b2c025c51500960a82034c05900aa08fa025c02500461d7a014c0170052020c369812b0176012c0c388a912ed012e36980690b6a4cec40887b310261eec3e284df0096015402b80df0c7a5aac3e896a70a8e59dc41082fd13da4fa41ee971a81bf107c369933b10261f144bb814513a226644a8975b267e280a034d33b10221e5c40987c5101e1764331804b254a0f34290834500d20c04b5594d30a960fa4214882b0292111205dc0170052020c369812b09be136c06f80bb03e1037e03e80290a3e005c04186d300fe04ac2f985790b6a4cec40887b310261eec3e2866309be012c02a805702ce18f43e896a70a8e59dc4f686892e36037c108831b098e2574412838f11f2261a108c04b00aa209c4b082fb11f20e3c7d041f18b6a4cec40887b310261eec3e2880f0cc6012c02a8057254a07c44a8892f103e18f43e896a70a8e59dc17d89ed27d21a2406f951283e34cec40792a510261ef40c38999018a19244dc805b00ae20641e893dd0826245c50141878b6a1764928412b8052020c36a812a82cf274426389b882571764331891f052a22da041c6d30d9a00a436a8a25143a151c03e851f00fe15e44618083052e20d447b408380aa015c04140298daa1b4c014896d2a0225ec4bb897100d7174c5504029805201ac3668a170bbe1b4c36a8a0f15422822035c0172a0201ac07786d3025623bc2ef8861072e2492095c05b24c2223c492899710c103be3698a2480d7540426f84db00b6016436a806b24c25a4429f80ef143a224c31e88f106ce21a2077c6d500b2016cb1085cf0b421a0c03e807f2d2215ec29f926100ae04ac07789c08257246c40887b310261eec095890b123e1fe42da89072d1e061a095c91b101e49f4095888b118a22da095c91b101e1b8440887b310261eec32d8275009618f42da8609295e15ccb8d814904920e8c1d0881b2afd01ae36a950100b60164095853f2c32586c0b388f711d621b403588c682cf059cb57812f1215061e95388fc82cf059c495412b8daa540426f805b00ae04ac26389c110be0f1c1e885cf03e2196c0c388d90422234a0f8c1991439061e31e86610d62204402c80550ae609dc13e87e91a860604701412baa0204ac47b88eb0bbe2a82095c12b02cf5abc09789bc825724ac48f863d290a0a5c44d40298daa1b4c00b80290256061c26f8167046e136c0f8423780b6015c50b89bd07a227020f8c16703e2122c26c805b00ae20641e8940f1382) (ReplayFast.packedGroup 6 0x14496c840b029e381c072814a829f055c08180e3029d05ae0bf8eaa829f054427984ef03261c5c3788137839a09d409b414b9c5638840aa80bc81f7102c96c40f989d203ce205815b091e1a9206ece8f1b6e013c05ec32900dd02966e7817b030237ecb078d628147013c01d84f309e20b0a040c15102a63a62037c1fd2a620aca017c31d09e213bc7478ebb05661f243b083070596107cad28db68037361467b801b00de35f46bc95b71b12014c01d833309e213bc27680e503f200bc6c78d6f02a202046b9948d1b320c7403b877b0f620c1c2ad855d083e17cc34188cc810305440178d8f03f20394adb8d8900a60ccc176803505ea0b2401d84f309da086c0da87210e461c94378873d0dce1bdc128831d00be36646b595ff0a1a02046b381831b0102061118ced014635dc040885d050e0ba2051c4f309de073413a957a805f07e407295b71b12014c01d84f309da0c6c0aa86e700ee1c8c3d882b31b32523401781b51ae501be67b8d7900de35ba04ec04f0842004a037c35301ba4dbc38c8d7d01ca05440c9401b99ee01bc0798d890146006c05e8d8f05c60d4c01d8ced1afa35e4072809d1b3214ac1e09415031e05ac052409d82aa0ca415987b100ee3654027809c817b02f46be40a380de03cc6c482e3014502960528d7281e701bc1b4837306a633dc00d803b09de13b40298d6f01c635f40a880f31b320c740fe80770dce1ec49b782b30ab6573c6c785f31a5e13a43b340f385d635f40a880e300a600ec0798d8f063623e46bc40f386a635e40fc80a51ae6080cafd40dd8726573c6b5960f1a5d034611581ca814b13cc27680a4817b07e46bc40a5843606d439286f7017901be67b8d79003600ec19980e500de366405280dd01e603446c440f383f60efc18e805309de13b42f9855b0f6201dc6be81511add037600d806f014a366401d80f11ade34bc02680d11b120c742738d7c81a30b14a0a8463090d02960378d9901a235cc10d80a481a30eec0378d9903f6039400d8333077a022ca0c80d1006a06fa068c333077a03c4697804d1ade17cc01d8ced09de13b4a95865501a2362418e855b0f6201dc0a88d7c81a30b341d88486814b07ec07284ef09da0eec2f980a50ab61dc439f8256814b0ca418e8d8f1b120b14051d59b1b2901be0178d6f09e613b42888d7303e606d407287230e4a1cf437b82512abe02d41118d6b0132282c697401b9ade100c25f8d8f06e205c46b58d7902a6038c01d806f1b3207ec00d8d890ade05f4697409da4d2359a037c603077500be10d85111ae5006e029832909de13b437487a72b8e156a004c00902e65254697816d1ad605f46b740098012006c1f181b88037006c0b68de8803738540be802e801705ec6f4400981a200240058ebb01f205b46f4801b1a9a0ce46788ec309ba0e0200dc0fb007a13cc278814a801700f427984f1029e05b46f480fb001601bc72e80510036025c04e95c31a9901be0378eb5029e03ec08d87070f6a107c9598ec705663a3a037c0fb029e00f427984f100a6006c04e802fa92a3532005c14f02da37a407d811b0e0e1ed438086f104ea002c72e8e8f036e0acc7208ec70336254a005c4f309de07340f68e728013034420f806f037252541dc8451029e0b1c2528117078a0dd40178097014a028ca95865506ea54ac0a7816d007a13cc278800b02ee505407980090036014c0268d508013053c01e800901f6375469b8dfb01ba1bea079c03d09e613c40a68de301f6006a005c37501e606a40058504829b01346a4400b8016574a068c0d100de03e401e84f309e205b46f480fb292a35340a5c04d013a006a07cc14b1c2901be1998375077200bc0158097013e0bb4079837502da0ccc01e84f309e20534037801b01f203ec6ce8def02b25484231813880df014c0268d5900de35420a6c14b029a38320bbcad91bb234fc0be8dfe81a3053c06882c702ee3afa163c16d02ee37cc07d82c707710b3e0f981b4858f00f427984f1012e027c00d804d1ab903460688e1502da37a40be8d4d013e570a068c0d1037314b428e40d186ea0ccc16784a508a2045c068852901e60dd40b68cd5094a0f1419984ef09da06e42f385e50d9e0b1c24382e7185e12ac65d42c78b0a15fc2778ca924a2329a068c37506660b1c3fd83d301a10b3e08b8975094a114420a827e859713c42778421060d0b0e04d81010db1004e27884ef0636004a15dc2c50a564f5cadf8531034258b417741b783ea06dca539604853f1a1c194829f056506de27984ed04d606da159c4ef09da1a1c0fe83290ab908c62f982308543172480542958f2605fc0c28f84851311b420641ab851212a40d5829502be2f2a14ac891051106ae14481ab28790a469d7820904ed0a2627e808681ff03fc07d84928037006cab0428584ba1d12023c4a9008d06ae37188072ecd01fe366807f17aa19dc2f783530d8e1b2cb818617178a2fa41fe863d03565caa03fc6cd098a1a0c366845d0d9a4f2c03f8bdc84fb192431e80c4835716dc3dd81ab0c625a3a03fc07f0d9a2f1203fc07f0d9a5c0c5ea407f8d960d0436384b906a609f403f81d98d9a2fa203fc41f068212e42f7839d050a132403f96fb27aa4c5c0ec8be724be0c041c890c1025e2d9a0ecc67503b20b2a142c39d0682185c5858b610cbe0e4414b8949025e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c35d936f216a567c78640dd81ea091401381a303d220e47a680dd008a037c07340cf8be615c4067918a80eb131c0fd84b52c7613a426383d929a2111c2d1807483f717cc25a81f5898e538ca72957b08be4bda024c6a90d56182c306858300920aaa0f7c67f065d07b64c4914e8227153c08941d580fe09da0e6d31f079a5dd42c586ee837f097c15881be839721943a783da837f0f349469775079a0ab2012c5b5004905f63c9829521f205f47df41b9867a0cec20641b7954a37941fa85f71ad2483a0dac9e721f259e48a5419b830a05fc7c14181a3d23eec0c2914682d717cca0841518be610320a7c2bf05722d720a6c2b108c1052e0658bc6828f2a7c09dc61714a65abc52e413780c6128a095c13702562e9209bc1370d962e8209bcb97026e1b345d241378ba623ec0e38b6282572d8c2048b00822752eca04410387a20de2080c5f30dd903ee10b838b0642091207cc263246903ce70989b481d329b484c40e3a2b2242485340df8f3e03740b483f1054103768538fcb03024562068c02b006219fc16f40bda7a20bac2e592a707120cec7ca40b584161c2a04ed58d013902963f18417082a08f429a40a38692037c23e93e6813b14f4adc85368133097409d94ce812b13b4324825d07921bbc14240778caa10f2037c64304dd0196367828880bf0cdc178405187a211ca026c6a3012900e623d847d004d00de15c82c104ed00be15f82b11621006e0868b6480271874109400b88c613d2004c11302c90006004801b001600bc0008e6d009a344c70681570072352407880370406004c71c403980a2039427984ef013202d437b87250e5e017c71c94b10072395a02fc4f309da0b3a028c21b00a101367068db3009a39b2028d6011c7101360268d130027004c0b48de2809b05a40bd96011bb100e60f680d0802713cc27681f30436531402f4001805e00040098e0709e613b40fc8d0301ba58046ff821b036a530c8ca401382a2004c67d810302ae343c02680391a161f1c0788cf302d205f467f404d8de21c5c12a403983f20142009c1510076038c01c804d00ca01bc72981ef002639dc1c28e8480df054412a87170e321bc49b7806f02d2377402f83931c620d4c288406f83f2055c081805189e613bc09b401380a213cc277831b00261ba420f873304a61942032c0391b5236b40f78cef0076054427984ef04aa05dc38b8dbb0de20b1429581cb27ae088c115812b1a650136a58809d009a36b4a588da5013a13cc276821b036a1c9437b955f02d23672026c0e309e613b40ab87c701e201340b48065043606d439286f72abe39ac69b40659a8a05f46ef404d82ae1f1c07894b11a7e05f403240398072102c0b4816b1bdd00e619d803901e6013201cc039009b4b646e1403989ba4b646e44001805e013401c800102f605a46ee4001800200ba032c1691bb10006a58800100720274032806f09e613b410d81b50e461c6403b409d83ea07e471a406f830638f201cc04d0002380ca588dff03ea381ca588dff09e613b410d81b50e42028c06e40019a06013468582010002348c0ad88f302d200e2000c04d1a1652c468381f5007e343c675814701d202740008d1d04ea0aea000c4f109de01bc68e831b013a1084000871080df0b1429885a2809b051c02686f10e2e01bc05282551a0502960268733014a02f406ec1691ba902f601d804f09e613c404d81010dbd029602686f10e2e01de0a3825480df381c032c17b02d2377a017cd19005e39ca026c1ef00c900be70a8e8f005e36dc0b48de902960132032c4f309de330a017c15700de3a3c02687170e321bc49b7802e809b054412a402f9d1e07e419d84f309de017c72082032b1a009c72e80f1039608ac6a6400b8012006c0328e73005e3aec005804d1b6d01be0b48de8809b337c761400b9c2a05a4005402f9c2a3b1c74781530652114468c80e500760acc037802f01ba1f2c028804d1d6a055c9b78e5d1a9a0cb4078802727b607fc6f4805f1c81019600480771a56343c0528d131a0603a403240a58666002400d80f91a4501de19980090036029405e807701f23a62040d36f0f9501de228833302ae39b474f8e0d065207ec0408077004e03c46a488e50e3a03ea03bce0d01ca07ec2288081065200ec27784ed00ee156c2f980fb0e321c6c9b7849706f6001c0a68e93016e0d4c1bf40fb9c1a1144040825480ef1ec403b805300a23a4c72b8cb703aa4b3205ec0fb0179052e051871681f700ec7368e9f1b661b6c70680e503f60ca402786dd014606046f1960f1a9102f619980bd01e605a426e84f71c1902f66e18e2102d2066a052c009003602f405280fb08a200ec70380e51b42013c0a540a581f6038c03280a481f703ec0b4814f1b86066e0bd8dee829f0ccc07c40fb807605a46ea92c51c56381c7108da10136028c072840b009e051c37986dd016e0c741a995b71c3102f607d80bd066603e471040bd829e055c01d833302aa05a46ea8e2b1c0e0acc07287cb017a4dbc0268ca11a76086c0788dff03fe009a0bbc0530636139a07dc14f02d203ec0bb815101c6064c38c871b26de1dc40cd82b31bf6017cac68e4e833737bc02f958d1c9105de0a880e3007639fc74480bd00a60a7c6a78e76829f053c7298e6901ca380c03280fb1cc501960a882b300ca064a0a7c9d50076) (ReplayFast.packedGroup 6 0x170c105827316622ce45a88b1f09de176c3f28345101909ce2e18117251606a4324825d0e51083e5208aa714f22a24324825d04e61d243f241078986260a013c3d1004d02f626180bc804f19542e5928b27a20bac261843b04060cf41b7846708d21044013867b01820e242d4834b068e01f40834191841e0b0466c81910cb6508a067c25d0c86033a159d415006a18942cd964a855b057410e416f82de169a150ccc11552266c643419d8cfe171422783090339085e32d8665047107ce0f98216853f2ddc83242919386057c48941958be6065207aca6516220a445f84081a4120c9490340778c521874bd6841880ab135c02a4075810201dc64682db0daa2aac2da819517fa2abc10592871006031412e870b02ba01d414f8cc701ea08e49ac839519cd0a7e5578bfd018a1b5455585b504160a660af870a80eb01dc16d807481031b545558081155d01de36a8aab17fa031403b86fd15f901de5fe86d51556031492b88050f761ff412e827d07c616d4511829917622abc105808506d6338c15095f119ce19f42f6836d0a7e01dc14f8c4080ef01dc04e42a182ba0cfc66a8cc7068a319a14cc299155d0a7e21b8c6685332ff413e970c852b0f24b8a4293897212cc0b4843884db09b400e4289a59a152414c42858b5a00c401a963d0a1e05d211ac5a10b5a19fc227844908d64eccba98c3c843f012c9b2421d897211c210bc21b04dd082601f8a0083ef2ad45858b47132e28ea0d6c081145e07dc5314195832a1b5a040c219050a16e404080c519622ff2040c2c1018a08242eb824b0b724a243249633100a4dd410e87350e761eec3078663035a087c11a83670bfa085c040428584ee08641348afc8103573c040896284d3174c0e34239951608646578bd9038e086465785df1899089615c879a84331b3430b41f78dfa03120cdc4e30336434c271819b03163e420f7c219178208945ae81ef177a1b445df863d0cb607dc5f38bb30bbe08e49ae85610b762eea0fbc2191782176410c8bc103de2ef43688bbf0c7a196c0fb42398cfa0db43c095df047209da0f7c21917822c1c32485d30b6a08945ae8c8926ba18ac219866303de00da131c65b121908965d98225160d07de0fb935c844b192410c8bc10cce07dcba542198d9a2ee20fbc5c314b507d607a800a83df005c5f341138d8e117207fc1ef001503eeba58bc681a32ff45fd80ff16d100ae019802b026a0672057c5e90b8e03ea028cbdb02262fb40288bd3095212b45f194e3178101465e5811317da12942f9868317b6118c0fa8bc109562f8c057976b098e19fc0f7834d00a24c8406894ed0caa09342d192c30d3605d20facbed17b64f745f88b1107aa2992089c6830be61b5c31e87cd10061ecc40287bb0f8a2f2c2ea8bdb02262f8c1ec800b29c6131c33f8bc1133a10dc9918be70a7e0db403341138c7a1f343fe931f100a1eec5e585d50b6a2f6c1a281f52d4610dc5e081130c7a1f3440293dd17e25ca4134821914c907d631e87cd100a1e0c5e58bdb0a9e2fc405781f503ee4f7408e93ba83ef18f43e687fd263e044e9c38bd2815f2da40578bd301ff03fc58840af8b6a2f6c057800b0d662f8a07fc0ff097e2fb207fc0ff052e096c13140ff81fe1144112889681ff045c2da8661052e192420a82d101fe2f04175811317e103fe32497810e96045c20a82d107c616d4330864912525e04037880510061ff430081f70efe1ecc98f854f112e2fc432a892717c60d0c255836301fe0e9cac54225844a1fc204accd317da326c6668b470cd20252137c0e526f9098e53283f3162104de09a83d90946590c09b425f8f9e4fd435b42578b8604ae52986cd0daa1b4c52c8a5514ae18f42e985b50256293c32f935c8257294c0058a5104ae12a452684ab14924f7409586cd0daa1b4c52c8a570e0a295212bc25f14b2095c52a85b514a6098c527800b14a24a3c525426384be296412b8a5514a6292cbbc93bf14a2204c407877f0dc21f34562863b0c7a191c47d8a57149a028c23b83d309622924419841284bf1b3452942578d9629645198409148d044625b8110813b195404e425385522cda0d5c1ab169d09462f780fa820f041cad082e883ab07545dc423d8b5a16841a7834d288e01ac03183e105d108aebfa85c1187e028e25b80a2814312e41b0826504c60282100c2010f6d085e10487350efa087a109c1b10f7a1cd4a2781e10a7e0db413b4201836216fc326820b04ba1d943b187bd0e6a1d1c93a93af2eca15dc139832303f228b204ed28b2d2a02720d7c53f0a8606ba0ffd26517221bba06ec25d04160374a6741fd842a511a0fdc337282507bea7284c700d207ba0fac53f0a8e06bc1244125824a015a0e0d4532b4a05e20d1c7b30e8e58c4b2f806e809f013c337916b07da4032088c34905ba02f207ac4c72ed6590c02c40df86821eb4b7240dd83120aaa067c65f079a59ccbba40698c6e098c088806880eb2ec4557970d17f9013e33783eb07e24042005c4b500161b540fa400b896a131c02794e32d92002c36686d5025a19ac0e08431155650ac3208b9b0525013e26394e303f65b24b3184b52ed60164005807509d611ac23786cd0a9216842d685992c7617cc351816902da0cac0a1814101ba4ec4200948b048215ac186871f0a32018404980cf03261cc438c8053009e)) (q (ReplayFast.packedGroup 6 0x6e62f981b8822317cc08841c38be65d620d9d3250001069e2f9898c833b17cc3f341918be61a6a0bac5f3282505be2f9927082cf17cc2b540198be600620adc5f30af1052e3688000826f17a4000412f8b8e0002092c5f30be1045e3658000820f17cc2bd40fb8be615c2079c6d5000103060b78382817b14240fd40bb943e2732059d63b01e5028e32a843a813b1a84128407b897e13e2015c67f005501a603480b280370a1c00d404988360c4201cd2c702e900762ec82a28003028c01c801d01822fec3fe815f263e0004255849118c900060518bfb1436000404e8aad010a2d6200ec1d90072000402484ab003a4e64366827f00f630a200ec6cd00720124255800113d209fc614801d19962a6c0428b42809300e40af80490ffa4c7c24886cd18ad028e0518be9014602f458686490da62aac32d80bb01f502f601c800105522f4205dc10704f502760008c8b187e00746704039813a2fa404e803901762aac31e970d1535027605d803904ea1b3404e812f0cd62aac05e96af289a20443a883db161902f601c809d025e02ec5558bfb03962d6205dc6c70da602ea04ec09d00722f5c6568c4b2852203c93e93fd151102ee05d8bfb0072513440786e1161a4a2453040bb817600e413a866b022e027410e815d2236045c05d80bd04564d4440494af16b102f601c80bb04ea19ac08b809d24f6087205dc039000204da04ec0bb017a02ec5ef809d017700e40928001017604de645944d057e203c5e8849d150102ee01c83d904ea04dc338865308ce1a7c05d84b9096613fc65b829c817700e409b846707b212dc05d84b2826f09d400586d7024b0494096c4b92d81049613a800b000209fa01cc039024a04dc096867f0972052c26386d324e6118cbb5824d00b203fc034946f0b5a1684b16832d2ea6069c32a9758829712e4b6086d709720f64050846702d212ca051c4090572253c0514137825a00045948bd1026e00042668409191504de0008bd116520f64a4195ed036617040ad814b02ba04dc06b81188297170412e86490002052c00081ea82b70004594867f07b21adca43815d02b61b34b4386c7279e06720adc25d0c9200040a5c2251915049605e8bdf013b33142048b38807300e404e80bd8d9a32d204ecb391922192466280bd0139045e3698cb4817b1ff49328260813b00040b393990d4e32f42e0801d184101ee00e8cca80730004096807b0d9a00e46458bd10572027201cc6d3155602f401c880f0dc218f4353886b020f007453840399556516415c8038817b1b3436980bd18ca2d642588afb022a2fec08b801d187e17046728cad155a082c0834117995a33945558ce12eee1f043dc939f15590456930836d2c9217fc19895a50599041e63284ef0bb6041c0ae8cd5067e16b42d087d704821f0443b410784ba2aac31e86148197070c047945303e102f636680bd0446078c065935110120302065cbfb24ee2d62060cb5925122ab205ec6cd0446078c2f080c1080e028e00a8a40813b101c594407b800209fc1e98b4317d2097425c864913d22a6c1b59289010a057466580278caa01ea000c09d0002028c05e8bd70cca0f240658277004e191c08a88030ffa1e5c9328106822b51cc530410783fe4cec12c838d17cd02f604e8001017a199404e80010572101c35a880f093a290205ec0a3013a000415c8a892f1a2cc2013c09d025a00040518027017a2f5c3699319155502f6013812d07ca02f2065c09d0002032c08382c106ca203c93e9277132e2902083c0cb0146027400089971511032e04e800101832c34b1b8a60800300046628b59008e2fea000cbfb16b2000412e9719155900060008bfb16b209740518cad004e19ac0f180fd03ba33940608c648003009c5fd8b5904ba12d40518cad0c8e3194000866b03c603046729359155a05741b540c18c8e08dc22980bc803f58e493081dd2c8e17b41594001804e028c25a825d195a0f24323801f187e0d2438a936502ba0a9c3b180c125421fa44178ce102da172c291838909ba0b4400083ed1d55030632f80bc803f09740518cad0c8e12b42e0950b052a14cc00f812d0cd2057457d935919c9028e013809d014612a41e580cb01822d62065c3cb0952009c04e804717f6030658180bd8da62aaa023c15f008e09742c1858105561da4b2b40a3813a009c05e8cc516b207d4a718bfb03c6028c61f40bd8182032c15c80bc8197107c0138bdf298212d40fa84c72cc612b412493f502963fb2060c027167212d40fa94e3098e598c55c93f5162e2c7c06584ad1fd902f6013825d014602f40fa94e32cc6301456a815d0196064205ed78d1521028e12e8647095a14cc4a5815d2cc62a4204ec6cd004d00e648d8bc6804f0f8c22e86c719ae2d0c0f28be8803b0074013928b27a2080c1758039097a260c20a847708f2104402b86e480734f44945820303760074175809d017a0d242618415082200e40608114813b009c00e809d0b4202f204ec2eb020e027200ec02701464a2c9e88203003a045c2bc86d70cea17ac04e4117a7a20bac19d84c3114500760518027022e02440b9801c822f12f494593d104060bac2bc8117094e056c1364117897a4a2c9e88203024a1b92051c2ff004e4f4429f80a317ce2c345eb8a61178e5c7c3f240a381460bfc08b802727a214fc94581a9041e) (ReplayFast.packedGroup 6 0x4c08c879f0ede05f499786bf2b4a1a1c052804d125a0092009c0610d8e1b3422e84b90c2e009c038805d02d2105449394150caa1d3421380bb262e514c13a8013020256340f6921f07f21c9c8fd406180e21b34363821900fe28ec5438a5d00c22a3a03fc6c7043201c4366805d010616e400587fd2536117405680c300fe4f4406440ad956a2cdc9338b0a810716e4363800b0ffa4a6c40287c504fa0864366805d2a2208fc0e2958d08ba5ab4b99807f16162d04b86836d15fd01fe1ea80c317c901c636686c700ba4f7c10c80c500fe08ec0cd8181088605c40b4810b0d7e1d340b280ad125a01c40c78655010623d2062c6cd14ba4f7c36680c50196057c2da8a3b01c228aa065ca390dfa28a2062c6c727be08ac10c86cd0d4217bca88823f2b1a5ccc47d854f01760334062815f151d03168848f8d030a438203fc5b9016617bca888245047e081cac680c501960a6403f80150d8e4f7c10c80cb0b721b341ea81a481971b3458586c70d9a08acb998b1d05c22cfa062d3df0d9a2cdc9ef86cd17ba1b1c10c86cd00ba030c9a8880917e5030e50a80b91f423e4c3438f9a8167092c2dc93df0d9a09dc10580b315cd02e6a67818b277902ce0af870b156902be20a8927282a023e19b865502e90236048808f02b5022e013832509a2107c22d4083823e116437e894c80e31b34089402f88fe020c01784df09a500be046808308fe1adc0c68d1f2c1e4f6cb7f94950282022c09080f7020a1b4c093851307c606ec0a1811b0e061c640c99163228e45549d4802f00e1023623f81592b12030c08481950382525408c4083811a020c074408d810611fc9a0408389be000a036c6652e022434407864724fa1b845848a3705722682032cc5f27d62be202fc0650486017c0c481e680cb1d6c032806d02fe077a036c0e306ba3c2a032c18302f6255a02fd1591e4a0d748ae403f855e4c5c08c401580be1b3400a8b1b01e607bc00a8065007e2dc403680310b561b4c00a81cb188101b600a85b504ba19241178c2280cb0974324801500ca308c0af836b14e9019601880650da6066400a8c070866097462081450cbe578437e880308ca30ec56b801f1869019600a8c07006210cc25a86d318822fcc37e880515ae1f1408a96ab1875017e02f806480d319fc11e4065802a30b2030c27d0cbe097492b81cd0ff9017e0f7805f02be1b1c10c8b150c7a09741b58a6a80bf307402f8199025a07bc08b805f03322c5425c802708661b1c30b8bf303e21bf44018c2715a61d4408a814d16d9017e1f18112802b07bc15c805f03de101c0a585d3002a28d202fc1ef080e0314a2c880f093a28d201fc1ef029e0af201ec03d007e269480d81851ebd0176006934080a750fc5f64027804e5bcc02983d302250166ad287de80a71b1c02c86bd0732009c25d936502da0e0ca0a852306920e1c0b4816302c2045c23f80af0e9a0c9c2d8814107065054396845d2ec6349420b92ab0106017498b945304ea159400980cb03fa0224ab98a270126014c8ab912f0f1a405c135957e80bb05040db80bb1c964fd40368a27083a014ea75959100a6412202cc0272906009c1cc811708fe12ecb1183df1c260d240b683870706117402f94b2804f045c2ba8117041a16d4363800b0ffa4a6c40187510c2e044c25c83d32d8201640a688b516ae4ef41ea815d004e101202cd7050865013e8a595d7240d00e68928f2f233a03ac01d94ea8063131c001400b84fa1a9a001c003001619fc35184b500b25dacb1d80ff00d216b42d080f300620fdc12684630caa53b42d181c32c7900c607980032ed6166425a80ff2cc60164a71800b0cfe00e409980310cae0a1414481d115da06e428c4039896a03fcbb5805907b2002cb6481e48063000c005813300b200c425a80692c765dac1ec86a300ca0ebc24c80390b45000e0278059005a000c06b818c809f12d40278059005a034c07884eb042a00c4369851327aa168402e806916ca090202ec04f00b200b406986d301e60174a45816680bb12d40278059005a034c07884eb0da6144c9ea85a10b3249cc70980f307c61b34b1d808d06160364a4a8003042a1a8c0fe824129161c7c3408169036e289c2a8973301720184059841d00ba1cc2059c3ff06b21e642fb95911545013e0c68003ab4a01640188139027e515c02c802d0112034c25a963b01220c2c27580b304ea023c36686a30da603ccb0194830c4618a407e80f90e3e06840ed812502b60f0416980030a3608dc4a08181035a013c39384e70aae0fec0c2819e809f013c9d4896a846f40cc63f9226837306e40ad40c997ba07bc0648bd4834b2f145ee8be50d664f4413f410d8482074c00d8043061a26c2024c5ef07a219dc35080fb0caa01241bc89b1003604340d28240846b0774439961d04ca1dccb7f85f484571b3422e422599620312107d0e7225605ec83f41ff8cb619845b441fb8bea27220c6c18d0eb1048612380e98d3a04840fd826709ae56240ff8c591dee25a419a818301d107fe26b81ff031b20ec0c64121801a099c26b86b7018604820ffc4d70eb107ee366800c838706f40e141f597da2e7cb868a9e83e317442a3802483d70cec1c040ef821e03ba0f2c2350cad078e5a38a9f07ce333205ec3d3052502be2f980bc800302bc00040d18be603420ecc5f303f5))) (q (q (ReplayFast.packedGroup 6 0xe5c585400f8256001c0a58b9f0ba6071c5b040018caa1a8c0978001001e16b410a95ad26b6012a007c007026e0f4c35182ef03660d340eb807d00960872006c5df1639001e003811680131864a2140078d9a004c0068007001e1b1c22e9161001219dc1db942d0d820354966859302ce4f8a004c00d001e1b1c00386a10026117432a80090d6e0044b43825e8013029c0b8816900110046003803e801f131400788fb14ba28ec003800d08ae153c37e855f14560b4403b942c801f001c00686c708ba185c007861d0c5219e433b807705a200440ae86b7027a04fc65b809100665f7a007c0130d8e001c8b08d250c2e50b4496825f016623d2003c00d00261a84363845d0c2e001c0ae80a702e205a420a82d1001e002432a801197e620143fe87bd253652fc5f293bd167d00263f189270011003e363800702e2003422e8169082a0b4495587e302ba185c0098a3b14ba190c12e92570dfa16d4a0b8615100a28ac15882070f7a17bc0958241297e4ce414781d703a623ec021804b2e85001e007800d08ba185c00380110036092c00c8b0b03aa0f542618be5009a5cb200cc0070022003400d800f007a16e430b800b04fa200c3fe970d0f664a6c00c401ba1e647940bf91428033082c013800d0bee092c30486130cbe19741529443191e2e3c573823519650046006800f007a009c30b8a5d108e212c54785b50016057c4018a7721ba43cc3d983a109ce17dc1eb4007800e1174007801300220a4401393df097201643ad4011801e001cbb186170022054c0bf802d0d0e006c026814103261c64381959700320c9418d85cd15e248a422195a48033054c0a081930e364dc438e89cf061e107c01d81f90f4600e4ab880191e9100ee40095a5204d00b6003801102fe054c007800d240e02048eb802704aa012438c95d726de0134127955f1e810046008845d000e1af435f80130d4200b4026803b0082011402794d912a6080c4ca850b291602aa027cf2322761ce41138a3b14ba1bf4bf840418022003c006917312de0c940ce94152c3a1d6a01dc04100760b541048f27045a0c7a022c00f000e017c0aa804d02825d8c022804f00ba1be202fc7392b1a283202ed32d12721c1c20f94b72b4a401a022c155001e001cbb181f9008a013c0268140809f1d6c99695130e0e107cad294b715e101160fc81552ec603b499687a1011500b6bb18617001e00340099039154a07b48c292c52b1a25e40aa80ed292a022c10492d08023003c00397630c2e0034016804f00222a940f692c512f20554343802701da459414880490312544c9969077083e1c1cad294b7202d0046009800d001e00b4027845d000e1af4bb186a102ce023407d93b10caa0134ad6801103120a440248045229e06d489d810f062e0c649f8822d044e2d5a027d173259a25ba024c9bf02be243a022c1550282011437c80ef07562834240404582aa05040fc9513083e0eac78181410dd61bdc04d826f2b5e0a7c00c81e68023457489e914b1e4a00440fc81550076026c07391592c0244945a6884b03e500b6007845d000e1af435f97630c2e0034009815302fe00b400d816701f64ec432a804d2b5a05040c9871b26e2134420f810308b603540698315009202a4086402d8aae15642a3868710a6278c027401b82a6003c9198d3103261c6c9b8808a800f5d8c00d802d0a3e185c0078013292a050402290db21aa434c78a8027064a07e40aa868500761344045841f0f3a544c9b780071386259405b84ab046501160a0976302a6064c38b871b0de24dc404590fb1e3643c488181f900760c0c886819d21d209e411481ce805b003c55b8abf02a6064c38d9371005a022cb0390fa8037011422e800f001a004c0b380fb27621954ad6804d01aa034c26885ef0152027408180a30482142400a801b00bd0136a4a8012808b5d8c0078ab7157e054c0c9871b26e200b40a997630c2e1564b03854721f6214c4f18e7a805b054c0459116801f003400986a1034e4ed402293c52c1e07acae195c704461b1c3a6802d012e027c04e847501620d4c1bb85cb08ba185c11081bb2b56024c69284d1083e0134007805d21c243fc0bb910e801f48048f89149001e47da02ec05d1eae3d1c0bb8f2c80bb0394bf880b704361bdc8cd8303235501368da91fd1eb65fcc88c40458026011433b942d2789011600980f1009a4f6c022404dad0e4f12022c6b7055e004a01ec81522f1004e36686c708ba013401e811909a21b34363805d007a1dbc30b817d0d0a04643cf845d009a004c29f83d10886018402284a5098600549e988050f7610dc62782051789018601e81190f3e110c20f819b02fa07e436686c700ba1dbc0aa86bd2ec6004c0b98157196e036c03080fb032253640ec943903ba123415b895f0166212ca8940618d8e1b3422e8123007a1e7c0ab83d10336185c009853f00ba1a8405186550626587411f892d01662d5c0124045882a023c20b403d8d8e1b3422e804d2ec6004c02e817102d205b468f85b1082a036c4a98337007a018420f818f0caa03ec0c881d902d6041c8b08973088607a40fd80451b0e24e2030c6cd09a2004c3639161031a0234a29404d80261b34363805d27be12e40268169015d01361e984b90f3e56ac99795a5069a24d2009c6cd0d8e01740388061004e117430b84b907a6) (ReplayFast.packedGroup 6 0x130403183492bce128410f808927b6594a013d6350c86009a01bcae900aa00dca8a4007800e0192050c0070bc5027e00380d0813b001cb2d409b800e03d204cc007054101d6003807480a3001c0284097800e0472033c00700cd025600386948127001c1794091800e154a043c007010d023e0038888811b001c431408b800e2992042c0071709020e0038b048103001c654407f800e2b9203ec007166901de0038b7a80e7001c6304071800e2b72037c007179501b60038afc80d3001c5fe4063800e1362030c0071579017e0038b8c80bb001c5b4405b800e2f8a02cc007167901560038aea80a7001c660404f800e2e52026c00718a5012e0038b228093001c5aa4045800e2c42021c007148901060038a30807f001c54a403d800e2a3201dc007155100e600388668067001c5f8402d800e328a015c00718bd00860038af8803b001c65f401b800e2d3a009c007165900460038bd2801f001c643400d800e2b82005c00714f90006003800f001a001c00584a900220004bb1814b07c613f40af80210355002e008800b166d0046003800b008e102465c400d801a004400582528023001c5a3400d801a00049cc87fd25365bb400582a9151d003600389f1153e004c000400b800e0074008801b02965d8c00085bb001600344f88085153d003600085bb0022006c0a5800b0ffa4a6c932801d04ba003410b82b925050076003801b029611740008617097200345a38b2f03ee00745a0948b00a9006e0038011003600ac5a38269147500ae00380010c2e0f543828a9e80370034017800d007209fc00d827f00220004019825d00561d1494d96f5005a001c008800104ba1d1494d800d09fa2a7c04a8af5109e4ef42f6801502ba2bbc02d4039800e02f200dc00109fa06f41f180330056006c3864033800e00345a3806d165d00ae00081b10055006e00082d9002a12ec3258011001a00cc56291b310061ff41f7874724ca5bc400d403387c60fac1f8901f25b205a4107402d8ba60044000864b001a0ae49b381c70cca2a1a015c0070022102454f401b800e2d1cb808b2e801b001c008800109fa003422e827f029600ac00d84a50976005416c81e305720004325862a8057001c00881f7007200aca6796f5145500ae0089351006600b200dc01b00220004006845d029616cc13f864b0ce20f6401580f900c612840ae803b057218aa01dc007153e02d45a34039800e00dc0984033902e5d7200dc00700221d54006845704fe0004016801b11ba2bfc09582012dd9006e008800d04fe0004325801a805b001c0008b4701322a7a00dc0070b1207d2006c6a3000213f425c800d0ce20fdc233884d0ca6264434f8337298e05a4ad6400d800e0f8c0088001001a27c45a38a9f002716ec267400d8002185c31f865b057216ec2be937504ba0032008c007001f00445f68001001e16ec30b81ff0eaa18f430d4011800e003c0008bed16c21914009814a801f2c2c0038bed002209dc2f0800f0c2e00dc0a48a5c8023003c000864509fa185c0d7886b2f0a2972007c0010296297494488050f7a084c4578be68003003c000814b0b6a004400d86490d4e1ff4932802d0066297401c95ef17ce198ca1f4039829616d432486a7100a1eec39a85d304ee0d9c12581e10a7e17f40d496b9041900ce000814b0b6a006c32480110d4e1ff494d82f900665bb45154033800200b4007814b003600442e995ef0066072454c40338002006c0a585b50c92004435387fd25365bb2016c001029616d400d864900221a9c3fe929b17ca5bb447d401b8002052c00885d31616071c51d4011800e2d1c003801119722fb400d804704fd006e003800f000233345f6814b24ae20140088cb90b6a19cc00d8af52bde03e466988bf153e13bc2e885170029006e003800100362fb2008c00717da2d1c000814b00221bf457a4011800e2d1c003800f0002052c66695ef19a617442778bed153e082c2da825d24ae1c2c401815d014209fc1ca8c9b2956004200dc6fd0295004600880148003001c007845d00022d1c5f6825d199a195430b863d00362bd454f928904160dac3fe815d2536510c65c86a307a612e425080690439006e0038001153e001c0008bed0b8632c45a34001800e185c31e865b005a170c35387fd24ca4a6c00081f72dda512c13b4001801e117400d86170cb618f4019890d000100ce01685c30c2e18f435387fd24ca196ca1f802d0b86185c31e86a70ffa4a6cb768252805b185c32d863d1476312452e401b97ca2cfc12e86170cb618f40c3400f800e003c30b842b001e006a013c25b052e19843a3875100de09c414181970501006e00d8617000e18f40fa401b800e256c00386170cb618f400d825d0eaa15f200dc0070036117432a97630c2e2d8401380150b96068cbd78146804f2d8414b8949000e243c4898b610cb6107c31e8755178a014c2ef8813102211042b987830ea21ecc19480c700e60b5c140401b800e256c00c812f08ba195430b863d0036009c5b081a310064a1c09d40278c7a5abc5c38257192a1a9a00dc00712b6185c31e845d000e326c5cf866d17da1d540df814d19721d3c93e82ad2235006600393408023037c62d400f800e003c5a38a9f02962fb400894cf26a2112a008c0070ea9003e003800f0296174c008864900271d5494f40119476)) (q (ReplayFast.packedGroup 5 0x499498f80090b6a0064001800b0a7e153c00393d10036003c009800d1962004200dc0090b6a016401b8cb100b5003e9c8801b00dd002e00c8009000618f4bc087fd25364994005800f11ea175c13b8061001a011c02a400f80120284033800f0037011c9338060801f00fc12580368017002c2e5865527ba0baca838063005e01ec02b81508017023c005806711e9002e31e97810ffa4a6c40287bd0b6a00740208cb10085000e260863d2f0220143de85b50062023c017800302224cbc003854f297e009416883990181001e010801b196200ca001c08f0062000c26084e10016153c017808f0c7a5e0440287bb0e761cd42da800f0bfa019c00f8523000d007eaaa816d0ede1a1c0be400f8a9e17dc00785232aaa05b40cd400f8136001e00388fa801718f4bc088030f6616d447a80a100ce1fe403f8cb100f9002600c80750c7a088c00780152f02201440187bb0f66002404680390086002c01d865d0a8e07c421a96a70c120e9c1d281550536548a005c36d0a7e10dc0054009802a18f4bc088050f061ff494d87bb004600ac014836d0a7e10dc037820b00120134018801e8013057c004856c8057005431e9781100a1e0c3e287fd253600ac40187b304ea13bc2e881f1086a5a9c127823f04621a5c04b83a72dce0d541ab8f2b142a4caa015c1c503ba5ab401d802980922f9c05c82f700e5008e01a863d2f0220143dd8437001618f4bc088050f7610dc3de804b117200aa007c01900ea09f4bc088050f7a003c0118045011622e40194023803201d4007803504fa5e043fe929b10061ecc40287bd004600a404387f9005a00f201ac53f06da0272016c07d117200b2014c01900ea09f4bc088050f7a1ff494d800f004600bc98f88030052007413e97810ffa4a6c40287c500321304997811502ba4ef403e801b00965d6c02440298982010c01e88fb0cbe033ca5f882f007e0b441e383490942507c03d94530421008e20f8031003a002c04680390046005c01d401d841600a412e88b928860072014c05900360b84025400f8b960064260800f00624f7402992d9026604d4014806b006a019478780790886570c08c40538b9617fc02940298cfe00c496c8133026a01ac07c802880d7130405f94d702f2015cba1887e801f006413e85cb0982007c3f08065001e014a032d6950c4612ba029c211051656340b7400f8982172c00f978110061e5c40287c52b4a014c07c88bf001e02fca6b8179073205740b181f10131003e094806b051a0714b56800f2dba0202029d5a5012600bcbc088030f6620143dd84c10b6a18a432c874300ca000ca6e854700a601cc428800e80cb) (q (ReplayFast.packedGroup 3 0x174c00281c72f021ff493284832e022d9c11c80172ca9001613e800314c60ae4002400784fa001c0018005057209da003c00305820016002975d0007000c13e8007008a020cb868042800f000c048801900ea09f4bc0880510061ff43c187970f664a6c004800700ba027c44b801108a60142004c7b30116025409583e5004d001e9fe820b01ba4ef405c944302ba013c018807700be0bdcb6e8015265e0212001c5b50012000c034822500d9000e31e80092f0220143fe873b0f061eec94d8003002a001c005804100c201c405c82f6801716d465882b5008649e40254007811609dcbc4806e800718f4bc087fd2536) (ReplayFast.packedGroup 0 0xc07980008007000c36980008007000c002827d04c5001613e80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32022 : (runProg 6 (evenMask 217) (s32022,get4 s32022 0) p32022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h47 h48 h62 h64 h78 h94 h96 h103 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s32022 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,Z7051,(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),Z4683,(R Z7683 u88 88),(R u68 Z1006 68)⟩,⟨Z2171,(R Z5654 u103 103),Z2171,Z2171⟩,⟨Z2897,(R Z6294 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z164 68),(R Z4228 u48 48),Z7211,(R u68 Z164 68)⟩,⟨Z1363,(R Z5153 u86 86),Z1363,Z1363⟩,⟨Z2290,Z5778,Z2290,Z2290⟩,⟨Z3050,(R Z6474 u88 88),Z3050,Z3050⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4380 u93 93) u103 103),(R Z7362 u95 95),(R u1 Z398 1)⟩,⟨Z1782,(R Z5321 u90 90),Z1782,Z1782⟩,⟨Z2581,Z5966,Z2581,Z2581⟩,⟨Z3412,Z6748,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z710 15),(R Z4561 u48 48),(R Z7479 u80 80),(R u15 Z710 15)⟩,⟨Z1971,Z5469,Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R Z6133 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3683,(R Z6917 u80 80),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3930 u103 103),Z7091,(R u65 Z23 65)⟩,⟨(R Z1101 u30 30),Z4726,(R Z7723 u92 92),(R Z1101 u30 30)⟩,⟨Z2198,Z5683,Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R Z6329 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4274 u90 90),(R Z7244 u92 92),(R u65 Z206 65)⟩,⟨(R Z1419 u32 32),(R Z5179 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2346,Z5804,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6526 u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z470,(R Z4409 u93 93),(R (R Z7399 u80 80) u88 88),Z470⟩,⟨(R u4 Z1833 4),(R (R Z5370 u90 90) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6006,Z2623,Z2623⟩,⟨Z3488,(R (R Z6781 u80 80) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),Z4590,(R Z7537 u95 95),(R u65 Z849 65)⟩,⟨Z2036,Z5495,Z2036,Z2036⟩,⟨(R u117 Z2744 117),(R Z6173 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R Z6944 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4156 u86 86),(R (R Z7142 u47 47) u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5084 u86 86) u90 90),(R Z7800 u47 47),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2232,Z5706,Z2232,Z2232⟩,⟨(R u57 Z2949 57),Z6369,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4311 u90 90),(R Z7275 u47 47),(R u78 Z269 78)⟩,⟨(R u15 Z1573 15),Z5212,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u78 Z2389 78),Z5831,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3263 u95 95),Z6614,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z546,Z4490,(R (R Z7428 u80 80) u88 88),Z546⟩,⟨(R u53 Z1874 53),(R (R Z5398 u48 48) u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,Z6046,Z2667,Z2667⟩,⟨Z3548,(R (R Z6830 u92 92) u95 95),Z3548,Z3548⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4622 u48 48),(R Z7576 u88 88),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2080 u103 103),(R Z5531 u93 93),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6212,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3786,(R Z6985 u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4180 u86 86),Z7186,(R u4 Z146 4)⟩,⟨(R u57 Z1254 57),(R (R Z5111 u86 86) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2268 u48 48),(R Z5746 u103 103),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3003 57),Z6422,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4346,(R Z7305 u80 80),(R u4 Z341 4)⟩,⟨Z1738,Z5276,Z1738,Z1738⟩,⟨(R u128 Z2488 128),Z5859,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3331,Z6682,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z632 78),(R Z4524 u103 103),(R (R Z7457 u80 80) u95 95),(R u78 Z632 78)⟩,⟨Z1942,(R (R Z5424 u48 48) u93 93),Z1942,Z1942⟩,⟨Z2693,(R Z6089 u47 47),Z2693,Z2693⟩,⟨Z3591,(R Z6892 u95 95),Z3591,Z3591⟩⟩,⟨⟨Z966,(R Z4654 u48 48),(R (R Z7641 u88 88) u92 92),Z966⟩,⟨(R u121 Z2128 121),(R Z5563 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2821 53),(R Z6246 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3829,Z7017,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R (R Z7071 u80 80) u92 92),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),Z4696,(R (R Z7700 u92 92) u95 95),(R u53 Z1027 53)⟩,⟨Z2176,Z5663,Z2176,Z2176⟩,⟨(R u57 Z2916 57),(R (R Z6302 u80 80) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z168 68),Z4238,Z7223,(R u68 Z168 68)⟩,⟨Z1387,(R Z5161 u86 86),Z1387,Z1387⟩,⟨Z2294,Z5783,Z2294,Z2294⟩,⟨(R Z3073 u64 64),(R Z6485 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4386 u93 93),(R Z7368 u95 95),(R u65 Z422 65)⟩,⟨Z1805,(R (R Z5330 u90 90) u93 93),Z1805,Z1805⟩,⟨Z2598,Z5974,Z2598,Z2598⟩,⟨Z3418,(R Z6753 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z717 15),Z4566,(R Z7484 u80 80),(R u15 Z717 15)⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨(R u53 Z2729 53),Z6141,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,Z6927,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3946 u48 48),(R Z7110 u88 88),(R u65 Z27 65)⟩,⟨Z1134,(R Z5065 u86 86),(R Z7776 u95 95),Z1134⟩,⟨(R Z2215 u47 47),(R Z5689 u48 48),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2937 121),(R (R Z6340 u47 47) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4288 u48 48) u90 90),(R Z7258 u95 95),(R u65 Z213 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5186 u86 86),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 Z2354 62),Z5810,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z6578 u95 95),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,(R Z4419 u93 93),(R Z7405 u80 80),Z493⟩,⟨(R u4 Z1838 4),(R Z5378 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,(R Z6018 u47 47),Z2639,Z2639⟩,⟨Z3495,(R Z6787 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z864,Z4598,Z7546,Z864⟩,⟨(R Z2052 u48 48),Z5500,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2749 117),Z6181,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,Z6957,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4162 u48 48) u86 86),Z7156,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1181 u95 95),(R Z5090 u86 86),Z7806,(R Z1181 u95 95)⟩,⟨Z2238,(R (R Z5718 u48 48) u103 103),Z2238,Z2238⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6381,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u15 Z296 15),Z4322,Z7281,(R u15 Z296 15)⟩,⟨(R u65 Z1694 65),(R Z5225 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,(R Z5838 u48 48),Z2430,Z2430⟩,⟨(R u128 Z3298 128),Z6622,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4498,(R (R Z7432 u80 80) u88 88),(R u4 Z555 4)⟩,⟨(R u117 Z1905 117),(R Z5403 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2672,(R Z6057 u92 92),Z2672,Z2672⟩,⟨Z3568,(R Z6848 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z938,Z4634,(R Z7597 u95 95),Z938⟩,⟨(R u57 Z2086 57),(R (R Z5539 u93 93) u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2782 117),(R Z6221 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3793,(R Z6990 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4188 u86 86),(R (R Z7193 u80 80) u95 95),(R u4 Z150 4)⟩,⟨Z1291,(R Z5130 u86 86),Z1291,Z1291⟩,⟨Z2272,(R Z5754 u48 48),Z2272,Z2272⟩,⟨(R u57 Z3013 57),Z6441,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4355,Z7326,(R u4 Z351 4)⟩,⟨Z1749,Z5289,Z1749,Z1749⟩,⟨(R u128 Z2497 128),Z5870,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3352,Z6714,Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4530 u103 103),(R Z7462 u80 80),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1951,(R Z5430 u93 93),Z1951,Z1951⟩,⟨Z2701,Z6102,Z2701,Z2701⟩,⟨Z3596,Z6901,Z3596,Z3596⟩⟩,⟨⟨Z970,(R Z4659 u48 48),(R (R (R Z7657 u47 47) u88 88) u95 95),Z970⟩,⟨Z2140,(R (R Z5568 u48 48) u93 93),Z2140,Z2140⟩,⟨(R u117 Z2836 117),Z6261,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3837,(R Z7024 u47 47),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R Z7077 u80 80),(R u1 Z13 1)⟩,⟨(R u53 Z1039 53),Z4705,(R Z7706 u92 92),(R u53 Z1039 53)⟩,⟨Z2182,Z5667,Z2182,Z2182⟩,⟨(R u57 Z2921 57),(R (R Z6314 u80 80) u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z172 68),Z4250,(R (R Z7229 u88 88) u95 95),(R u68 Z172 68)⟩,⟨(R Z1391 u92 92),(R Z5168 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2319 u47 47) u61 61),Z5792,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R Z3078 u64 64),(R Z6502 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4394 u48 48) u93 93),Z7383,(R u65 Z430 65)⟩,⟨(R Z1816 u103 103),(R (R Z5339 u90 90) u93 93),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2602,(R Z5982 u88 88),Z2602,Z2602⟩,⟨Z3430,(R Z6761 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4574,(R Z7508 u88 88),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1998 u47 47),Z5484,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6150,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3710,(R (R Z6934 u80 80) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4133 u86 86) u93 93),(R Z7116 u88 88),(R u65 Z31 65)⟩,⟨Z1151,(R Z5072 u86 86),(R (R Z7784 u47 47) u95 95),Z1151⟩,⟨Z2220,Z5694,Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6349,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z225,(R Z4294 u90 90),(R (R Z7262 u47 47) u95 95),Z225⟩,⟨(R u15 Z1565 15),(R (R Z5194 u90 90) u93 93),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2375,(R Z5817 u48 48),Z2375,Z2375⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6592 u47 47) u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z517,Z4475,(R (R Z7411 u80 80) u88 88),Z517⟩,⟨(R u68 Z1854 68),(R Z5386 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z6030,Z2649,Z2649⟩,⟨Z3503,Z6798,Z3503,Z3503⟩⟩,⟨⟨Z882,Z4606,Z7555,Z882⟩,⟨Z2068,Z5507,Z2068,Z2068⟩,⟨Z2753,(R Z6188 u88 88),Z2753,Z2753⟩,⟨Z3743,(R Z6968 u47 47),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4167 u86 86),(R Z7173 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1203 u32 32),(R Z5094 u86 86),(R Z7824 u47 47),(R Z1203 u32 32)⟩,⟨Z2242,(R Z5728 u103 103),Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z6394,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4330,(R Z7290 u47 47),(R Z328 u79 79)⟩,⟨Z1712,(R Z5234 u93 93),Z1712,Z1712⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5844 u48 48),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z6642 u47 47),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4504,(R (R Z7439 u80 80) u92 92),(R u4 Z563 4)⟩,⟨(R Z1919 u103 103),(R Z5408 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2678,Z6073,Z2678,Z2678⟩,⟨Z3575,Z6858,Z3575,Z3575⟩⟩,⟨⟨Z945,Z4640,(R Z7615 u47 47),Z945⟩,⟨(R u121 Z2112 121),(R Z5547 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2807 53),Z6226,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3799,(R Z7004 u95 95),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4206,(R Z7197 u80 80),(R u4 Z155 4)⟩,⟨(R Z1311 u30 30),(R Z5134 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2276,Z5767,Z2276,Z2276⟩,⟨(R u121 Z3028 121),(R (R Z6458 u88 88) u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4365,(R Z7337 u88 88),(R u68 Z367 68)⟩,⟨Z1762,(R Z5294 u48 48),Z1762,Z1762⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5922,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,Z6724,Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4540 u103 103),(R Z7468 u80 80),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1961,Z5453,Z1961,Z1961⟩,⟨Z2713,(R Z6110 u80 80),Z2713,Z2713⟩,⟨Z3635,(R Z6905 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z980 4),(R Z4671 u48 48),(R Z7665 u88 88),(R u4 Z980 4)⟩,⟨Z2154,(R Z5576 u93 93),Z2154,Z2154⟩,⟨(R Z2857 u103 103),Z6274,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3859,(R Z7034 u47 47),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3907,(R Z7084 u92 92),(R u1 Z17 1)⟩,⟨Z1077,Z4718,(R (R Z7715 u47 47) u92 92),Z1077⟩,⟨Z2186,(R Z5673 u48 48),Z2186,Z2186⟩,⟨(R u57 Z2928 57),(R Z6321 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4258 u90 90) u93 93),(R (R Z7235 u47 47) u88 88),(R u1 Z176 1)⟩,⟨Z1404,(R (R Z5173 u48 48) u86 86),Z1404,Z1404⟩,⟨Z2336,(R Z5799 u48 48),Z2336,Z2336⟩,⟨(R u128 Z3089 128),(R Z6513 u92 92),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4398 u93 93),Z7390,(R Z461 u14 14)⟩,⟨(R u4 Z1825 4),(R Z5360 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2609,Z5997,Z2609,Z2609⟩,⟨Z3470,(R Z6770 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z825 1),Z4580,(R Z7518 u92 92),(R u1 Z825 1)⟩,⟨Z2030,(R Z5489 u48 48),Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z6161,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,(R Z6940 u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4146 u86 86) u103 103),(R Z7124 u92 92),Z35⟩,⟨Z1155,(R (R Z5080 u86 86) u90 90),(R Z7792 u95 95),Z1155⟩,⟨Z2224,Z5699,Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z6357 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z251,(R Z4301 u90 90),Z7270,Z251⟩,⟨(R u15 Z1569 15),(R Z5204 u90 90),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u78 Z2381 78),(R Z5822 u48 48),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6606,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z541 u79 79),Z4482,(R (R Z7420 u47 47) u80 80),(R Z541 u79 79)⟩,⟨(R u68 Z1862 68),(R Z5393 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2662,Z6038,Z2662,Z2662⟩,⟨Z3536,(R (R Z6818 u88 88) u92 92),Z3536,Z3536⟩⟩,⟨⟨Z890,Z4612,Z7562,Z890⟩,⟨Z2076,(R (R Z5525 u48 48) u93 93),Z2076,Z2076⟩,⟨(R u53 Z2757 53),Z6202,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3776,(R Z6978 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4175 u86 86),Z7180,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1235,(R Z5101 u86 86),(R Z7837 u47 47),Z1235⟩,⟨Z2258,(R (R Z5735 u48 48) u103 103),Z2258,Z2258⟩,⟨Z2999,(R Z6406 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z334,Z4340,(R Z7299 u80 80),Z334⟩,⟨Z1729,(R (R Z5261 u48 48) u103 103),Z1729,Z1729⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5851 u48 48),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3317,(R Z6662 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z581 68),(R Z4516 u103 103),(R (R Z7453 u80 80) u95 95),(R u68 Z581 68)⟩,⟨Z1931,(R Z5414 u90 90),Z1931,Z1931⟩,⟨Z2684,Z6081,Z2684,Z2684⟩,⟨Z3583,Z6872,Z3583,Z3583⟩⟩,⟨⟨Z956,Z4648,(R (R Z7635 u88 88) u92 92),Z956⟩,⟨(R u121 Z2121 121),(R Z5556 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2817 53),Z6237,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3806,Z7009,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4216,(R Z7204 u92 92),(R u68 Z160 68)⟩,⟨Z1346,(R (R Z5144 u86 86) u103 103),Z1346,Z1346⟩,⟨Z2281,(R Z5773 u48 48),Z2281,Z2281⟩,⟨(R u121 Z3038 121),(R Z6466 u88 88),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4373 u93 93),(R (R Z7344 u92 92) u95 95),(R u1 Z389 1)⟩,⟨Z1770,Z5302,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5958,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z6733 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4550 u103 103),(R Z7474 u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1965,(R Z5461 u103 103),Z1965,Z1965⟩,⟨Z2717,(R Z6121 u88 88),Z2717,Z2717⟩,⟨Z3647,Z6911,Z3647,Z3647⟩⟩,⟨⟨(R u4 Z987 4),Z4679,(R Z7674 u88 88),(R u4 Z987 4)⟩,⟨Z2162,(R Z5581 u93 93),Z2162,Z2162⟩,⟨(R Z2880 u64 64),(R Z6284 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3866,(R Z7044 u95 95),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,Z7062,(R u1 Z6 1)⟩,⟨(R u68 Z1012 68),Z4684,(R (R Z7685 u47 47) u88 88),(R u68 Z1012 68)⟩,⟨Z2173,(R (R Z5656 u48 48) u103 103),Z2173,Z2173⟩,⟨(R u128 Z2902 128),(R Z6297 u80 80),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z165 68),Z4230,(R Z7212 u47 47),(R u68 Z165 68)⟩,⟨Z1364,(R Z5154 u86 86),Z1364,Z1364⟩,⟨Z2291,Z5779,Z2291,Z2291⟩,⟨Z3052,(R Z6478 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z415 65),(R Z4381 u93 93),(R Z7364 u95 95),(R u65 Z415 65)⟩,⟨Z1787,(R Z5323 u90 90),Z1787,Z1787⟩,⟨Z2582,(R Z5969 u80 80),Z2582,Z2582⟩,⟨Z3413,(R Z6749 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z711 15),(R Z4562 u48 48),(R (R Z7480 u47 47) u80 80),(R u15 Z711 15)⟩,⟨Z1972,Z5470,Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z6134 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,(R Z6920 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3934,Z7093,(R u65 Z24 65)⟩,⟨Z1129,Z4727,(R (R Z7724 u47 47) u92 92),Z1129⟩,⟨Z2204,Z5686,Z2204,Z2204⟩,⟨(R u121 Z2933 121),(R Z6330 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4278 u90 90),(R (R Z7245 u47 47) u92 92),(R u65 Z207 65)⟩,⟨(R Z1420 u32 32),(R Z5180 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2347,Z5806,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6570 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4410 u93 93),(R (R Z7400 u80 80) u92 92),(R u78 Z473 78)⟩,⟨(R u4 Z1834 4),(R (R Z5372 u90 90) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6009,Z2634,Z2634⟩,⟨Z3489,(R (R Z6782 u80 80) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),Z4592,Z7540,(R u65 Z851 65)⟩,⟨Z2040,Z5496,Z2040,Z2040⟩,⟨(R u117 Z2745 117),(R Z6174 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3730,(R Z6948 u92 92),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4158 u86 86),(R Z7143 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1178 u88 88),(R (R Z5085 u86 86) u90 90),Z7801,(R Z1178 u88 88)⟩,⟨Z2233,(R (R Z5710 u48 48) u103 103),Z2233,Z2233⟩,⟨(R u57 Z2950 57),Z6370,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4312 u90 90),Z7278,(R Z277 u86 86)⟩,⟨(R u1 Z1663 1),(R Z5215 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2392 78),Z5832,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R u128 Z3295 128),(R Z6617 u47 47),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4491,(R (R Z7429 u80 80) u88 88),(R u4 Z548 4)⟩,⟨(R u53 Z1879 53),(R (R Z5399 u48 48) u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z6049,Z2668,Z2668⟩,⟨Z3550,(R Z6831 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4623 u48 48),(R Z7582 u92 92),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z2081 u103 103),(R (R Z5532 u93 93) u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6213,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3787,(R Z6986 u92 92),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4185 u86 86),(R Z7188 u80 80),(R u4 Z147 4)⟩,⟨(R u121 Z1276 121),(R (R Z5112 u86 86) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,(R Z5747 u103 103),Z2269,Z2269⟩,⟨(R u57 Z3010 57),Z6429,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4352,(R Z7311 u95 95),(R u4 Z345 4)⟩,⟨Z1743,(R Z5278 u48 48),Z1743,Z1743⟩,⟨Z2491,Z5861,Z2491,Z2491⟩,⟨Z3337,(R Z6690 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4526 u48 48) u103 103),(R (R (R Z7458 u47 47) u80 80) u95 95),(R u78 Z634 78)⟩,⟨Z1945,(R Z5425 u93 93),Z1945,Z1945⟩,⟨Z2694,Z6093,Z2694,Z2694⟩,⟨Z3593,Z6895,Z3593,Z3593⟩⟩,⟨⟨Z967,(R Z4655 u48 48),(R (R Z7654 u88 88) u95 95),Z967⟩,⟨Z2136,(R Z5565 u93 93),Z2136,Z2136⟩,⟨(R u53 Z2822 53),(R Z6249 u92 92),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3830,(R Z7019 u47 47),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R (R Z7073 u80 80) u95 95),(R u1 Z10 1)⟩,⟨(R u53 Z1032 53),Z4697,(R (R Z7701 u92 92) u95 95),(R u53 Z1032 53)⟩,⟨Z2177,Z5664,Z2177,Z2177⟩,⟨(R u57 Z2917 57),(R (R Z6304 u80 80) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z169 68),Z4240,(R Z7224 u47 47),(R u68 Z169 68)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5162 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2295,Z5785,Z2295,Z2295⟩,⟨(R Z3074 u64 64),(R Z6486 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4388 u93 93),Z7375,(R u65 Z424 65)⟩,⟨(R Z1813 u103 103),(R (R (R Z5333 u48 48) u90 90) u93 93),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2599,Z5977,Z2599,Z2599⟩,⟨Z3422,(R Z6755 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z719 15),Z4568,(R (R Z7486 u47 47) u80 80),(R u15 Z719 15)⟩,⟨Z1976,Z5477,Z1976,Z1976⟩,⟨(R u53 Z2731 53),Z6142,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3694,(R Z6929 u47 47),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3962,(R Z7112 u88 88),(R u65 Z28 65)⟩,⟨Z1135,(R (R Z5066 u48 48) u86 86),(R (R Z7779 u47 47) u95 95),Z1135⟩,⟨Z2216,(R Z5690 u48 48),Z2216,Z2216⟩,⟨(R u121 Z2938 121),(R Z6341 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4290 u90 90),(R Z7259 u95 95),(R u65 Z214 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5187 u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 Z2356 62),Z5811,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R Z6581 u95 95),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4420 u93 93),(R Z7406 u80 80),(R u15 Z500 15)⟩,⟨(R u68 Z1848 68),(R Z5379 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2645,Z6021,Z2645,Z2645⟩,⟨Z3498,(R Z6789 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z869,Z4600,Z7550,Z869⟩,⟨Z2053,Z5502,Z2053,Z2053⟩,⟨(R u117 Z2750 117),Z6182,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,Z6964,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4163 u48 48) u86 86),(R Z7160 u47 47),Z88⟩,⟨Z1186,(R (R Z5091 u86 86) u103 103),Z7810,Z1186⟩,⟨Z2239,(R Z5721 u103 103),Z2239,Z2239⟩,⟨(R u57 Z2954 57),Z6382,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4324,(R Z7284 u47 47),(R u15 Z301 15)⟩,⟨(R u65 Z1698 65),(R (R Z5228 u48 48) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,(R Z5839 u48 48),Z2433,Z2433⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6630,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4499,(R (R (R Z7435 u80 80) u92 92) u95 95),(R u4 Z557 4)⟩,⟨(R u117 Z1907 117),(R Z5404 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2673,(R Z6058 u92 92),Z2673,Z2673⟩,⟨Z3570,(R Z6850 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z940,Z4636,(R Z7599 u95 95),Z940⟩,⟨(R u57 Z2089 57),(R (R Z5541 u93 93) u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2785 117),(R Z6222 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3794,(R Z7001 u95 95),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4190 u90 90),(R Z7194 u80 80),(R u4 Z151 4)⟩,⟨Z1302,(R (R Z5131 u48 48) u86 86),Z1302,Z1302⟩,⟨Z2273,(R Z5761 u48 48),Z2273,Z2273⟩,⟨(R u57 Z3014 57),Z6442,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4356,(R (R Z7332 u88 88) u92 92),(R u4 Z352 4)⟩,⟨Z1755,Z5291,Z1755,Z1755⟩,⟨(R Z2502 u80 80),Z5874,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3353,Z6715,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z685 78),(R Z4534 u103 103),(R Z7463 u80 80),(R u78 Z685 78)⟩,⟨Z1952,Z5444,Z1952,Z1952⟩,⟨Z2703,Z6105,Z2703,Z2703⟩,⟨Z3613,(R Z6902 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z973 4),(R Z4660 u48 48),(R (R Z7658 u88 88) u95 95),(R u4 Z973 4)⟩,⟨Z2147,(R (R Z5569 u48 48) u93 93),Z2147,Z2147⟩,⟨(R u117 Z2843 117),Z6262,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3840,(R Z7028 u47 47),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R Z7078 u80 80),(R u1 Z14 1)⟩,⟨(R u53 Z1041 53),Z4706,(R Z7707 u92 92),(R u53 Z1041 53)⟩,⟨Z2183,Z5668,Z2183,Z2183⟩,⟨(R u57 Z2922 57),(R (R Z6316 u80 80) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z173 68),Z4252,(R Z7230 u88 88),(R u68 Z173 68)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5169 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2320 u61 61),Z5795,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u128 Z3083 128),(R Z6505 u92 92),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4395 u48 48) u93 93),Z7384,(R u65 Z431 65)⟩,⟨(R Z1817 u103 103),(R Z5353 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2605,(R Z5985 u92 92),Z2605,Z2605⟩,⟨Z3462,Z6762,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4576,(R Z7510 u88 88),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z2000,Z5485,Z2000,Z2000⟩,⟨(R u117 Z2737 117),Z6154,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3716,(R (R Z6935 u80 80) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4134 u86 86) u93 93),(R Z7120 u92 92),(R u65 Z32 65)⟩,⟨Z1152,(R (R Z5073 u86 86) u90 90),(R Z7785 u95 95),Z1152⟩,⟨Z2221,Z5695,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z6350,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,(R Z4295 u90 90),(R Z7263 u95 95),Z228⟩,⟨Z1566,(R Z5198 u90 90),Z1566,Z1566⟩,⟨Z2376,(R Z5818 u48 48),Z2376,Z2376⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6594 u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z529,Z4476,(R (R Z7414 u80 80) u95 95),Z529⟩,⟨(R u68 Z1857 68),(R Z5387 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z6033,Z2658,Z2658⟩,⟨Z3505,Z6800,Z3505,Z3505⟩⟩,⟨⟨Z885,Z4608,Z7557,Z885⟩,⟨Z2070,(R (R Z5521 u93 93) u103 103),Z2070,Z2070⟩,⟨(R u53 Z2754 53),(R Z6189 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3756,(R (R Z6973 u88 88) u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4169 u86 86),(R Z7176 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1205,(R (R Z5095 u48 48) u86 86),Z7825,Z1205⟩,⟨Z2245,(R Z5731 u103 103),Z2245,Z2245⟩,⟨(R u121 Z2975 121),(R Z6401 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4332,(R (R Z7295 u80 80) u88 88),(R (R Z329 u79 79) u103 103)⟩,⟨Z1715,(R Z5251 u48 48),Z1715,Z1715⟩,⟨(R Z2450 u79 79),(R Z5846 u48 48),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z6646,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4510,(R (R Z7440 u80 80) u92 92),(R u4 Z564 4)⟩,⟨Z1924,(R Z5409 u90 90),Z1924,Z1924⟩,⟨Z2679,Z6074,Z2679,Z2679⟩,⟨Z3577,Z6859,Z3577,Z3577⟩⟩,⟨⟨Z948,Z4645,Z7616,Z948⟩,⟨(R u121 Z2115 121),(R Z5550 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2808 53),Z6228,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3800,(R Z7005 u95 95),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4210 u103 103),(R Z7198 u80 80),(R u4 Z156 4)⟩,⟨(R Z1313 u30 30),(R Z5135 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2278,(R Z5768 u48 48),Z2278,Z2278⟩,⟨(R u121 Z3029 121),(R Z6461 u88 88),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4366,(R Z7338 u88 88),(R u68 Z373 68)⟩,⟨Z1763,(R Z5295 u48 48),Z1763,Z1763⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5953,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,Z6725,Z3372,Z3372⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4541 u103 103),(R Z7469 u80 80),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1962,(R Z5454 u103 103),Z1962,Z1962⟩,⟨Z2714,Z6113,Z2714,Z2714⟩,⟨Z3637,(R Z6906 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z982 4),(R Z4672 u48 48),(R Z7667 u88 88),(R u4 Z982 4)⟩,⟨Z2159,(R Z5577 u93 93),Z2159,Z2159⟩,⟨Z2859,Z6277,Z2859,Z2859⟩,⟨Z3860,Z7037,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3910 u90 90),(R Z7086 u95 95),(R u1 Z18 1)⟩,⟨Z1088,Z4719,(R Z7716 u92 92),Z1088⟩,⟨Z2187,Z5679,Z2187,Z2187⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6322 u80 80),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4260 u90 90) u93 93),(R Z7236 u88 88),(R u1 Z180 1)⟩,⟨Z1409,(R (R Z5174 u48 48) u86 86),Z1409,Z1409⟩,⟨Z2342,(R Z5801 u48 48),Z2342,Z2342⟩,⟨(R u128 Z3090 128),(R Z6514 u92 92),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4400 u93 93),(R Z7392 u47 47),(R Z462 u14 14)⟩,⟨(R u4 Z1827 4),(R Z5362 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,Z5998,Z2610,Z2610⟩,⟨Z3471,Z6773,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),Z4586,(R Z7520 u92 92),(R u65 Z840 65)⟩,⟨Z2031,(R Z5490 u48 48),Z2031,Z2031⟩,⟨(R u117 Z2741 117),Z6162,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,(R Z6941 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4150 u86 86),(R Z7126 u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1167,(R (R (R Z5081 u48 48) u86 86) u90 90),(R (R Z7794 u47 47) u95 95),Z1167⟩,⟨Z2225,Z5701,Z2225,Z2225⟩,⟨Z2946,(R Z6358 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z253 u14 14),(R Z4302 u90 90),Z7272,(R Z253 u14 14)⟩,⟨(R u15 Z1570 15),(R Z5205 u90 90),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u78 Z2383 78),Z5823,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3242 128),Z6609,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z543,(R Z4486 u48 48),(R (R (R Z7423 u80 80) u88 88) u92 92),Z543⟩,⟨(R u68 Z1863 68),(R Z5394 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R Z6041 u80 80),Z2663,Z2663⟩,⟨Z3540,(R Z6821 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4618,(R (R Z7567 u88 88) u92 92),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z2077 u103 103),(R Z5526 u93 93),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6205,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3778,(R (R Z6979 u47 47) u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4176 u86 86),Z7182,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1239 57),(R (R Z5103 u86 86) u93 93),(R Z7840 u47 47),(R u57 Z1239 57)⟩,⟨(R Z2264 u48 48),(R (R Z5737 u48 48) u103 103),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3000 57),(R Z6414 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4342 u48 48),(R Z7301 u80 80),(R u4 Z335 4)⟩,⟨Z1734,(R Z5263 u103 103),Z1734,Z1734⟩,⟨(R u128 Z2483 128),Z5853,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3321,Z6666,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z587 68),(R Z4518 u103 103),(R (R Z7454 u80 80) u95 95),(R u68 Z587 68)⟩,⟨Z1935,(R Z5416 u90 90),Z1935,Z1935⟩,⟨Z2689,Z6082,Z2689,Z2689⟩,⟨Z3585,Z6876,Z3585,Z3585⟩⟩,⟨⟨Z958,(R Z4650 u48 48),(R (R Z7637 u88 88) u92 92),Z958⟩,⟨(R u121 Z2123 121),(R Z5558 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2818 53),Z6238,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3823,Z7012,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4218,(R Z7206 u95 95),(R u68 Z161 68)⟩,⟨Z1347,(R (R Z5145 u86 86) u103 103),Z1347,Z1347⟩,⟨Z2282,Z5774,Z2282,Z2282⟩,⟨(R u121 Z3039 121),(R Z6469 u88 88),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4374 u93 93),(R Z7347 u92 92),(R u1 Z392 1)⟩,⟨Z1771,Z5309,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5961,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,Z6734,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z706 15),(R Z4552 u103 103),(R Z7475 u80 80),(R u15 Z706 15)⟩,⟨Z1966,(R Z5463 u103 103),Z1966,Z1966⟩,⟨Z2718,(R Z6122 u88 88),Z2718,Z2718⟩,⟨Z3651,Z6912,Z3651,Z3651⟩⟩,⟨⟨(R u4 Z989 4),Z4680,(R Z7676 u88 88),(R u4 Z989 4)⟩,⟨Z2163,(R Z5583 u93 93),Z2163,Z2163⟩,⟨(R Z2881 u64 64),Z6285,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3868,Z7047,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R Z7068 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4690,(R (R Z7697 u92 92) u95 95),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2174,(R Z5659 u103 103),Z2174,Z2174⟩,⟨(R Z2908 u88 88),(R Z6298 u80 80),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u68 Z166 68),Z4232,Z7213,(R u68 Z166 68)⟩,⟨Z1365,(R Z5156 u86 86),Z1365,Z1365⟩,⟨Z2292,Z5780,Z2292,Z2292⟩,⟨Z3068,(R (R Z6481 u47 47) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z418 65),(R Z4382 u93 93),(R Z7365 u95 95),(R u65 Z418 65)⟩,⟨Z1788,(R Z5326 u90 90),Z1788,Z1788⟩,⟨Z2585,(R Z5970 u80 80),Z2585,Z2585⟩,⟨Z3415,Z6750,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z713 15),(R Z4563 u48 48),(R Z7481 u80 80),(R u15 Z713 15)⟩,⟨Z1973,Z5472,Z1973,Z1973⟩,⟨(R u53 Z2726 53),Z6137,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3686,(R Z6921 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3938,(R (R Z7107 u88 88) u92 92),(R u65 Z25 65)⟩,⟨Z1130,Z4728,(R Z7728 u92 92),Z1130⟩,⟨(R Z2210 u47 47),(R Z5687 u48 48),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2934 121),(R Z6334 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4286 u48 48) u90 90),(R Z7246 u92 92),(R u65 Z208 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5182 u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2348,Z5807,Z2348,Z2348⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6574 u95 95),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4412 u93 93),(R (R Z7402 u80 80) u95 95),(R u78 Z479 78)⟩,⟨(R u4 Z1836 4),(R Z5374 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6010,Z2635,Z2635⟩,⟨Z3491,(R (R Z6784 u80 80) u95 95),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R Z4594 u48 48),Z7542,(R u65 Z854 65)⟩,⟨Z2042,Z5498,Z2042,Z2042⟩,⟨(R u117 Z2747 117),Z6177,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,Z6952,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4160 u86 86),Z7148,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5087 u86 86) u90 90),Z7804,(R (R Z1179 u88 88) u95 95)⟩,⟨Z2236,(R Z5714 u103 103),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6374,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z281,(R Z4314 u93 93),Z7279,Z281⟩,⟨(R u65 Z1689 65),Z5218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2395 u126 126),Z5834,(R Z2395 u126 126),(R Z2395 u126 126)⟩,⟨(R u128 Z3296 128),(R Z6618 u47 47),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4492,(R (R Z7430 u80 80) u88 88),(R u4 Z551 4)⟩,⟨(R u53 Z1885 53),(R (R Z5400 u48 48) u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,(R Z6053 u88 88),Z2669,Z2669⟩,⟨Z3563,(R Z6833 u92 92),Z3563,Z3563⟩⟩,⟨⟨Z917,(R Z4624 u48 48),(R Z7584 u92 92),Z917⟩,⟨Z2082,(R (R (R Z5535 u48 48) u93 93) u103 103),Z2082,Z2082⟩,⟨(R u53 Z2763 53),Z6214,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3789,(R Z6988 u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4186 u86 86),(R (R Z7190 u80 80) u88 88),(R u4 Z148 4)⟩,⟨(R u121 Z1277 121),(R (R Z5114 u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2270,(R Z5749 u103 103),Z2270,Z2270⟩,⟨(R u57 Z3011 57),Z6430,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4353,Z7314,(R u4 Z346 4)⟩,⟨Z1744,Z5284,Z1744,Z1744⟩,⟨(R u128 Z2492 128),Z5865,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3341,Z6694,Z3341,Z3341⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4527 u48 48) u103 103),(R (R Z7459 u80 80) u95 95),(R (R Z651 u79 79) u93 93)⟩,⟨Z1947,(R Z5427 u93 93),Z1947,Z1947⟩,⟨Z2695,Z6094,Z2695,Z2695⟩,⟨Z3594,(R Z6898 u47 47),Z3594,Z3594⟩⟩,⟨⟨Z968,(R Z4656 u48 48),(R (R Z7655 u88 88) u95 95),Z968⟩,⟨Z2137,(R (R Z5566 u48 48) u93 93),Z2137,Z2137⟩,⟨(R u117 Z2833 117),(R Z6250 u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3833,Z7020,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R Z7074 u80 80),(R u1 Z11 1)⟩,⟨(R u53 Z1036 53),Z4698,(R (R (R Z7702 u47 47) u92 92) u95 95),(R u53 Z1036 53)⟩,⟨Z2178,(R Z5665 u48 48),Z2178,Z2178⟩,⟨(R u57 Z2918 57),(R (R Z6305 u80 80) u92 92),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z170 68),Z4242,Z7225,(R u68 Z170 68)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5164 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2316 u47 47) u61 61),Z5787,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R Z3075 u64 64),(R (R Z6498 u92 92) u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u93 93),Z7377,(R u65 Z427 65)⟩,⟨(R Z1814 u103 103),(R (R Z5336 u90 90) u93 93),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2600,Z5978,Z2600,Z2600⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨(R u15 Z722 15),Z4570,(R (R Z7501 u88 88) u92 92),(R u15 Z722 15)⟩,⟨Z1978,Z5480,Z1978,Z1978⟩,⟨(R u53 Z2732 53),Z6146,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,Z6930,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u86 86),(R Z7114 u88 88),(R u65 Z29 65)⟩,⟨Z1137,(R Z5068 u86 86),(R Z7782 u95 95),Z1137⟩,⟨Z2217,(R Z5692 u48 48),Z2217,Z2217⟩,⟨(R u121 Z2939 121),(R Z6342 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4291 u90 90),(R Z7260 u95 95),(R u65 Z218 65)⟩,⟨(R Z1473 u61 61),(R Z5189 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2365 62),Z5813,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R Z6582 u95 95),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4470 u103 103),(R (R Z7408 u47 47) u80 80),(R u15 Z506 15)⟩,⟨(R u68 Z1851 68),(R Z5381 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2647,Z6022,Z2647,Z2647⟩,⟨Z3500,(R Z6791 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z875,Z4602,Z7553,Z875⟩,⟨(R Z2056 u48 48),Z5503,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2751 117),(R Z6185 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,Z6965,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4164 u48 48) u86 86),Z7161,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1189,(R Z5092 u86 86),(R Z7820 u47 47),Z1189⟩,⟨Z2240,(R Z5722 u103 103),Z2240,Z2240⟩,⟨(R u57 Z2955 57),Z6386,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z304,(R Z4326 u103 103),(R Z7287 u47 47),Z304⟩,⟨(R u65 Z1700 65),(R Z5231 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2439,(R Z5842 u48 48),Z2439,Z2439⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6634,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4501,(R (R Z7436 u80 80) u92 92),(R u4 Z560 4)⟩,⟨(R u117 Z1914 117),(R Z5405 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2674,Z6069,Z2674,Z2674⟩,⟨Z3572,(R (R Z6853 u47 47) u95 95),Z3572,Z3572⟩⟩,⟨⟨Z941,Z4637,(R Z7601 u95 95),Z941⟩,⟨(R u57 Z2095 57),(R Z5543 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6224 u47 47),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3795,(R Z7002 u95 95),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4196,(R Z7195 u80 80),(R u4 Z153 4)⟩,⟨Z1308,(R Z5132 u86 86),Z1308,Z1308⟩,⟨Z2274,Z5764,Z2274,Z2274⟩,⟨(R u57 Z3015 57),(R (R Z6449 u88 88) u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4358,(R (R Z7334 u88 88) u95 95),(R u4 Z353 4)⟩,⟨Z1760,(R Z5292 u48 48),Z1760,Z1760⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5882,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R Z6716 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4536 u103 103),(R Z7464 u80 80),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1954,(R Z5447 u48 48),Z1954,Z1954⟩,⟨Z2706,Z6106,Z2706,Z2706⟩,⟨Z3620,Z6903,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z976 4),(R Z4662 u48 48),(R Z7661 u88 88),(R u4 Z976 4)⟩,⟨Z2149,(R (R Z5571 u48 48) u93 93),Z2149,Z2149⟩,⟨(R u117 Z2845 117),Z6270,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3854,(R Z7031 u47 47),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R (R Z7079 u47 47) u80 80),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),Z4707,(R Z7708 u92 92),(R u117 Z1062 117)⟩,⟨Z2184,Z5669,Z2184,Z2184⟩,⟨(R u57 Z2926 57),(R Z6317 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4254 u90 90),(R Z7232 u88 88),(R u68 Z174 68)⟩,⟨(R Z1393 u95 95),(R Z5171 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5797 u48 48),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u128 Z3084 128),(R Z6506 u92 92),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z436,(R (R Z4396 u48 48) u93 93),(R Z7385 u47 47),Z436⟩,⟨Z1818,(R (R Z5356 u48 48) u90 90),Z1818,Z1818⟩,⟨Z2607,(R Z5986 u92 92),Z2607,Z2607⟩,⟨Z3465,(R Z6764 u80 80),Z3465,Z3465⟩⟩,⟨⟨Z811,Z4577,(R (R Z7513 u92 92) u95 95),Z811⟩,⟨(R Z2001 u47 47),Z5487,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2738 117),(R Z6157 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,(R (R Z6937 u80 80) u95 95),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4142 u86 86),(R Z7122 u92 92),(R u65 Z33 65)⟩,⟨Z1153,(R (R Z5076 u86 86) u90 90),(R (R Z7788 u47 47) u95 95),Z1153⟩,⟨Z2222,Z5697,Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z6353 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4298 u90 90),Z7265,(R Z249 u14 14)⟩,⟨(R u15 Z1567 15),(R (R Z5201 u48 48) u90 90),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u78 Z2378 78),(R Z5819 u48 48),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6601,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4478,(R Z7416 u80 80),Z535⟩,⟨(R u68 Z1859 68),(R Z5389 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6034,Z2660,Z2660⟩,⟨Z3531,Z6802,Z3531,Z3531⟩⟩,⟨⟨Z887,Z4609,Z7559,Z887⟩,⟨Z2071,(R Z5522 u93 93),Z2071,Z2071⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6190 u92 92),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3763,(R Z6975 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4170 u86 86),(R Z7177 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1207 u32 32),(R Z5098 u86 86),(R Z7827 u47 47),(R Z1207 u32 32)⟩,⟨Z2246,(R (R Z5732 u48 48) u103 103),Z2246,Z2246⟩,⟨(R u121 Z2980 121),(R Z6402 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4334,(R (R Z7296 u80 80) u92 92),(R (R Z332 u79 79) u103 103)⟩,⟨Z1724,Z5254,Z1724,Z1724⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5847 u48 48),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6654,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4512,(R (R (R Z7441 u47 47) u80 80) u92 92),(R u4 Z566 4)⟩,⟨Z1926,(R Z5411 u90 90),Z1926,Z1926⟩,⟨Z2680,Z6077,Z2680,Z2680⟩,⟨Z3581,Z6861,Z3581,Z3581⟩⟩,⟨⟨Z952,Z4646,(R Z7620 u47 47),Z952⟩,⟨(R u121 Z2117 121),(R (R Z5552 u48 48) u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2809 53),(R Z6233 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3801,(R (R Z7006 u47 47) u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4212 u103 103),(R (R Z7199 u47 47) u80 80),(R u4 Z157 4)⟩,⟨Z1341,(R Z5137 u86 86),Z1341,Z1341⟩,⟨Z2279,(R Z5769 u48 48),Z2279,Z2279⟩,⟨(R u121 Z3036 121),(R Z6462 u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4367,(R Z7339 u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1764,(R Z5297 u48 48),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5954,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z6728 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4542 u103 103),(R (R Z7471 u47 47) u80 80),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1963,(R (R Z5457 u48 48) u103 103),Z1963,Z1963⟩,⟨Z2715,Z6114,Z2715,Z2715⟩,⟨Z3641,(R Z6908 u95 95),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z984 4),Z4676,(R Z7669 u88 88),(R u4 Z984 4)⟩,⟨Z2160,(R Z5578 u93 93),Z2160,Z2160⟩,⟨Z2875,Z6278,Z2875,Z2875⟩,⟨Z3861,(R Z7038 u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3918 u93 93),Z7089,(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),Z4720,(R (R Z7720 u47 47) u92 92),(R Z1098 u30 30)⟩,⟨Z2188,(R Z5680 u48 48),Z2188,Z2188⟩,⟨(R u121 Z2930 121),(R Z6326 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4266 u90 90),(R (R Z7239 u92 92) u95 95),(R u1 Z186 1)⟩,⟨Z1410,(R (R Z5175 u48 48) u86 86),Z1410,Z1410⟩,⟨Z2344,Z5802,Z2344,Z2344⟩,⟨(R u128 Z3095 128),(R Z6518 u92 92),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z464,(R Z4406 u93 93),Z7393,Z464⟩,⟨(R u4 Z1828 4),(R (R (R Z5366 u48 48) u90 90) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,Z6001,Z2611,Z2611⟩,⟨Z3472,Z6777,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),Z4587,(R Z7533 u95 95),(R u65 Z843 65)⟩,⟨Z2033,(R Z5491 u48 48),Z2033,Z2033⟩,⟨(R u117 Z2742 117),Z6169,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,(R Z6942 u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4152 u86 86),(R Z7139 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1174,(R (R Z5082 u86 86) u90 90),Z7797,Z1174⟩,⟨Z2226,Z5702,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6365 u95 95),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4304 u90 90),Z7273,(R Z254 u14 14)⟩,⟨Z1571,(R Z5207 u90 90),Z1571,Z1571⟩,⟨Z2385,Z5824,Z2385,Z2385⟩,⟨(R u128 Z3243 128),Z6610,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4487 u48 48),(R (R (R Z7425 u80 80) u88 88) u95 95),(R Z544 u79 79)⟩,⟨(R u68 Z1864 68),(R Z5396 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,(R Z6042 u80 80),Z2665,Z2665⟩,⟨Z3546,(R Z6823 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R Z913 u86 86),Z4620,(R Z7571 u88 88),(R Z913 u86 86)⟩,⟨(R Z2078 u103 103),(R Z5528 u93 93),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2759 53),Z6206,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3780,(R Z6980 u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4177 u86 86),Z7183,(R u4 Z144 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5108 u48 48) u86 86) u93 93),(R Z7849 u47 47),(R u57 Z1242 57)⟩,⟨Z2266,(R Z5740 u103 103),Z2266,Z2266⟩,⟨(R u57 Z3001 57),Z6417,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4343 u48 48),(R Z7302 u80 80),(R u4 Z339 4)⟩,⟨Z1735,(R Z5267 u103 103),Z1735,Z1735⟩,⟨Z2485,Z5854,Z2485,Z2485⟩,⟨Z3323,Z6674,Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z4520 u103 103),(R (R Z7455 u80 80) u95 95),Z599⟩,⟨Z1937,(R Z5419 u93 93),Z1937,Z1937⟩,⟨Z2690,Z6085,Z2690,Z2690⟩,⟨Z3586,Z6884,Z3586,Z3586⟩⟩,⟨⟨Z961,(R Z4651 u48 48),(R (R Z7639 u88 88) u92 92),Z961⟩,⟨(R u121 Z2125 121),(R (R Z5559 u48 48) u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2819 53),Z6241,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3826,(R Z7013 u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4224,Z7209,(R u68 Z162 68)⟩,⟨Z1349,(R (R Z5147 u86 86) u103 103),Z1349,Z1349⟩,⟨Z2284,Z5775,Z2284,Z2284⟩,⟨(R u121 Z3040 121),(R Z6470 u88 88),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4376 u93 93),(R (R Z7350 u47 47) u92 92),(R u1 Z395 1)⟩,⟨Z1773,Z5311,Z1773,Z1773⟩,⟨Z2560,Z5962,Z2560,Z2560⟩,⟨Z3380,(R Z6736 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z707 15),Z4556,(R (R Z7476 u47 47) u80 80),(R u15 Z707 15)⟩,⟨Z1968,Z5465,Z1968,Z1968⟩,⟨(R u53 Z2721 53),(R Z6125 u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,(R Z6914 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z990 4),Z4681,(R Z7680 u88 88),(R u4 Z990 4)⟩,⟨Z2164,(R Z5585 u93 93),Z2164,Z2164⟩,⟨(R Z2883 u64 64),Z6286,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3873,Z7049,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R (R Z7070 u80 80) u88 88),(R u1 Z8 1)⟩,⟨Z1023,Z4692,(R (R Z7699 u92 92) u95 95),Z1023⟩,⟨Z2175,(R Z5662 u103 103),Z2175,Z2175⟩,⟨(R u57 Z2914 57),(R (R Z6301 u80 80) u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z167 68),Z4236,Z7221,(R u68 Z167 68)⟩,⟨Z1381,(R (R Z5158 u48 48) u86 86),Z1381,Z1381⟩,⟨Z2293,Z5782,Z2293,Z2293⟩,⟨Z3072,(R (R Z6482 u47 47) u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z421 65),(R Z4384 u93 93),(R (R Z7367 u47 47) u95 95),(R u65 Z421 65)⟩,⟨Z1789,(R (R Z5328 u90 90) u93 93),Z1789,Z1789⟩,⟨Z2597,Z5973,Z2597,Z2597⟩,⟨Z3417,(R Z6752 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z716 15),(R Z4564 u48 48),(R (R Z7483 u47 47) u80 80),(R u15 Z716 15)⟩,⟨Z1974,(R Z5474 u48 48),Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z6138,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R Z6923 u95 95),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3942,(R (R Z7109 u88 88) u95 95),(R u65 Z26 65)⟩,⟨Z1132,(R (R Z5057 u86 86) u90 90),(R (R Z7730 u47 47) u92 92),Z1132⟩,⟨(R Z2212 u47 47),(R Z5688 u48 48),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),(R (R Z6338 u47 47) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4287 u48 48) u90 90),(R Z7257 u95 95),(R u65 Z212 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5183 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2353,Z5808,Z2353,Z2353⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6577 u95 95),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4418 u93 93),(R Z7403 u80 80),(R Z490 u90 90)⟩,⟨(R u4 Z1837 4),(R (R Z5375 u48 48) u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2637,Z6014,Z2637,Z2637⟩,⟨Z3493,(R Z6785 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z859,(R Z4596 u48 48),(R Z7543 u47 47),Z859⟩,⟨Z2046,Z5499,Z2046,Z2046⟩,⟨(R u117 Z2748 117),Z6178,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,Z6953,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4161 u48 48) u86 86),(R Z7155 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5088 u86 86) u93 93),(R Z7805 u47 47),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2237,(R Z5716 u103 103),Z2237,Z2237⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6378,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4316 u93 93),(R Z7280 u47 47),(R u15 Z290 15)⟩,⟨(R u65 Z1692 65),Z5221,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z5836,Z2428,Z2428⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6621,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4496,(R (R (R Z7431 u47 47) u80 80) u88 88),(R u4 Z554 4)⟩,⟨(R u117 Z1903 117),(R (R Z5402 u48 48) u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,(R Z6054 u88 88),Z2671,Z2671⟩,⟨Z3566,(R Z6837 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z935,Z4632,(R Z7586 u92 92),Z935⟩,⟨Z2083,(R (R Z5538 u93 93) u103 103),Z2083,Z2083⟩,⟨(R u117 Z2780 117),Z6218,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3791,(R (R Z6989 u47 47) u92 92),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4187 u86 86),(R (R Z7191 u80 80) u92 92),(R u4 Z149 4)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5129 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2271,(R Z5751 u103 103),Z2271,Z2271⟩,⟨(R u57 Z3012 57),Z6434,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4354,Z7315,(R u4 Z347 4)⟩,⟨Z1746,(R Z5285 u48 48),Z1746,Z1746⟩,⟨(R u128 Z2494 128),Z5867,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3351,(R Z6702 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4528 u48 48) u103 103),(R Z7461 u80 80),(R u78 Z683 78)⟩,⟨Z1949,(R Z5428 u93 93),Z1949,Z1949⟩,⟨Z2697,Z6101,Z2697,Z2697⟩,⟨Z3595,Z6899,Z3595,Z3595⟩⟩,⟨⟨Z969,(R Z4658 u48 48),(R (R Z7656 u88 88) u95 95),Z969⟩,⟨Z2138,(R (R Z5567 u48 48) u93 93),Z2138,Z2138⟩,⟨(R u117 Z2834 117),(R Z6258 u95 95),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3835,Z7023,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R Z7076 u80 80),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),Z4700,(R (R Z7703 u92 92) u95 95),(R u53 Z1038 53)⟩,⟨Z2180,Z5666,Z2180,Z2180⟩,⟨(R u57 Z2920 57),(R (R Z6306 u80 80) u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z171 68),Z4244,(R (R Z7227 u88 88) u92 92),(R u68 Z171 68)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5165 u48 48) u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z5789 u48 48),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R Z3077 u64 64),(R Z6501 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4393 u48 48) u93 93),Z7381,(R u65 Z428 65)⟩,⟨Z1815,(R (R Z5337 u90 90) u93 93),Z1815,Z1815⟩,⟨Z2601,(R Z5981 u88 88),Z2601,Z2601⟩,⟨Z3428,Z6758,Z3428,Z3428⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4572,(R Z7506 u88 88),(R (R u15 Z729 15) u47 47)⟩,⟨Z1984,(R Z5481 u48 48),Z1984,Z1984⟩,⟨(R u53 Z2735 53),Z6149,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3707,(R Z6932 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4125 u86 86) u90 90),(R (R Z7115 u47 47) u88 88),(R u65 Z30 65)⟩,⟨Z1146,(R Z5070 u86 86),(R Z7783 u95 95),Z1146⟩,⟨Z2219,Z5693,Z2219,Z2219⟩,⟨(R u121 Z2940 121),(R Z6344 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4293 u90 90),(R Z7261 u95 95),(R u65 Z219 65)⟩,⟨Z1564,(R Z5191 u86 86),Z1564,Z1564⟩,⟨(R (R Z2370 u14 14) u48 48),Z5815,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3211,(R (R Z6590 u47 47) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z512 15),(R Z4472 u103 103),(R Z7409 u80 80),(R u15 Z512 15)⟩,⟨(R u68 Z1853 68),(R (R Z5383 u48 48) u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2648,Z6029,Z2648,Z2648⟩,⟨Z3501,(R Z6797 u95 95),Z3501,Z3501⟩⟩,⟨⟨Z877,Z4604,(R Z7554 u47 47),Z877⟩,⟨Z2067,Z5505,Z2067,Z2067⟩,⟨(R u117 Z2752 117),(R Z6186 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,Z6967,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4166 u86 86),Z7168,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1195,(R Z5093 u86 86),Z7821,Z1195⟩,⟨Z2241,(R (R Z5725 u48 48) u103 103),Z2241,Z2241⟩,⟨(R u57 Z2956 57),Z6393,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z310,(R Z4328 u103 103),Z7288,Z310⟩,⟨Z1706,(R Z5232 u93 93),Z1706,Z1706⟩,⟨(R Z2448 u103 103),(R Z5843 u48 48),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u128 Z3307 128),Z6638,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4502,(R (R Z7438 u80 80) u92 92),(R u4 Z561 4)⟩,⟨(R u117 Z1917 117),(R Z5407 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2677,Z6070,Z2677,Z2677⟩,⟨Z3574,Z6857,Z3574,Z3574⟩⟩,⟨⟨Z942,Z4638,(R Z7603 u95 95),Z942⟩,⟨(R u57 Z2102 57),(R (R Z5544 u48 48) u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2806,Z6225,Z2806,Z2806⟩,⟨Z3797,(R Z7003 u95 95),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4198 u93 93),(R Z7196 u80 80),(R u4 Z154 4)⟩,⟨(R Z1310 u30 30),(R Z5133 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2275,Z5765,Z2275,Z2275⟩,⟨(R u121 Z3027 121),(R (R Z6450 u88 88) u92 92),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4360,(R Z7335 u88 88),(R u68 Z361 68)⟩,⟨Z1761,(R Z5293 u48 48),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5886,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R Z6719 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z687 78),(R Z4538 u103 103),(R Z7466 u80 80),(R u78 Z687 78)⟩,⟨Z1957,Z5450,Z1957,Z1957⟩,⟨Z2707,(R Z6109 u80 80),Z2707,Z2707⟩,⟨Z3633,Z6904,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z978 4),(R Z4670 u48 48),(R Z7663 u88 88),(R u4 Z978 4)⟩,⟨Z2151,(R Z5574 u93 93),Z2151,Z2151⟩,⟨(R u117 Z2847 117),Z6273,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3858,Z7032,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R Z7080 u80 80),(R u1 Z16 1)⟩,⟨(R u117 Z1065 117),Z4708,(R Z7712 u92 92),(R u117 Z1065 117)⟩,⟨Z2185,Z5671,Z2185,Z2185⟩,⟨(R u57 Z2927 57),(R Z6318 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z175,(R (R Z4257 u90 90) u93 93),(R Z7234 u88 88),Z175⟩,⟨Z1398,(R (R Z5172 u48 48) u86 86),Z1398,Z1398⟩,⟨Z2325,(R Z5798 u48 48),Z2325,Z2325⟩,⟨Z3086,(R Z6510 u92 92),Z3086,Z3086⟩⟩,⟨⟨Z440,(R Z4397 u93 93),Z7386,Z440⟩,⟨(R u4 Z1822 4),(R Z5359 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,(R Z5994 u95 95),Z2608,Z2608⟩,⟨Z3469,(R Z6767 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),Z4578,(R Z7516 u92 92),(R u1 Z814 1)⟩,⟨(R Z2003 u47 47),(R Z5488 u48 48),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2739 117),(R Z6158 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,(R Z6939 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4143 u86 86),(R Z7123 u92 92),(R u65 Z34 65)⟩,⟨Z1154,(R (R Z5078 u86 86) u90 90),(R (R Z7791 u47 47) u95 95),Z1154⟩,⟨Z2223,Z5698,Z2223,Z2223⟩,⟨(R u121 Z2944 121),(R Z6354 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4300 u90 90),(R Z7269 u47 47),(R Z250 u14 14)⟩,⟨Z1568,(R Z5202 u90 90),Z1568,Z1568⟩,⟨Z2379,(R Z5820 u48 48),Z2379,Z2379⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6602,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),Z4480,(R Z7419 u80 80),(R Z540 u79 79)⟩,⟨(R u68 Z1860 68),(R (R Z5390 u48 48) u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6037,Z2661,Z2661⟩,⟨Z3534,(R Z6803 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z888,Z4610,(R Z7561 u47 47),Z888⟩,⟨Z2073,(R Z5523 u93 93),Z2073,Z2073⟩,⟨(R u53 Z2756 53),Z6201,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3775,(R Z6976 u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4174 u86 86),(R Z7179 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1208 u32 32),(R Z5099 u86 86),(R Z7834 u47 47),(R Z1208 u32 32)⟩,⟨Z2256,(R (R Z5734 u48 48) u103 103),Z2256,Z2256⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z6405 u92 92),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4338,(R (R Z7298 u80 80) u95 95),(R (R Z333 u79 79) u103 103)⟩,⟨Z1726,Z5257,Z1726,Z1726⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5849 u48 48),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z6658,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4514 u103 103),(R (R Z7442 u80 80) u92 92),(R u68 Z574 68)⟩,⟨Z1928,(R Z5412 u90 90),Z1928,Z1928⟩,⟨Z2683,Z6078,Z2683,Z2683⟩,⟨Z3582,Z6867,Z3582,Z3582⟩⟩,⟨⟨Z954,Z4647,(R (R (R Z7634 u88 88) u92 92) u95 95),Z954⟩,⟨(R u121 Z2119 121),(R Z5555 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2810 53),(R Z6234 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3803,(R Z7007 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4214,(R Z7200 u80 80),(R u4 Z158 4)⟩,⟨Z1344,(R (R (R Z5141 u48 48) u86 86) u103 103),Z1344,Z1344⟩,⟨Z2280,(R Z5770 u48 48),Z2280,Z2280⟩,⟨(R u121 Z3037 121),(R Z6465 u88 88),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z387,Z4368,(R Z7341 u88 88),Z387⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5957,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z6731,Z3375,Z3375⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4544 u103 103),(R Z7472 u80 80),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1964,(R Z5460 u103 103),Z1964,Z1964⟩,⟨Z2716,Z6117,Z2716,Z2716⟩,⟨Z3642,Z6910,Z3642,Z3642⟩⟩,⟨⟨(R u4 Z986 4),Z4678,(R Z7671 u88 88),(R u4 Z986 4)⟩,⟨Z2161,(R Z5580 u93 93),Z2161,Z2161⟩,⟨Z2878,(R Z6282 u47 47),Z2878,Z2878⟩,⟨Z3862,(R Z7042 u92 92),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3926,Z7090,(R u65 Z22 65)⟩,⟨(R Z1100 u30 30),Z4725,(R Z7721 u92 92),(R Z1100 u30 30)⟩,⟨Z2189,Z5681,Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R Z6328 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4272 u90 90) u103 103),(R Z7242 u92 92),(R u65 Z202 65)⟩,⟨(R Z1415 u32 32),(R (R Z5177 u48 48) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2345,Z5803,Z2345,Z2345⟩,⟨(R Z3102 u92 92),(R Z6525 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4408 u93 93),(R Z7395 u47 47),(R Z466 u14 14)⟩,⟨(R u4 Z1831 4),(R (R Z5369 u90 90) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,Z6002,Z2613,Z2613⟩,⟨Z3475,(R Z6779 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z845 65),Z4588,(R Z7535 u95 95),(R u65 Z845 65)⟩,⟨Z2034,(R Z5493 u48 48),Z2034,Z2034⟩,⟨(R u117 Z2743 117),Z6170,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,(R (R Z6943 u47 47) u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4154 u86 86),(R Z7141 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5083 u86 86) u90 90),Z7799,(R (R Z1176 u88 88) u95 95)⟩,⟨Z2228,Z5704,Z2228,Z2228⟩,⟨(R u57 Z2948 57),(R Z6366 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4310 u90 90),Z7274,(R u78 Z263 78)⟩,⟨(R u15 Z1572 15),(R Z5208 u93 93),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u78 Z2387 78),Z5827,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u128 Z3245 128),Z6613,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4488 u48 48),(R (R Z7426 u80 80) u88 88),(R Z545 u79 79)⟩,⟨Z1871,(R (R Z5397 u48 48) u90 90),Z1871,Z1871⟩,⟨Z2666,Z6045,Z2666,Z2666⟩,⟨Z3547,(R Z6825 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z914 u90 90),(R Z4621 u48 48),(R Z7574 u88 88),(R Z914 u90 90)⟩,⟨(R Z2079 u103 103),(R Z5529 u93 93),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2760 53),Z6210,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3784,(R (R Z6983 u92 92) u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4178 u86 86),(R Z7185 u47 47),(R u4 Z145 4)⟩,⟨(R u57 Z1248 57),(R (R Z5109 u86 86) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u48 48),(R Z5742 u103 103),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3002 57),Z6418,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4344 u48 48),(R (R Z7304 u47 47) u80 80),(R u4 Z340 4)⟩,⟨Z1736,(R Z5270 u48 48),Z1736,Z1736⟩,⟨(R u128 Z2486 128),Z5856,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3325,(R Z6678 u47 47),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z615 15),(R Z4522 u103 103),(R (R Z7456 u80 80) u95 95),(R u15 Z615 15)⟩,⟨Z1939,(R Z5423 u93 93),Z1939,Z1939⟩,⟨Z2692,Z6086,Z2692,Z2692⟩,⟨Z3589,Z6887,Z3589,Z3589⟩⟩,⟨⟨Z964,(R Z4652 u48 48),(R (R (R Z7640 u47 47) u88 88) u92 92),Z964⟩,⟨(R u121 Z2126 121),(R Z5562 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2820 53),(R Z6245 u88 88),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3827,Z7014,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4226 u48 48),Z7210,(R u68 Z163 68)⟩,⟨Z1358,(R (R Z5150 u48 48) u86 86),Z1358,Z1358⟩,⟨Z2289,Z5776,Z2289,Z2289⟩,⟨(R u121 Z3041 121),(R Z6473 u88 88),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4378 u93 93) u103 103),(R Z7351 u92 92),(R u1 Z396 1)⟩,⟨Z1776,(R (R Z5320 u48 48) u90 90),Z1776,Z1776⟩,⟨Z2576,Z5965,Z2576,Z2576⟩,⟨Z3382,Z6740,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z708 15),Z4560,(R Z7477 u80 80),(R u15 Z708 15)⟩,⟨Z1969,(R Z5466 u48 48),Z1969,Z1969⟩,⟨(R u53 Z2722 53),(R Z6126 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,Z6915,Z3675,Z3675⟩⟩,⟨⟨(R u68 Z999 68),Z4682,(R (R Z7682 u47 47) u88 88),(R u68 Z999 68)⟩,⟨Z2166,(R Z5653 u103 103),Z2166,Z2166⟩,⟨Z2891,(R Z6293 u80 80),Z2891,Z2891⟩,⟨Z3874,(R Z7050 u47 47),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32022 ok32022)
