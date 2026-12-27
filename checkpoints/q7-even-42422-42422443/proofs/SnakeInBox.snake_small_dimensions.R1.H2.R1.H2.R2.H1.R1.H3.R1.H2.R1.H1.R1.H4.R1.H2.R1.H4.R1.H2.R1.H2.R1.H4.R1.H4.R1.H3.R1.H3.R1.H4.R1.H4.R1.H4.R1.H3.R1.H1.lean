import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def s33418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 7674728322658879438870) (lf 90117)) (node (lf 122608365592727) (lf 1080966174076698682) (lf 122608365592727) (lf 122608365592727)) (node (lf 1414164371814629418) (lf 7527136373262611120182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909938719) (lf 1130504673351368752) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1138699) (lf 3342661) (lf 7674674284960909033504) (lf 1138699)) (node (lf 127005875298467) (lf 5772050437) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115557171377) (lf 1144026468423663680) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454243941) (lf 8117206980551277395980) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5570207763) (lf 3252619) (lf 8117450194722365145136) (lf 5570207763)) (node (lf 11879669903) (lf 8412490003615593103390) (lf 11879669903) (lf 11879669903)) (node (lf 13893198019) (lf 1035953265466703958) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 7231817309306648477710) (lf 17114734831) (lf 17114734831))) (node (node (lf 8043618172539877081226) (lf 1080958477629521964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103915996995733) (lf 1144016571476688940) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448465) (lf 1022413882503069718) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 6789194534027151147028) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3178789) (lf 7231844337501482516506) (lf 1204359)) (node (lf 12953329823) (lf 105562176667712) (lf 12953329823) (lf 12953329823)) (node (lf 103916399665325) (lf 8486484158687564480566) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967087265) (lf 1022424879901212728) (lf 14967087265) (lf 14967087265))) (node (node (lf 9887797105876965343236) (lf 3342673) (lf 8117450185926272122912) (lf 9887797105876965343236)) (node (lf 12416524455) (lf 119852807929861) (lf 12416524455) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 1144039662563393600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241449) (lf 846764700271378444) (lf 15638241449) (lf 15638241449))) (node (node (lf 10182836929063844724740) (lf 112159246352389) (lf 8191345261806441168952) (lf 10182836929063844724740)) (node (lf 1071961176328683662) (lf 1144016570537164830) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 112713566560397) (lf 1022405085738827788) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 8191093037137563779086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832607393) (lf 98965106901044) (lf 14832607393) (lf 14832607393)) (node (lf 31339772796951) (lf 8412643133699505373228) (lf 31339772796951) (lf 31339772796951)) (node (lf 119860928987282) (lf 103364428587034) (lf 119860928987282) (lf 119860928987282)) (node (lf 2089211) (lf 6789095455934860443670) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3211569) (lf 855787293628678170) (lf 1220741)) (node (lf 55528894275619) (lf 927853682484691020) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200686117051) (lf 918836584202731578) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859779) (lf 120958896332892) (lf 1859779) (lf 1859779))) (node (node (lf 113810124972175) (lf 3539291) (lf 855787294299766820) (lf 113810124972175)) (node (lf 11611234443) (lf 1035947770123173978) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878448541828) (lf 1080976068271849548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056431) (lf 8117423153333391573004) (lf 2056431) (lf 2056431))) (node (node (lf 1677910037) (lf 927828393717252126) (lf 8191237178713918963774) (lf 1677910037)) (node (lf 106114751766697) (lf 8486430102297896402974) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232104501263) (lf 1022401787338113038) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 999902480899489806) (lf 958515) (lf 958515))) (node (node (lf 18144022421519) (lf 100064618512438) (lf 18144022421519) (lf 18144022421519)) (node (lf 100617327796375) (lf 7527091336166825705524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1022425977802244128) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 8191075027137100775446) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204805) (lf 3309881) (lf 6494001599448057430048) (lf 204805)) (node (lf 8412490009117514285188) (lf 113255335444485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 139650459680826) (lf 17114325151) (lf 17114325151)) (node (lf 9003056068993060733092) (lf 1022438074980466758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 3211625) (lf 8191210143922015158310) (lf 5436088337)) (node (lf 103915460059277) (lf 1080990363466727526) (lf 103915460059277) (lf 103915460059277)) (node (lf 4899528773) (lf 1144039663502917710) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 5682272792713718054926) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671579283) (lf 819749699107340332) (lf 8191345269503022563398) (lf 10671579283)) (node (lf 12148170899) (lf 6715425585324827770924) (lf 12148170899) (lf 12148170899)) (node (lf 131406606491791) (lf 1022405086275698708) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056403) (lf 7674521155976508391444) (lf 2056403) (lf 2056403))) (node (node (lf 86441664369572614550798358) (lf 864793392096739386) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94298575369917379513745432) (lf 1144026467618357300) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9224371956933029675162) (lf 1022438072698765348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 8560081966206000955414) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 8191246163922941165590) (lf 286727)) (node (lf 8191210140627843104918) (lf 139650459451399) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834533905444192282) (lf 918834385313693750) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967070927) (lf 1022421580829409328) (lf 14967070927) (lf 14967070927))) (node (node (lf 2885804043) (lf 3342663) (lf 855787294031331360) (lf 2885804043)) (node (lf 2751782949) (lf 119855693643860) (lf 2751782949) (lf 2751782949)) (node (lf 869299194305052832) (lf 1144027567935307840) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 62129454227529) (lf 7231790286609372577804) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3375485) (lf 8560226095687728234544) (lf 10403094675)) (node (lf 16040583345) (lf 1144013272002232350) (lf 16040583345) (lf 16040583345)) (node (lf 14698504331) (lf 8486529214475047567450) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 8191048001141289992206) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832378011) (lf 139649520558124) (lf 14832378011) (lf 14832378011)) (node (lf 134702859493557) (lf 864785692227010604) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178579089) (lf 855766399216762902) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089207) (lf 8117396136133673811988) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335435) (lf 3309861) (lf 8191075029336124031002) (lf 1335435)) (node (lf 1581217) (lf 1026926274868150277) (lf 1581217) (lf 1581217)) (node (lf 12953559221) (lf 8855464076158700388406) (lf 12953559221) (lf 12953559221)) (node (lf 1810641) (lf 1130524465097834552) (lf 1810641) (lf 1810641))) (node (node (lf 11610988683) (lf 3473749) (lf 8117459193125526880288) (lf 11610988683)) (node (lf 15637749925) (lf 125353386082390) (lf 15637749925) (lf 15637749925)) (node (lf 46734412161093) (lf 927853679196356684) (lf 46734412161093) (lf 46734412161093)) (node (lf 893003) (lf 8191075021639542636556) (lf 893003) (lf 893003))) (node (node (lf 98966046916740) (lf 126452897726469) (lf 999903583498125374) (lf 98966046916740)) (node (lf 11216124826914660876304) (lf 864777995645616158) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121509793800333) (lf 1022418279878557708) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856689) (lf 8560036925811680657422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832607373) (lf 1035926879402246196) (lf 14832607373) (lf 14832607373)) (node (lf 31339772698647) (lf 1080958476085788716) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879364) (lf 990876587061379098) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 893021) (lf 7305604289999667413014) (lf 893021) (lf 893021)))) (node (node (node (lf 122887) (lf 3326257) (lf 7231979445490303877146) (lf 122887)) (node (lf 88255274414891845003001860) (lf 112155958018053) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 8855355991966666555450) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971941) (lf 127558584074344) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13892706443) (lf 3514795) (lf 7231979450987862016036) (lf 13892706443)) (node (lf 12550758563) (lf 139652607197189) (lf 12550758563) (lf 12550758563)) (node (lf 56630687899719) (lf 8855419052257054507084) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859755) (lf 8560172032700990390284) (lf 1859755) (lf 1859755))) (node (node (lf 3825410069) (lf 86870478995486) (lf 8191345265104976052286) (lf 3825410069)) (node (lf 132503030833297) (lf 1080950779504394270) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609573945547) (lf 1022408384407977998) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 8191210130727875624974) (lf 811059) (lf 811059))) (node (node (lf 52229017165839) (lf 981884783251111990) (lf 52229017165839) (lf 52229017165839)) (node (lf 135801968320663) (lf 8043618184630142189620) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 1022438072430329888) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 846766899965755414) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3440955) (lf 8117315077937450762272) (lf 598033)) (node (lf 1368103) (lf 981897974504865797) (lf 1368103) (lf 1368103)) (node (lf 35738356228129) (lf 1144034164602519610) (lf 35738356228129) (lf 35738356228129)) (node (lf 65427989127239) (lf 1022439175163199568) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 11879456911) (lf 3359083) (lf 7010591507102250238000) (lf 11879456911)) (node (lf 130304812916909) (lf 139653412872294) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028805) (lf 131948912230484) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 846759202847375374) (lf 16175177957) (lf 16175177957))) (node (node (lf 12550627475) (lf 864785695381127212) (lf 8560289163674697580624) (lf 12550627475)) (node (lf 12550824099) (lf 7527091331768779194412) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297806) (lf 1022418280415428628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1728691) (lf 6789095454835348815892) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 102263507550266) (lf 88521357582479) (lf 88521357582479)) (node (lf 11511056563710483300376) (lf 981883680853770292) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810525) (lf 1022418281623388198) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 8191183113528157863958) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 8560226081394077073430) (lf 286739)) (node (lf 1318945) (lf 918839886160166976) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029098) (lf 8855364996966898057270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14966972575) (lf 1130517867491098672) (lf 14966972575) (lf 14966972575))) (node (node (lf 13624254603) (lf 3490125) (lf 999902482107449376) (lf 13624254603)) (node (lf 3288670245) (lf 126450682986501) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 139650862317632) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960348811304) (lf 7674521151578461880332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013723795) (lf 3473789) (lf 855787295641944120) (lf 12013723795)) (node (lf 12819161231) (lf 8412535039611866890270) (lf 12819161231) (lf 12819161231)) (node (lf 51132727140421) (lf 1144040764490956900) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958095) (lf 846764700405596174) (lf 1958095) (lf 1958095))) (node (node (lf 12684845197) (lf 864790088797028357) (lf 12684845197) (lf 12684845197)) (node (lf 103915996881045) (lf 7600977387255553949740) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1022431474689376278) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 8191210134026410508308) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597603) (lf 3260711) (lf 7305658335394219212826) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 1035933476472012864) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564735) (lf 1144046258962169910) (lf 1564735) (lf 1564735)) (node (lf 122060556337312) (lf 124807321976894) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 13758734477) (lf 3424599) (lf 8560226086891635212320) (lf 13758734477)) (node (lf 8560118009301034123428) (lf 17046355973) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926090784102505085681668) (lf 112155958083660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 614443) (lf 7231916387398939181068) (lf 614443) (lf 614443))) (node (node (lf 84023517438318590189256710) (lf 819742002525945886) (lf 999907981544636486) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 7600977379558972555294) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 1022424876948422668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919587504) (lf 8191147080333092323342) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 990895282853200012) (lf 139650057429044) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 93696104730989123407855638) (lf 1080958476085805100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 1022407286104293408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1148555360443678942) (lf 6493974572352735019030) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1171591) (lf 3506485) (lf 8117450182627737239578) (lf 1171591)) (node (lf 99517413499043) (lf 1026932871938015237) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309471) (lf 1144027567532654650) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076771388835266596) (lf 1130525565012131902) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1140973581) (lf 3457381) (lf 8191345250811324891172) (lf 1140973581)) (node (lf 11068262641749675245580) (lf 1035953267547095140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 98531217785703672605851654) (lf 8855473095452583051340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023323630321834) (lf 8560226075896518934540) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 50029859659787) (lf 1026907585385365534) (lf 8560181070686570725444) (lf 50029859659787)) (node (lf 1466419) (lf 8412697169198452523038) (lf 1466419) (lf 1466419)) (node (lf 122609573945487) (lf 1130504671069667342) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 8117504219226196017166) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915351) (lf 1035927978913873974) (lf 52228882915351) (lf 52228882915351)) (node (lf 9076626847213796245654) (lf 864790090139303988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 1044959918857977888) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 7010555469509138186272) (lf 79791760605869320014184452)) (node (lf 10847144912192706764806) (lf 1035941173053407310) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362592289) (lf 1144040761672384570) (lf 4362592289) (lf 4362592289)) (node (lf 108203214782563847118798886) (lf 1022439175968505948) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 3285391) (lf 8560118009296671146032) (lf 14026940557)) (node (lf 130304812884109) (lf 139654083960944) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 1080983764853276756) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 7674521152677973508110) (lf 15906676909) (lf 15906676909))) (node (node (lf 14698373275) (lf 94566926172204) (lf 14698373275) (lf 14698373275)) (node (lf 29140480991253) (lf 8412535047308448284716) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434573) (lf 1022425976996937748) (lf 62127843434573) (lf 62127843434573)) (node (lf 958549) (lf 846764700808249364) (lf 958549) (lf 958549))) (node (node (lf 87421577519247) (lf 102263641784378) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526455) (lf 1144039661758087220) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1022421580158320678) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 936852086653059094) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 6493974574551758274586) (lf 1204357)) (node (lf 1297071879269629976) (lf 105562042433600) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9224227823600260169882) (lf 139650191228982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699514015) (lf 103366441852984) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 13624369291) (lf 3490127) (lf 8117423164328507850784) (lf 13624369291)) (node (lf 7046832169) (lf 17046339589) (lf 7046832169) (lf 7046832169)) (node (lf 14161584323) (lf 8412697187890150195264) (lf 14161584323) (lf 14161584323)) (node (lf 16175145191) (lf 8117261023746805940236) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 3178881) (lf 1044938479991849016) (lf 7748434236364146507923)) (node (lf 1071961176731369638) (lf 7527109338470707314718) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939109294114947140) (lf 1022395190134030348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194641) (lf 7674566188674247294990) (lf 7584194641) (lf 7584194641))) (node (node (lf 12684894357) (lf 927840488345157684) (lf 12684894357) (lf 12684894357)) (node (lf 9002839869819446395028) (lf 8855355984270085161004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586627) (lf 1130525562327777302) (lf 6107586627) (lf 6107586627)) (node (lf 2007273) (lf 8191345242015231868948) (lf 2007273) (lf 2007273)))) (node (node (node (lf 172037) (lf 3440941) (lf 8117360110635189665818) (lf 172037)) (node (lf 11476983971) (lf 139650862719040) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148511) (lf 8486367067296275890234) (lf 34638576148511) (lf 34638576148511)) (node (lf 811075) (lf 124807858847814) (lf 811075) (lf 811075))) (node (node (lf 9961593089371192508422) (lf 3391835) (lf 846768000416923684) (lf 9961593089371192508422)) (node (lf 3959775243) (lf 1026940568519524357) (lf 3959775243) (lf 3959775243)) (node (lf 125907840311491) (lf 1080976068271833164) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056429) (lf 7231952416195958210572) (lf 2056429) (lf 2056429))) (node (node (lf 86871553228934) (lf 864777998799732766) (lf 1044949475376562256) (lf 86871553228934)) (node (lf 16174686377) (lf 8412634118803669221406) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 1022439170599796748) (lf 1695823) (lf 1695823)) (node (lf 1085497268139327664) (lf 8191183109130111352846) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18144022454295) (lf 864791193073483830) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015777091735) (lf 1144034163662995500) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 103364831240224) (lf 65426780905495) (lf 65426780905495)) (node (lf 9408965512754617893054) (lf 7231844335302459260950) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 139271) (lf 3522871) (lf 6493992592248802672672) (lf 139271)) (node (lf 125905692598437) (lf 139651667558405) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 139650459664442) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 1022438074846249028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731789) (lf 3408231) (lf 8560081975002093977638) (lf 2214731789)) (node (lf 103915728511147) (lf 139653278367749) (lf 103915728511147) (lf 103915728511147)) (node (lf 113263053914246) (lf 139651801841742) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584194637) (lf 5903624714399380570126) (lf 7584194637) (lf 7584194637))) (node (node (lf 10404224882845061103626) (lf 139648581017630) (lf 8560280149878373056580) (lf 10404224882845061103626)) (node (lf 3959873587) (lf 8486529181489698734110) (lf 3959873587) (lf 3959873587)) (node (lf 122609439694991) (lf 1022425976594284558) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651))) (node (node (lf 34636696838159) (lf 139650190983175) (lf 34636696838159) (lf 34636696838159)) (node (lf 35737953558581) (lf 7600977391653600460852) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066907) (lf 103365099675684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 7231916392896497319958) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3195205) (lf 8560081971703559094304) (lf 1187973)) (node (lf 15503532199) (lf 139651801792517) (lf 15503532199) (lf 15503532199)) (node (lf 4362477601) (lf 8043699256020504772672) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394278) (lf 5682236762817187397644) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 1044938479454978096) (lf 7674638256168252850316)) (node (lf 8707709976289488486540) (lf 7600833264370896437278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 139654083772500) (lf 13893214411) (lf 13893214411)) (node (lf 7584211047) (lf 5903651735997144842254) (lf 7584211047) (lf 7584211047))) (node (node (lf 120407194820747) (lf 1026915281966759980) (lf 120407194820747) (lf 120407194820747)) (node (lf 11363716796102272647188) (lf 837764094328520748) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12396716465226405969936) (lf 1022401787874983958) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852433461) (lf 8117288049742616723476) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076303) (lf 1026922978548154426) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526441) (lf 8412553067204515938358) (lf 12953526441) (lf 12953526441)) (node (lf 14832853197) (lf 1130517866820010022) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 7674701301061115166742) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3293463) (lf 8117450180428713984022) (lf 286725)) (node (lf 122608365592719) (lf 1080966174210916410) (lf 122608365592719) (lf 122608365592719)) (node (lf 1414164371814629402) (lf 1144019870682710070) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909873183) (lf 103365904982064) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1006739467) (lf 3162439) (lf 8117396142730743578656) (lf 1006739467)) (node (lf 15503646887) (lf 8926183508) (lf 15503646887) (lf 15503646887)) (node (lf 106115288670369) (lf 927847081992372288) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 8190993956846249820172) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812127763) (lf 3449251) (lf 8560172052492199690288) (lf 1812127763)) (node (lf 12819243175) (lf 8855211861385427648542) (lf 12819243175) (lf 12819243175)) (node (lf 14698537163) (lf 139653278367830) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 7305604285601620901902) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805797013) (lf 139649519812613) (lf 10805797013) (lf 10805797013)) (node (lf 99517816152213) (lf 7527136367765052981292) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595473) (lf 1022418280549646358) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986798679) (lf 7674638249566820237332) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335431) (lf 3195173) (lf 7305631313796454940698) (lf 1335431)) (node (lf 1319071) (lf 981890277923356677) (lf 1319071) (lf 1319071)) (node (lf 12685107381) (lf 8855419040162426601526) (lf 12685107381) (lf 12685107381)) (node (lf 1827025) (lf 1130512370469748792) (lf 1827025) (lf 1827025))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 8191237162221244547104) (lf 81000834017446539126980612)) (node (lf 15637749927) (lf 119855693643862) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 1144040762075037760) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 7231844329804901122060) (lf 16175145129) (lf 16175145129))) (node (node (lf 10182981044251920580612) (lf 9060384773) (lf 882809993186279486) (lf 10182981044251920580612)) (node (lf 1450033) (lf 7527136360068471586846) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 8560027918612425900046) (lf 7583965233) (lf 7583965233))) (node (node (lf 12684796045) (lf 981883680853491717) (lf 12684796045) (lf 12684796045)) (node (lf 34638441930791) (lf 8855364991469339918380) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995625029) (lf 124807187480602) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056411) (lf 846761402407534614) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1351813) (lf 3244337) (lf 936852086921494554) (lf 1351813)) (node (lf 55528894341157) (lf 112155823800325) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 918836584336949306) (lf 12953575607) (lf 12953575607)) (node (lf 1859747) (lf 124809335242844) (lf 1859747) (lf 1859747))) (node (node (lf 13892722831) (lf 3342685) (lf 936852087592583204) (lf 13892722831)) (node (lf 1400995) (lf 1080983764853276677) (lf 1400995) (lf 1400995)) (node (lf 125358017388676) (lf 139651667640396) (lf 125358017388676) (lf 125358017388676)) (node (lf 1958091) (lf 8191210129628363997196) (lf 1958091) (lf 1958091))) (node (node (lf 2214797335) (lf 86870344761374) (lf 8191246185913173721150) (lf 2214797335)) (node (lf 132503030833321) (lf 8855364983772758523934) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465414) (lf 1022405085873045518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 1044938477173276686) (lf 974947) (lf 974947))) (node (node (lf 34636831121431) (lf 100064484311094) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189267) (lf 1022431475360464928) (lf 52233044189267) (lf 52233044189267)) (node (lf 3227907) (lf 8560009908611962896406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335877) (lf 3326265) (lf 6789149504627947126816) (lf 335877)) (node (lf 8412526037914533249156) (lf 113258623828046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9371810785588751548574) (lf 8412697184591615311930) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9003074083391570215076) (lf 1022439174492110918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3228009) (lf 8191345251910836518950) (lf 5436219409)) (node (lf 103915728511141) (lf 139653412601861) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 1144040763014561870) (lf 5436416071) (lf 5436416071)) (node (lf 893005) (lf 5903633721598635327502) (lf 893005) (lf 893005))) (node (node (lf 10671579275) (lf 837764092583575557) (lf 8560280150977884684358) (lf 10671579275)) (node (lf 12550856883) (lf 1144013272941756460) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297862) (lf 1022407285298987028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056371) (lf 8191029990041315360788) (lf 2056371) (lf 2056371))) (node (node (lf 86441664369572064459407374) (lf 918836587625283642) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511056563710617616424) (lf 1144027567130001460) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956933029609626) (lf 1022439172210409508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 846777895082197014) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 8560181045397803286550) (lf 155659)) (node (lf 8191210140627843104910) (lf 139650460082234) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559963) (lf 8043699250522946633782) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587355) (lf 1022424879364341808) (lf 17114587355) (lf 17114587355))) (node (node (lf 9597722763) (lf 3375437) (lf 882808891795603488) (lf 9597722763)) (node (lf 3288670247) (lf 119855827861588) (lf 3288670247) (lf 3288670247)) (node (lf 869299194036617376) (lf 105558888316992) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454227497) (lf 5903633720499123699724) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013707411) (lf 3391869) (lf 8191345257408394657840) (lf 12013707411)) (node (lf 16040468623) (lf 6863008537417445982238) (lf 16040468623) (lf 16040468623)) (node (lf 8043708269824413548682) (lf 1144039664308224090) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958119) (lf 6125039686479826386958) (lf 1958119) (lf 1958119))) (node (node (lf 10403094669) (lf 819754097153851444) (lf 10403094669) (lf 10403094669)) (node (lf 101716973625493) (lf 8043645201829859950636) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948497) (lf 1022424877619511318) (lf 16174948497) (lf 16174948497)) (node (lf 2023655) (lf 855787293226024980) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3162407) (lf 8560009910810986151962) (lf 1597579)) (node (lf 12953329809) (lf 1026926277083037760) (lf 12953329809) (lf 12953329809)) (node (lf 12953559213) (lf 1144039661892304950) (lf 12953559213) (lf 12953559213)) (node (lf 1810593) (lf 1130525564609478712) (lf 1810593) (lf 1810593))) (node (node (lf 13758472331) (lf 3490133) (lf 8191246169420499304480) (lf 13758472331)) (node (lf 12416589993) (lf 126452897726550) (lf 12416589993) (lf 12416589993)) (node (lf 55530505183301) (lf 8043708269816829296716) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 8560009903114404757516) (lf 892971) (lf 892971))) (node (node (lf 1237015) (lf 17046757381) (lf 936856487249707076) (lf 1237015)) (node (lf 11216124835161333628944) (lf 8043645194133278556190) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 130305886822541) (lf 103363489062924) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 7010555459613533536270) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 846764701211852940) (lf 1080962875676033076) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 65424767508503) (lf 139649520140332) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 1022438072027676698) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 208914994790492) (lf 7674539171474529533974) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 188423) (lf 3375413) (lf 7674701303260138422298) (lf 188423)) (node (lf 95119098552483) (lf 112159246434380) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 1144026468021010490) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 138004280082536) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13892837519) (lf 3375461) (lf 8117423166527531106340) (lf 13892837519)) (node (lf 12550758539) (lf 139652607549530) (lf 12550758539) (lf 12550758539)) (node (lf 47834057990211) (lf 1144034165810479180) (lf 47834057990211) (lf 47834057990211)) (node (lf 2056395) (lf 8117459182130410602508) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 981871589111578654) (lf 8560289153779092930622) (lf 3825475609)) (node (lf 132504104607913) (lf 139648580616222) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912858300559) (lf 1130494775464869902) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 8117450176030667472910) (lf 679987) (lf 679987))) (node (node (lf 52231030448159) (lf 981884783385329718) (lf 52231030448159) (lf 52231030448159)) (node (lf 7010591510958326464662) (lf 8855274923874838855732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625001034) (lf 1130524463487221792) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 8191093041535610290198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335897) (lf 3473723) (lf 8560036935707285307424) (lf 335897)) (node (lf 10846928731713944436742) (lf 981897977524863054) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362592313) (lf 8855464078357723643962) (lf 4362592313) (lf 4362592313)) (node (lf 65427989127207) (lf 1044959922079203408) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14026940559) (lf 3391851) (lf 7674674293757002055728) (lf 14026940559)) (node (lf 130304007577741) (lf 139654083772421) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 17046356052) (lf 7047094345) (lf 7047094345)) (node (lf 16175177933) (lf 7010438366023221690382) (lf 16175177933) (lf 16175177933))) (node (node (lf 14698111123) (lf 918828887084204037) (lf 8560289170271767347292) (lf 14698111123)) (node (lf 12550824083) (lf 7600878308063751618604) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 103364025933844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056518695862450) (lf 6125039689778361270292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282391) (lf 102263641767994) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115288719541) (lf 1080962874132316212) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398294605) (lf 103365233893414) (lf 51133398294605) (lf 51133398294605)) (node (lf 3260687) (lf 8560117995003019984918) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3244321) (lf 8191345243114743496726) (lf 548883)) (node (lf 35736342749201) (lf 927847081589604357) (lf 35736342749201) (lf 35736342749201)) (node (lf 9224227824150620029082) (lf 1144027567264219190) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587295) (lf 1022438073504071728) (lf 17114587295) (lf 17114587295))) (node (node (lf 10403045515) (lf 3408207) (lf 1044938478381236256) (lf 10403045515)) (node (lf 3825541157) (lf 131948912214021) (lf 3825541157) (lf 3825541157)) (node (lf 97322144410151951708749891) (lf 1026926274868330560) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13282160193960214593576) (lf 8117243009348296425484) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161207443) (lf 3506557) (lf 936852088934760504) (lf 14161207443)) (node (lf 16040386703) (lf 8486322015906839314462) (lf 16040386703) (lf 16040386703)) (node (lf 44535388872717) (lf 1144046262049177700) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7010483402019495477262) (lf 1974385) (lf 1974385))) (node (node (lf 14832328845) (lf 864790093427638324) (lf 14832328845) (lf 14832328845)) (node (lf 6936804533563976614036) (lf 918828887755554860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107603027) (lf 1130517865746268182) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 8560181044298291658772) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 6789194537325686030362) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1080969472611582016) (lf 11208532131) (lf 11208532131)) (node (lf 35738356244535) (lf 7527136375461634375738) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 107764756799556) (lf 1859683) (lf 1859683))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 8191345248612301635616) (lf 7527046280383705464964)) (node (lf 1400875) (lf 17046741078) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 981896874993287244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164704931299370) (lf 7674638245168773726220) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 84023517546404981246148614) (lf 837756401035460638) (lf 1044943977818423366) (lf 84023517546404981246148614)) (node (lf 11879686289) (lf 918821191039942686) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 1022425976460066828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8892402629997261095088) (lf 8560081961807954444302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 990895282450497676) (lf 837769595174993974) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 93696104730988573316399126) (lf 139649520156716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509764628) (lf 1022408385615937568) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1148555360443678910) (lf 6789122477532624715798) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1237127) (lf 3522869) (lf 8117504225823265783834) (lf 1237127)) (node (lf 125905692565667) (lf 1035940073541779532) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866551) (lf 981886979388637242) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132933) (lf 1044959920871243838) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2214731791) (lf 3506533) (lf 8560280132286187012132) (lf 2214731791)) (node (lf 11068532859376786292772) (lf 1035953267681312868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 98531217821732469624815622) (lf 1144040762880344140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 8191345237617185357836) (lf 1941613) (lf 1941613))) (node (node (lf 50031738740763) (lf 1035914784774340638) (lf 8191291225207982391364) (lf 50031738740763)) (node (lf 3691421747) (lf 8486484145493424947230) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 103363623280654) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007251) (lf 8560226076996030562318) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870927) (lf 1080963975187660854) (lf 34636696870927) (lf 34636696870927)) (node (lf 9076653869361651826838) (lf 8043645206227906461748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 1022408385884373028) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1106053) (lf 3547567) (lf 7674638256163890004000) (lf 1106053)) (node (lf 11342766243) (lf 1080977167783411717) (lf 11342766243) (lf 11342766243)) (node (lf 35737953509409) (lf 1144046259230605370) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214782563297027211302) (lf 1044959922884509788) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879587985) (lf 3482023) (lf 936852088397889584) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 6715389548831227346974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 139652607197268) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 8117243010447808053262) (lf 15906480301) (lf 15906480301))) (node (node (lf 102815008776339) (lf 94567060389932) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 8486322023603420708908) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 1022438071625023508) (lf 62127843418185) (lf 62127843418185)) (node (lf 958517) (lf 7231844334202947633172) (lf 958517) (lf 958517))) (node (node (lf 105014032031895) (lf 981886979388424197) (lf 105014032031895) (lf 105014032031895)) (node (lf 12416639145) (lf 1144040761269731380) (lf 12416639145) (lf 12416639145)) (node (lf 1567303803656110156) (lf 1022424878693253158) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3195157) (lf 990895282181603350) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3359011) (lf 6789122479731647971354) (lf 1335429)) (node (lf 1297071879269629968) (lf 105562176651328) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115557187765) (lf 1080963973643943990) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144036915530023070) (lf 124807187726392) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 8191210140623480274976) (lf 7453250302387237781643)) (node (lf 7046897705) (lf 17046741076) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 1144034165005172800) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 6125039685380314759180) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3309953) (lf 7674701319752812838968) (lf 1220629)) (node (lf 1071953479747289230) (lf 8043618172535514284062) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827939109294114947084) (lf 1022398488668962828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194609) (lf 8117288046444081840142) (lf 7584194609) (lf 7584194609))) (node (node (lf 14832378005) (lf 98964972666932) (lf 14832378005) (lf 14832378005)) (node (lf 9002857884217955877012) (lf 1144026467081486380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586579) (lf 1044959918186889238) (lf 6107586579) (lf 6107586579)) (node (lf 2007225) (lf 5903651740395191353366) (lf 2007225) (lf 2007225)))) (node (node (node (lf 303109) (lf 3457325) (lf 8560081968405024210970) (lf 303109)) (node (lf 12013854883) (lf 139650862153735) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405495) (lf 8855301948771138011194) (lf 106115691405495) (lf 106115691405495)) (node (lf 811043) (lf 138001998381126) (lf 811043) (lf 811043))) (node (node (lf 9961593097067841052678) (lf 3440987) (lf 8117360116132747804708) (lf 9961593097067841052678)) (node (lf 1417387) (lf 1026940570734198874) (lf 1417387) (lf 1417387)) (node (lf 112163408068740) (lf 139651667624012) (lf 112163408068740) (lf 112163408068740)) (node (lf 1941707) (lf 7674674273965792755724) (lf 1941707) (lf 1941707))) (node (node (lf 100065692762246) (lf 864777998933950494) (lf 999920076172542044) (lf 100065692762246)) (node (lf 12953460881) (lf 1144026466141962270) (lf 12953460881) (lf 12953460881)) (node (lf 52232238784583) (lf 1044959917515800588) (lf 52232238784583) (lf 52232238784583)) (node (lf 974965) (lf 855787292823371790) (lf 974965) (lf 974965))) (node (node (lf 18144022454287) (lf 918834388602028086) (lf 18144022454287) (lf 18144022454287)) (node (lf 101717107859607) (lf 1144039661221216300) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 124807187529760) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 925761) (lf 7305631311597431685142) (lf 925761) (lf 925761)))) (node (node (node (lf 204807) (lf 3178809) (lf 846766900636844064) (lf 204807)) (node (lf 125906229469349) (lf 139651668025420) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 981886979388653626) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041039229124) (lf 1022439174357893188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288473613) (lf 3457383) (lf 7674674288259443916838) (lf 3288473613)) (node (lf 97318390292621) (lf 139653278638180) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035941177349128326) (lf 981897974504931406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194605) (lf 6493920524759159963662) (lf 7584194605) (lf 7584194605))) (node (node (lf 10404368998033136959498) (lf 139648580173831) (lf 8117504250012521594950) (lf 10404368998033136959498)) (node (lf 12282405043) (lf 1144039660281692190) (lf 12282405043) (lf 12282405043)) (node (lf 131406606491847) (lf 1022431474152505358) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 52228882882575) (lf 139650191646774) (lf 52228882882575) (lf 52228882882575)) (node (lf 31339772813353) (lf 918833285667848244) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 124807187562532) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384581) (lf 3227973) (lf 846777895753285664) (lf 1384581)) (node (lf 127005875314855) (lf 139651802243150) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691421881) (lf 8412634137495366893632) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076843046387410583718) (lf 5903597691702104670220) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 3473779) (lf 8117423173124600873008) (lf 1204243)) (node (lf 8707709974640019669132) (lf 774706002963824670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 1026940568519524438) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 6493947546356924235790) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073901723) (lf 1026915279751708679) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447603) (lf 8043618180232095678508) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027448525) (lf 1022405086409916438) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 8191075026037589147668) (lf 2007269) (lf 2007269))) (node (node (lf 122608365592731) (lf 1026922978682372154) (lf 122608365592731) (lf 122608365592731)) (node (lf 864792845495992488) (lf 8486340043499488362550) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810637) (lf 1022438072832983078) (lf 1810637) (lf 1810637)) (node (lf 3162391) (lf 8117423158830949711894) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 8191237156723686408214) (lf 90119)) (node (lf 7010483411371519295630) (lf 139650459451397) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1414164371814563866) (lf 7600977392753112088630) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232641437727) (lf 124807187660848) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1812045835) (lf 3227975) (lf 8191183119025716002848) (lf 1812045835)) (node (lf 8486322021408760414342) (lf 9060401236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7121298999747529801888) (lf 8043708263219759530048) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273498665) (lf 5903624713299868942348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3422740499) (lf 3187075) (lf 8117504237917893689392) (lf 3422740499)) (node (lf 11879637135) (lf 1144008873955655710) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 139653412601942) (lf 13893197963) (lf 13893197963)) (node (lf 1974511) (lf 7674539167076483022862) (lf 1974511) (lf 1974511))) (node (node (lf 10805797005) (lf 139649520541740) (lf 10805797005) (lf 10805797005)) (node (lf 103916265447589) (lf 7600923344060025405484) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 103364160151574) (lf 16174948557) (lf 16174948557)) (node (lf 7986798647) (lf 8117360107336654782484) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3227941) (lf 7674566195271317061658) (lf 1597575)) (node (lf 12953329823) (lf 981890280809250880) (lf 12953329823) (lf 12953329823)) (node (lf 12685107373) (lf 1144034164334084150) (lf 12685107373) (lf 12685107373)) (node (lf 1826977) (lf 1130517868027969592) (lf 1826977) (lf 1826977))) (node (node (lf 9887797121270329483268) (lf 3391829) (lf 8560172043696106668064) (lf 9887797121270329483268)) (node (lf 11879653541) (lf 119855827861590) (lf 11879653541) (lf 11879653541)) (node (lf 55530505150531) (lf 1144046259633258560) (lf 55530505150531) (lf 55530505150531)) (node (lf 1080992019110461608) (lf 7674566187574735667212) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182981059645284720644) (lf 119855827861509) (lf 936853188714823742) (lf 10182981059645284720644)) (node (lf 62126769446957) (lf 7600923336363444011038) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301325) (lf 1022408384273760268) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507191877809) (lf 7305658328797149446158) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832279693) (lf 981883683739484212) (lf 14832279693) (lf 14832279693)) (node (lf 34638441930775) (lf 1144027566593130540) (lf 34638441930775) (lf 34638441930775)) (node (lf 51132995624981) (lf 1022424877887946778) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056379) (lf 7010456384819777716246) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3260721) (lf 990895282450038810) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 112159112200268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691372703) (lf 8043699252721969889338) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 122058407960670) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3318163) (lf 990895283121127460) (lf 10671480971)) (node (lf 1532075) (lf 1080983766262743130) (lf 1532075) (lf 1532075)) (node (lf 1630279) (lf 8412697194487219961932) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 7305793435686459179020) (lf 1958059) (lf 1958059))) (node (node (lf 3825410071) (lf 86870478979102) (lf 8117504245614475083838) (lf 3825410071)) (node (lf 106114751766673) (lf 1144027565653606430) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 1130491476929937422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 7674701296663068655630) (lf 974931) (lf 974931))) (node (node (lf 52229017165847) (lf 100064618528822) (lf 52229017165847) (lf 52229017165847)) (node (lf 135802505322663) (lf 1144014372990271540) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189211) (lf 1130517866417356832) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204817) (lf 3359035) (lf 7231871362397781671968) (lf 204817)) (node (lf 8412526040113556504708) (lf 113258758045774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 8486484160886587736122) (lf 1581121) (lf 1581121)) (node (lf 65428391796839) (lf 1044959921408114758) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 9731956877) (lf 3309929) (lf 8560280133385698639910) (lf 9731956877)) (node (lf 97318390243469) (lf 139653412855910) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 1144046260572782670) (lf 7047028807) (lf 7047028807)) (node (lf 892973) (lf 6493929531958414721038) (lf 892973) (lf 892973))) (node (node (lf 12550660251) (lf 837764097616855084) (lf 8191345275000580702288) (lf 12550660251)) (node (lf 12282388643) (lf 6863008545114027376684) (lf 12282388643) (lf 12282388643)) (node (lf 8191291231262545068174) (lf 1022408384810631188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859795) (lf 5903651739295679725588) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615255) (lf 927843786745823290) (lf 88521357615255) (lf 88521357615255)) (node (lf 11511025036863824265240) (lf 1026919677798547508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 1044959919126413348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 7674674279463350894614) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3522847) (lf 8117504223624242528278) (lf 286731)) (node (lf 8191210140627843072142) (lf 918839882200645637) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911276699) (lf 8412634131997808754742) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070879) (lf 1022425978875985968) (lf 14967070879) (lf 14967070879))) (node (node (lf 10403029131) (lf 3440973) (lf 936852087324147744) (lf 10403029131)) (node (lf 3825541159) (lf 125351037140997) (lf 3825541159) (lf 3825541159)) (node (lf 869298094524989600) (lf 981890277923520576) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 108807456308923179341512744) (lf 6493929530858903093260) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 3416479) (lf 8560280138883256778800) (lf 14161191059)) (node (lf 11476983951) (lf 7084369466302363254814) (lf 11476983951) (lf 11476983951)) (node (lf 1679437) (lf 1144040763819868250) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 6493974567954688507918) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684845205) (lf 819754097288069172) (lf 12684845205) (lf 12684845205)) (node (lf 134702591025317) (lf 8486367059599694495788) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080978823360118928) (lf 1022425977131155478) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023607) (lf 990895282047385620) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1335443) (lf 3211559) (lf 6493992588950267789338) (lf 1335443)) (node (lf 2617548835) (lf 1026926277217255488) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 8855473083357955145782) (lf 12685058221) (lf 12685058221)) (node (lf 14832771233) (lf 1044959920468590648) (lf 14832771233) (lf 14832771233))) (node (node (lf 11611021453) (lf 3359063) (lf 8560181050895361425440) (lf 11611021453)) (node (lf 15637815465) (lf 131948912230405) (lf 15637815465) (lf 15637815465)) (node (lf 55531042054213) (lf 8855365009061525962828) (lf 55531042054213) (lf 55531042054213)) (node (lf 811083) (lf 7010501415318493364236) (lf 811083) (lf 811083))) (node (node (lf 47832447049751) (lf 774706006252159006) (lf 990899682778251332) (lf 47832447049751)) (node (lf 91882494649641645356941328) (lf 8855301933377975222302) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8707854109071898132676) (lf 124807187365900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 7674638246268285353998) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990879889287708812) (lf 139650056749061) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638307581975) (lf 981879282807259180) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262509879316) (lf 1022439171539320858) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310257855) (lf 8117261029244364079126) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 319495) (lf 3424565) (lf 8117423161029972967450) (lf 319495)) (node (lf 99517145063587) (lf 981896874993221637) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200686117023) (lf 8486430117691059191866) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076773038304280644) (lf 1022424880303865918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7600770206283894702214) (lf 3391845) (lf 8191210142822503530532) (lf 7600770206283894702214)) (node (lf 1417261) (lf 139652607565914) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 8486529206778466173004) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056363) (lf 8117504218126684389388) (lf 2056363) (lf 2056363))) (node (node (lf 1269787) (lf 981871589245796382) (lf 7674737355146901635140) (lf 1269787)) (node (lf 132504104607889) (lf 1080950779504410654) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609573945543) (lf 1022413881966198798) (lf 122609573945543) (lf 122609573945543)) (node (lf 13651122103079349665842) (lf 8191237152325639897102) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 17044242358287) (lf 1026920779524898870) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653869361651925158) (lf 1144016572013559860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 1022439171941974048) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 6494001593950499291158) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3506491) (lf 6789194540624220913696) (lf 598041)) (node (lf 10847144904496058220550) (lf 1026933973664432206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356162593) (lf 1144039662160740410) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 1130531063778312272) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 3441003) (lf 8117396151526836600880) (lf 10805715085)) (node (lf 103915460010125) (lf 139654083944560) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1026940568519524436) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 7231799294908138962958) (lf 16175177901) (lf 16175177901))) (node (node (lf 12550627467) (lf 927836086473162757) (lf 12550627467) (lf 12550627467)) (node (lf 6863008549520194945170) (lf 819749695953223724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092016033906830) (lf 124807187431444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 6493974571253223391252) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326807) (lf 102260353220613) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416639157) (lf 139650057027636) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 124807187578918) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 855787293360242710) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 8560280124589605617686) (lf 77978150488493595035746308)) (node (lf 10625612834976808763408) (lf 927847085414924352) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9224227824150619963546) (lf 981884780365381686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612367) (lf 1022439173015715888) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 13624270987) (lf 3440975) (lf 7231979448788838760480) (lf 13624270987)) (node (lf 7046766629) (lf 131950321729620) (lf 7046766629) (lf 7046766629)) (node (lf 13356277955) (lf 1080969471202082880) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 8191029985643268849676) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013756563) (lf 3539325) (lf 990895284463304760) (lf 12013756563)) (node (lf 16040583311) (lf 8855256897381701435422) (lf 16040583311) (lf 16040583311)) (node (lf 51132727140365) (lf 1144046262183395430) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856913489) (lf 7231844330904412749838) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832607387) (lf 918833288956182580) (lf 14832607387) (lf 14832607387)) (node (lf 9002857885867424759972) (lf 8043699245025388494892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 1022438071759241238) (lf 6107619411) (lf 6107619411)) (node (lf 2023657) (lf 8117504222524730900500) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1089541) (lf 3326247) (lf 7231916395095520575514) (lf 1089541)) (node (lf 11476967587) (lf 1080969472745799744) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244511) (lf 7600923351756606799930) (lf 35738356244511) (lf 35738356244511)) (node (lf 827491) (lf 124807724630084) (lf 827491) (lf 827491))) (node (node (lf 9961376916589078724614) (lf 3490135) (lf 8560280130087163756576) (lf 9961376916589078724614)) (node (lf 3959791659) (lf 17046355975) (lf 3959791659) (lf 3959791659)) (node (lf 97926681115941660810297348) (lf 1026932871938080844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958125) (lf 8117360102938608271372) (lf 1958125) (lf 1958125))) (node (node (lf 100615985488019) (lf 837756401169678366) (lf 990906279848018000) (lf 100615985488019)) (node (lf 16174686381) (lf 918821191174160414) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 1022431474018287628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 846777894545326094) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 990895282853150860) (lf 864791188308672517) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 101717107957911) (lf 8412697176895033917484) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 1022413883174158368) (lf 65427317907527) (lf 65427317907527)) (node (lf 1148555360443547838) (lf 846764700942467094) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1368199) (lf 3408183) (lf 8560226083593100328986) (lf 1368199)) (node (lf 125906229436579) (lf 1080976068271767557) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 1035930175722389562) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 1022425980218163268) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288473615) (lf 3539301) (lf 6789194543922755797030) (lf 3288473615)) (node (lf 11068532857727317475340) (lf 1080989262411497477) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 98531217821735768226848774) (lf 1144046260438564940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194661) (lf 5534689832924518449166) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707987) (lf 1080950781048127518) (lf 8560226106682844512324) (lf 50031738707987)) (node (lf 3959857203) (lf 8855419026968287068190) (lf 3959857203) (lf 3959857203)) (node (lf 122609439695047) (lf 124807187382286) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007219) (lf 8191345238716696985614) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 139650190983173) (lf 52228882915343) (lf 52228882915343)) (node (lf 9076653868811560468630) (lf 8412580087702768582708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350227) (lf 1022413883442593828) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 8191102048734865047574) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3359043) (lf 8117360113933724549152) (lf 1187975)) (node (lf 100616656707747) (lf 1080977169192976462) (lf 100616656707747) (lf 100616656707747)) (node (lf 4362543153) (lf 7600977398250670227520) (lf 4362543153) (lf 4362543153)) (node (lf 128108608413863) (lf 1044959923018727518) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 3359091) (lf 990895283926433840) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 7084324430306089467934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521091) (lf 139653278367828) (lf 6107521091) (lf 6107521091)) (node (lf 1080994217999302828) (lf 8191029986742780477454) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 120407194820755) (lf 981879282806915077) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363716797751741530148) (lf 8855256905078282829868) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12396576851988690042896) (lf 1022439171136667668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564565) (lf 7305631310497920057364) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218076311) (lf 981886982274367546) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953526453) (lf 1144046258827952180) (lf 12953526453) (lf 12953526453)) (node (lf 14832853197) (lf 1022425978204897318) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 999902481436360726) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3424547) (lf 846764701210902554) (lf 1597573)) (node (lf 10625612834976808763408) (lf 105558888153093) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115557187757) (lf 139650191245366) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827037) (lf 138001327259704) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3244369) (lf 7305793446681575456800) (lf 1155085)) (node (lf 11342766245) (lf 17046339591) (lf 11342766245) (lf 11342766245)) (node (lf 14161600707) (lf 8486529200181396406336) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 6493974566855176880140) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801122323) (lf 3342721) (lf 8191210153817619808312) (lf 46732801122323)) (node (lf 1071961176731369614) (lf 8486340030305348829214) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827939107644646129676) (lf 1022399588180606988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161873) (lf 8191075022739054264334) (lf 7584161873) (lf 7584161873))) (node (node (lf 12684894349) (lf 98961818288133) (lf 12684894349) (lf 12684894349)) (node (lf 9002857885867424645268) (lf 927836086876094508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 1022405086678351898) (lf 14698569923) (lf 14698569923)) (node (lf 1908921) (lf 6051225692985136201750) (lf 1908921) (lf 1908921)))) (node (node (node (lf 565253) (lf 3522861) (lf 7231952423892539605018) (lf 565253)) (node (lf 8338730055520019054755) (lf 139650862735424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575611) (lf 1144019870951145530) (lf 12953575611) (lf 12953575611)) (node (lf 1876195) (lf 114361826566224) (lf 1876195) (lf 1876195))) (node (node (lf 9731956875) (lf 3473755) (lf 846777896021721124) (lf 9731956875)) (node (lf 11611234467) (lf 1026940570868416602) (lf 11611234467) (lf 11611234467)) (node (lf 1026932878448541828) (lf 981896874993303628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941675) (lf 855787292689154060) (lf 1941675) (lf 1941675))) (node (node (lf 100066162565254) (lf 918821190502694917) (lf 1044956072446328924) (lf 100066162565254)) (node (lf 16174817457) (lf 927828390294700062) (lf 16174817457) (lf 16174817457)) (node (lf 44535523106831) (lf 1022399588314824718) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 936852086116188174) (lf 958563) (lf 958563))) (node (node (lf 34636831121435) (lf 927841587722567734) (lf 34636831121435) (lf 34636831121435)) (node (lf 135802102669463) (lf 1144040760732860460) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672278) (lf 138001327063072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25770721344) (lf 7674566193072293806102) (lf 25770721344) (lf 25770721344)))) (node (node (node (lf 335879) (lf 3227961) (lf 8117306070738196004896) (lf 335879)) (node (lf 125906229502117) (lf 139651667558407) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 1035930175722405946) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041039229092) (lf 1044959921273897028) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5435957261) (lf 3506535) (lf 8560118003799113007142) (lf 5435957261)) (node (lf 103915460059301) (lf 139653278654564) (lf 103915460059301) (lf 103915460059301)) (node (lf 126457193447558) (lf 139651801858126) (lf 126457193447558) (lf 126457193447558)) (node (lf 893029) (lf 7674512145478718750734) (lf 893029) (lf 893029))) (node (node (lf 10404369013426501148690) (lf 139648581034014) (lf 8191291226307494019142) (lf 10404369013426501148690)) (node (lf 12550840499) (lf 1144040759793336350) (lf 12550840499) (lf 12550840499)) (node (lf 122609439662223) (lf 1044959917650018318) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 52231030431767) (lf 864793387331960837) (lf 52231030431767) (lf 52231030431767)) (node (lf 31339772813337) (lf 8043699249423435006004) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 1022424878559035428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 8117360108436166410262) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384593) (lf 3260741) (lf 7010591498306157215776) (lf 1384593)) (node (lf 12282290339) (lf 139651801792519) (lf 12282290339) (lf 12282290339)) (node (lf 106115691421873) (lf 8486421113790339317824) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 6493893502061884063756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 3506547) (lf 8191210149419573297200) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 774706003098042398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 1080983764853276758) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 6789095451536813932558) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868947) (lf 1080958476085460997) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740197) (lf 8412553061706957799468) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178595533) (lf 1022407285433204758) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007221) (lf 8560009907512451268628) (lf 2007221) (lf 2007221))) (node (node (lf 105014031999119) (lf 1035930177802911802) (lf 105014031999119) (lf 105014031999119)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1044959919260631078) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 8191210135125922136086) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 8117459187627968741398) (lf 155655)) (node (lf 8191075032088930599054) (lf 139650460065850) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1414162721943142426) (lf 918834385179476022) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913148743045081579550) (lf 138001327194160) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1812062219) (lf 3260743) (lf 8560118000500578123808) (lf 1812062219)) (node (lf 1384489) (lf 119852807913477) (lf 1384489) (lf 1384489)) (node (lf 869299194305118368) (lf 8412643144694621651008) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129454243913) (lf 6051198665889813790732) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 3219847) (lf 8191291214212866113584) (lf 10134659219)) (node (lf 12819243151) (lf 6715425577628246376478) (lf 12819243151) (lf 12819243151)) (node (lf 14698504387) (lf 139654083772502) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 8117261024846317568014) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684894363) (lf 139649519812615) (lf 12684894363) (lf 12684894363)) (node (lf 103916265447573) (lf 864785692092792876) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432081) (lf 124807187447830) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 8560081965106489327636) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3260709) (lf 8117288053041151606810) (lf 1204363)) (node (lf 1319057) (lf 981890280943468608) (lf 1319057) (lf 1319057)) (node (lf 106115557138605) (lf 8486529194683838267446) (lf 106115557138605) (lf 106115557138605)) (node (lf 14966988961) (lf 1022438074040942648) (lf 14966988961) (lf 14966988961))) (node (node (lf 9731940491) (lf 3424597) (lf 7674737335355692335136) (lf 9731940491)) (node (lf 12416524453) (lf 125353251864662) (lf 12416524453) (lf 12416524453)) (node (lf 55531042021443) (lf 927853679062138956) (lf 55531042021443) (lf 55531042021443)) (node (lf 893027) (lf 8117288045344570212364) (lf 893027) (lf 893027))) (node (node (lf 12147925139) (lf 125353251864583) (lf 990896384243367998) (lf 12147925139)) (node (lf 11215908654132547092496) (lf 864777995511398430) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306155323533) (lf 1022413881831981068) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856721) (lf 7674593210272011567118) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832607381) (lf 1026919680013271092) (lf 14832607381) (lf 14832607381)) (node (lf 65425170178103) (lf 981879282807242796) (lf 65425170178103) (lf 65425170178103)) (node (lf 51132995510293) (lf 1022431474957811738) (lf 51132995510293) (lf 51132995510293)) (node (lf 958557) (lf 7231817313704694988822) (lf 958557) (lf 958557)))) (node (node (node (lf 1105927) (lf 3309873) (lf 999902481704796186) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 112159246417996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117047) (lf 8412634134196832010298) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930430971973) (lf 127555966140515) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 113810124955787) (lf 3342687) (lf 999902482375884836) (lf 113810124955787)) (node (lf 1400971) (lf 1080983766396960858) (lf 1400971) (lf 1400971)) (node (lf 47834058006599) (lf 8486484170782192386124) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859787) (lf 8191237151226128269324) (lf 1859787) (lf 1859787))) (node (node (lf 2214797333) (lf 86870344777758) (lf 8191291221909447508030) (lf 2214797333)) (node (lf 132504104607917) (lf 981871586225848350) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644899552838074382) (lf 1022407284896333838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811091) (lf 8117423154432903200782) (lf 811091) (lf 811091))) (node (node (lf 34636831121423) (lf 981884780365135877) (lf 34636831121423) (lf 34636831121423)) (node (lf 135802505322647) (lf 7527109350565335220276) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398278171) (lf 990879885596262432) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 6789140491931134230550) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335889) (lf 3391803) (lf 7674593220167616217120) (lf 335889)) (node (lf 8412526040113757855876) (lf 113258758062158) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356228145) (lf 8855419042361449857082) (lf 35738356228145) (lf 35738356228145)) (node (lf 61029942616103) (lf 1022438075651555408) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715087) (lf 3342697) (lf 846777896827027504) (lf 10805715087)) (node (lf 103915728511117) (lf 139653412601863) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 119852807929940) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 6789077437138304417806) (lf 7315497005) (lf 7315497005))) (node (node (lf 14698143899) (lf 864785690750451717) (lf 8560280156475442823248) (lf 14698143899)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 8781587041621250719886) (lf 1022413882368851988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 6493947549655459119124) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615247) (lf 927843786880041018) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511056563710617518104) (lf 139650057011252) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9224371956382669815962) (lf 1022413883576811558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 8117396137233185439766) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3178785) (lf 8191291199919214952470) (lf 548875)) (node (lf 8191210140077751713934) (lf 918839886025949248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911211163) (lf 1144026467752575030) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587343) (lf 1022431476434206768) (lf 17114587343) (lf 17114587343))) (node (node (lf 11476770955) (lf 3457357) (lf 990895282852692000) (lf 11476770955)) (node (lf 7046766631) (lf 125353386082388) (lf 7046766631) (lf 7046766631)) (node (lf 1597507) (lf 1080969471202066496) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 7231799293808627335180) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403111059) (lf 3441021) (lf 8560289146082511536176) (lf 10403111059)) (node (lf 12819193999) (lf 8043600158137004769310) (lf 12819193999) (lf 12819193999)) (node (lf 51132458688525) (lf 1144046261378089050) (lf 51132458688525) (lf 51132458688525)) (node (lf 2089199) (lf 6789122473134578204686) (lf 2089199) (lf 2089199))) (node (node (lf 14832328853) (lf 837768495663366196) (lf 14832328853) (lf 14832328853)) (node (lf 134702591025301) (lf 1144019870011621420) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1130512368188047382) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 999902481302142996) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7231871359099246788634) (lf 1597587)) (node (lf 2886000675) (lf 1035933474257108997) (lf 2886000675) (lf 2886000675)) (node (lf 864795044787683500) (lf 1144040761403949110) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1712289) (lf 104466221916222) (lf 1712289) (lf 1712289))) (node (node (lf 13758505101) (lf 3408215) (lf 8117504229121800667168) (lf 13758505101)) (node (lf 15637881001) (lf 131950455947350) (lf 15637881001) (lf 15637881001)) (node (lf 55531042086981) (lf 1144027568740614220) (lf 55531042086981) (lf 55531042086981)) (node (lf 811051) (lf 7231862344203410636812) (lf 811051) (lf 811051))) (node (node (lf 84022336846697872777953286) (lf 810734803271188510) (lf 999906882033008708) (lf 84022336846697872777953286)) (node (lf 11879686313) (lf 1144019869072097310) (lf 11879686313) (lf 11879686313)) (node (lf 8117504253868195217548) (lf 1022421578413490188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587536) (lf 8117360104038119899150) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 990895282853200020) (lf 139650057412660) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 65425170161703) (lf 1026915279752052780) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308434414017740820) (lf 1044959918455324698) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773386943) (lf 8191048005539336503318) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 581639) (lf 3473717) (lf 8191210137324945391642) (lf 581639)) (node (lf 125905424130211) (lf 981896878013235276) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325111) (lf 8855364999165921312826) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076773038304280612) (lf 1022439173955239998) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1187857) (lf 3424613) (lf 8117504231320823922724) (lf 1187857)) (node (lf 26941055082509) (lf 1035953265466703877) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 1144039663368699980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 8191291194421656813580) (lf 1663147) (lf 1663147))) (node (node (lf 50029859659795) (lf 1026907583170199557) (lf 8117459212916736180292) (lf 50029859659795)) (node (lf 8855301943827363070096) (lf 139648580632606) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 114912858267791) (lf 1022418280012775438) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056437) (lf 8117459183229922230286) (lf 2056437) (lf 2056437))) (node (node (lf 34636696870935) (lf 1026920779659116598) (lf 34636696870935) (lf 34636696870935)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 1130525562998865952) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 6789149499130388987926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3522875) (lf 846773497706709024) (lf 598057)) (node (lf 88859811120682653817520134) (lf 1026933973798649934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 8855473085556978401338) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798918) (lf 999920070199853148) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 3457387) (lf 8191183127821809025072) (lf 11879456909)) (node (lf 130304812884133) (lf 139654083772423) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1035947767908483156) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 7305586271203111387150) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698111115) (lf 94566926155820) (lf 14698111115) (lf 14698111115)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1022424877485293588) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 6789122476433113088020) (lf 958565) (lf 958565))) (node (node (lf 105014166282383) (lf 102263507566650) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288719529) (lf 1144034164199866420) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241869901) (lf 138001327112230) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 891816090379272214) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3293473) (lf 8560289131788860375062) (lf 1138821)) (node (lf 1297054836638023696) (lf 105558753935365) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 9224218816401005428890) (lf 1080963973643927606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245034143) (lf 1044959919931719728) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 11476885643) (lf 3457359) (lf 7674701306558673305632) (lf 11476885643)) (node (lf 3825606697) (lf 131950455947348) (lf 3825606697) (lf 3825606697)) (node (lf 13624713411) (lf 139650862334016) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 8559964867118130970636) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 3383707) (lf 999902483718062136) (lf 14161240211)) (node (lf 855780697633505422) (lf 1144014371513876510) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 51132458639373) (lf 16845865059) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210993) (lf 7305631307199385174030) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805747853) (lf 927840488210939956) (lf 10805747853) (lf 10805747853)) (node (lf 9002857885867424759956) (lf 8486421102795223040044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151171) (lf 1022439171270885398) (lf 5839151171) (lf 5839151171)) (node (lf 2023609) (lf 8560226080294565445652) (lf 2023609) (lf 2023609)))) (node (node (node (lf 106501) (lf 3375405) (lf 7674638252865355120666) (lf 106501)) (node (lf 12013838499) (lf 139650862153733) (lf 12013838499) (lf 12013838499)) (node (lf 35738356211743) (lf 8043645209526441345082) (lf 35738356211743) (lf 35738356211743)) (node (lf 843875) (lf 108864268427334) (lf 843875) (lf 843875))) (node (node (lf 81605370651179753903570950) (lf 3359067) (lf 8560289137286418513952) (lf 81605370651179753903570950)) (node (lf 3959775267) (lf 17046757462) (lf 3959775267) (lf 3959775267)) (node (lf 97926681115943860034904068) (lf 1035940071327039564) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941731) (lf 8560081960708442816524) (lf 1941731) (lf 1941731))) (node (node (lf 819742003734659206) (lf 864777994168942597) (lf 999913479102775376) (lf 819742003734659206)) (node (lf 12953460905) (lf 8043699237328807100446) (lf 12953460905) (lf 12953460905)) (node (lf 8707854109071898083468) (lf 1022438071088152588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367650955440) (lf 7674674275065304383502) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302559) (lf 864791192939266102) (lf 1302559) (lf 1302559)) (node (lf 105015777091751) (lf 8855419034664868462636) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1022418281220735008) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555359906676926) (lf 7010483406417541988374) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1630343) (lf 3424567) (lf 8191345245313766752282) (lf 1630343)) (node (lf 99517413531813) (lf 1080976069815566412) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1080966172667183162) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 1022431477776384068) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5435957263) (lf 3359079) (lf 7674638259462424887334) (lf 5435957263)) (node (lf 11068532859376786243596) (lf 1080989263955099748) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 127007486173379) (lf 981897974504915022) (lf 127007486173379) (lf 127007486173379)) (node (lf 925805) (lf 5682263785514463297550) (lf 925805) (lf 925805))) (node (node (lf 50031738707979) (lf 139648580173829) (lf 8191345268403510935620) (lf 50031738707979)) (node (lf 3557187619) (lf 1144034162723471390) (lf 3557187619) (lf 3557187619)) (node (lf 113813078204559) (lf 1022424877082640398) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056439) (lf 8560289127390813863950) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431771) (lf 139650191630390) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515577) (lf 1144019870548492340) (lf 1515577) (lf 1515577)) (node (lf 122610379350219) (lf 1022418281489170468) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 6789194535126662774806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3178821) (lf 8191147090228696973344) (lf 1384583)) (node (lf 12282306727) (lf 1080977169327194190) (lf 12282306727) (lf 12282306727)) (node (lf 4362543137) (lf 918839882737614912) (lf 4362543137) (lf 4362543137)) (node (lf 9076870068535266394310) (lf 5534662810227242549260) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027202705) (lf 3391859) (lf 999902483181191216) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 7527046288075924013086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 139653412601940) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 8559964868217642598414) (lf 1957999) (lf 1957999))) (node (node (lf 102815008776331) (lf 981879285692973100) (lf 102815008776331) (lf 102815008776331)) (node (lf 11363716797751741530132) (lf 1144014372453400620) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12396716465226540187664) (lf 1044959918052671508) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7852564533) (lf 7674566191972782178324) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014032031887) (lf 981886982408585274) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622761) (lf 8043618185729653817398) (lf 12416622761) (lf 12416622761)) (node (lf 1810651) (lf 1130512369261789222) (lf 1810651) (lf 1810651)) (node (lf 3293461) (lf 7231979443291280621590) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3457315) (lf 7010483408616565243930) (lf 1138823)) (node (lf 1297071879269580816) (lf 105562042449984) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12953559227) (lf 8412697182392592056374) (lf 12953559227) (lf 12953559227)) (node (lf 14967087313) (lf 1022421581366280248) (lf 14967087313) (lf 14967087313))) (node (node (lf 9887652990688889487364) (lf 3260753) (lf 7674728328156437577760) (lf 9887652990688889487364)) (node (lf 11879653543) (lf 17046757460) (lf 11879653543) (lf 11879653543)) (node (lf 14161633475) (lf 8855464081656258527296) (lf 14161633475) (lf 14161633475)) (node (lf 16175145189) (lf 6789122472035066576908) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801155093) (lf 105562176487429) (lf 8117504242315940200504) (lf 46732801155093)) (node (lf 1071961176731336846) (lf 8855274911780210950174) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912724082829) (lf 1022401787203895308) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161841) (lf 8560009904213916385294) (lf 7584161841) (lf 7584161841))) (node (node (lf 14832377997) (lf 98964972683316) (lf 14832377997) (lf 14832377997)) (node (lf 1499191) (lf 927836087010312236) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1022413882771505178) (lf 14698569875) (lf 14698569875)) (node (lf 135256306679992) (lf 6493947550754970746902) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1155205) (lf 3178801) (lf 7305739400187512029210) (lf 1155205)) (node (lf 1351717) (lf 927853678659469317) (lf 1351717) (lf 1351717)) (node (lf 106115691405471) (lf 7600977394952135344186) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892579) (lf 124808529936464) (lf 1892579) (lf 1892579))) (node (node (lf 10671497359) (lf 3490139) (lf 8117396144929766834212) (lf 10671497359)) (node (lf 12550774955) (lf 1035947767908483077) (lf 12550774955) (lf 12550774955)) (node (lf 125357547602052) (lf 1035940071327055948) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958115) (lf 990895281510514700) (lf 1958115) (lf 1958115))) (node (node (lf 819742003734659206) (lf 918821194462494750) (lf 8117450202418946539582) (lf 819742003734659206)) (node (lf 16174686353) (lf 8043708244528061857822) (lf 16174686353) (lf 16174686353)) (node (lf 52232238784527) (lf 1130485979371716622) (lf 52232238784527) (lf 52232238784527)) (node (lf 958547) (lf 990895281644732430) (lf 958547) (lf 958547))) (node (node (lf 52229017165851) (lf 927841587856785462) (lf 52229017165851) (lf 52229017165851)) (node (lf 105015642841255) (lf 1144046258291081260) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038389123694614) (lf 1022424878290599968) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162371) (lf 8117288050842128351254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598023) (lf 3277113) (lf 8191093047033168429088) (lf 598023)) (node (lf 6641602578041397330052) (lf 139651668041804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551833759) (lf 1080966172667199546) (lf 140200551833759) (lf 140200551833759)) (node (lf 8707908163813707907236) (lf 1022431477910601798) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288604689) (lf 3178857) (lf 7674701309857208188966) (lf 3288604689)) (node (lf 95119232770189) (lf 1080990361923141637) (lf 95119232770189) (lf 95119232770189)) (node (lf 126457663250566) (lf 1144034165944696910) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315693645) (lf 8191020979543525720078) (lf 7315693645) (lf 7315693645))) (node (node (lf 10404369013426501148682) (lf 810742499852582956) (lf 8560226107782356140102) (lf 10404369013426501148682)) (node (lf 12148170915) (lf 1144046257351557150) (lf 12148170915) (lf 12148170915)) (node (lf 131405532684431) (lf 1022399588717477908) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056419) (lf 6789077440436839301140) (lf 2056419) (lf 2056419))) (node (node (lf 52231030431759) (lf 864793391962521658) (lf 52231030431759) (lf 52231030431759)) (node (lf 35737953558553) (lf 8412634130898297126964) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 1022425978070679588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 8191147084731138834454) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92368641507460) (lf 3293509) (lf 7231952427191074488352) (lf 92368641507460)) (node (lf 15503515811) (lf 139651802259534) (lf 15503515811) (lf 15503515811)) (node (lf 106115691389105) (lf 8855355995265201438784) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 7674485122781442850828) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3539315) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 12819243179) (lf 8043555122140730982430) (lf 12819243179) (lf 12819243179)) (node (lf 13758980235) (lf 139652607197270) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 7010456380421731205134) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073868939) (lf 1080958476085460999) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716973740181) (lf 8855274919476792344620) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948559) (lf 1022408384944848918) (lf 16174948559) (lf 16174948559)) (node (lf 16443547829) (lf 7231862348601457147924) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 1080966172666970117) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576050203) (lf 1144016572147777590) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 7305793441184017317910) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p33418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9648287e49b9f24044094dcb8f0616ec459866e9b8b226c6a2c9070fb91d3e079807e897b0d3436087310e5e1e8c3d084bd008a2b2c2c286230afe18a452d8a7b1566351454d44bd81ee1d3c3ab879f055601fc3d187a1004a191456685850c4615fc31484bd14be29fc55b8a9f1a8b12bc2f785ff22ad0d363af87570d821d3c6a2834d0d3e1cc4397865b0f3e0aac07b804500fe46f4360875f0eae19e402b87a115d2392c6f7866d1c750d36360834d1b8a0aac35187309b8b1b049368e2b0e6936f607a807e869b35143d087570e9e1e7c3518e1d069a11d423b8e071b8a36f21a6c74f0eae1e7c3518dcb0f4232843d0834d24cd372e3a787570f3e1a8c3d086c124e21cd26e2c0f324cd3516700874f0eae49ac3cf86a324ba1e84360927b0e6a499c07980e91a8a37143d187a10d961b046858cf50bda372c30e92791b9d49ee3a787570f3e1a8c715c58b0f42499a700c74f0eae49ac3cf86a324ba38043d08add15b61b04933834b1c53162c39a4abd957a2aec03f4e018e9e1d5c935879f24ba1a8c3d187a10d961b046508d0b08ee11e4700872d19ea499c71285ed01d238a46a8861d1c5649e62b4853f19c149ae92e87a10d8249ac15792710e6a49b63d0926ca4ef211c10f88c5102d49d641187d0a4e703ac18e52718b16499a937c86710a949b619f9266a4d749743d086c10e621cbc15580f724cd49a60288320904b2404412526795b62b7403f525d8ebe1d5c36087a50e9e1a7c92e87310f3e197424082e3085d4996075807ea4c70cfc03f52618b1601fa92fc33d091549763af87570efa1a7c3cf83850cb90d2e1a6834b00fd101615a8404a4b70cd492cc7050639495e202924d0ba5495624e84d8a4a70f540878138a47f1e8c2f185e10d8648fa928c165230710948c1524f86d60da4901520f8f421c3c907524d90de21cc460524b8f421e3c38387b287671e1c1d9522ba4561eca458c9031161224e37d85710d66224c2a1489991922262924c2ab248f03dc03f524590e621ba46dc8f311b546063099180a4870d6421c8400a483465c484523f8eb61ee28f7c43323dd467e21a8153247e100c358919ea47f10d48bb523d883e05c445f51f38c6e47ca91dc0e9019948e636387650bc90ece09683b2a46f133433752358afa159a903c4f90a5945d63d29173082e45d41b4836b240d201e4828806a46720543eac7d500e145ce3d286cf05920b2c8b948eb90262176480885c912723ac486889290c3231443052318b2a16f2917c7a508ae1eda916c6eb0e5d48ae3ae8410a4531c1439a48ef91de1aca913c7010f6148963828318a40b1e943b4836906d648142f3490b8f4a242c2f052238f4a17dc0b885e30bc21b3c485c76908311f263e4890aa4431bb42c28532917f1e9416288bea43f0b14368521d819615a290dc7a5058a115c38784110eba1ee290bc6f3242d486615f8425242f02c417c48b7922e22da09fc10f027d48563d287b0a4271c0c36852118a0a140401946738c6e19ca907c4570f65483622e87b291d30a8c14e865c8f9b1f3447486b2a417161428548bf887a10523e5c7cb117d482605882fa9173243445c52078a1248162838032a40713fc27d8032a40319043218032a3ff2444447c8f3111d47f62c985eb0b9547ee3d291f982ca10628fbc0cb058a115418e51f5883e10428f9c4cd0ce522ce46d88f3116547c635988bd11e623ba8f7c359080147b62c885baa3d7172c28d88b7122e222a887c7230e3a443a8f4c59509e6174a8f3c8b7122e24228f2c70b0509478e0838128a3c31c2c8d451df87ce01c442f87d591e21f528eec043053a08cc131439d87720fea1c9c3930eaa0e728edc7f302bf241c408415d82be002c0ae51d9821a042c3b551d786ba10428eac35b079d45be3c9916ea3a7189c39a51cf821212748e751d1822e473e2ec85a0a39b010403f51b78cea46da8e5c23304c147263be8396a387015c24d84f909b142c614f829d05e942968e190a509ce42c284ed09d09c6138484f509da14e139c84e51c78dde1bac35251c59b82138c6e145558aaa126c26c51c389d613a484f51c18f4a0afc36851bf89f21b42000c00f0002169c25851b780aa46da8dec055054201fa8ddc70f08c53dc60c581911ee146e615d86f309fa1b428dbc285006213728dac05700fd46ce38f8723216146c624082e7069d46be31f87a10f1e1daa8d6c3fb23571df41cd4823920e208a8d3c055234d46a614e805504660a128d3c285003601fa441c905110546963d0878923411d068d185cf080622dc3a087cd12121eaa8d1c86510da1f343e58909117e17342e7873f0d521eaa8d0c70f08961eca8cfc74b0ba146761fc807ea337466c3d589090f9a219447a84010d5e1d328cdc6a70d561d34200919991f2240c4345195887e46528c3c7a30c12461a0bcc7110ad905d60ba81790065465e48b8864a2e345c42f351958f4a0afc20e8414a30b18d43bb86e12309464e1ae839aa32308241838206a31f18f432d518d8f4613f42f2518b87ea0e5a8c4c1530811461e28185de90cf24344335185848619428c1c2bf082946063d0844d0f6d45fe1ac8406a2fb0d8c1b48284a2f7164c2f685caa2f312543bd84bea2ef054c20251758bca1da420b51738bca45c62ce859f006545be31f870b050619f28b6c7910f71) (ReplayFast.packedGroup 6 0x281c3b786350dca275c4d78ae506a61e14121864f217a233c48b890310ca23d4487917f0e9a1eac0a685c70b1e17a42f28aca925f1dbc3728705234a10c42248a07056a264c497898b2486219448b8909129526562eb8971867a25c24c9c2b504860d5472590bc931f175c8d2928b130925c61f884430452122a4b2c33d0e0a0b1421e831922fa47d24b0c78d24c5252e02284bd134e1dbc36e894b1335257e112848a92a305248ef494b8f5617a42f890c9132924b631a88cb1096193c1ba867f11f30f5c3cf486f8ede1b7431a88cb1096242432883790b4e1eaa30fc63f14d9175e1a68aa70bae264c94289b72526277c30f8a3910af1e24938461f86b24a2c4b482b5008a12f4515876f0dba10c42008865122e24243d585e92192283a2ebd28b1f8e2a9c02284bd069a257c942898f0f12489c93884610bae27e44e6897912a221bc94645d7a5163f1c1a68aa712be4a144c7878924e2118491387050bae0bfc39a860b0032005c0c08041007e474c30f45d7a5163f1c1a68aa712be4a144c78789244e49c423086350ede10c44b088f90e0a215c3b386d10c16175a42bd28512c2006403981370efa0104021839907ae24b430585fd10ae183c2eb86d112964a340a991a30bd217b42f790c91489252e31f8073003a13644fe89ef13ca13340968d8c8baf183c01f8017003a0114905850b0bae14da42bc9f506b24a3455188690f0e04b44818857076124b64b283590c1625c44bb8787025a054c1d8926f080523e6499892d06b24a343058869128e252c48187870b2a23e24b0c5fd1366258449882b50c1e182c4e189bd217227224c7c045097a281c56d898513ae1b743b7928d10ca245c48487ab0bd2432452d85f11535257e4c7895f135e0ad43c4922724e217f42188461125e183c305899f132e269485cc4f302a6165492b4fc7954e3f248f44aa7a516011425e834d06de2a9c5158969048642e42178fc7147142f631a88cb106e193c169867f06461cc27e3c0431bb61c1403c801900e601ec3c4920d24e24a6c4db83fb08c2469c09b8fc6a1732a9c51c8fc98f12483a7e3d0bd1f920ea485c4ead8bde3782553c77306de4a2c02284bd069a3ab42178aa70f123f1c56d4aa786de01ec95383fb2516011425e801900e64a94913927108c204dc95492ab048627344a883d91fc604b455352ab86de01ec1fd8041007e006400b8043217a11dc82d860b0c4206040d952a9803201cc09b8961125a0f647f1812d12e14a969458045097a4a92953d28b0e0a011425e878d241a4a9656d87731f8f1b7450389851f8e0d5412182b508d611bc1ba82d323f3213c41dc8f310753f1e503898506aa090c15a840110ca245c41b884b05a611d41ba4ead86de4a2c02284bd00f60d3416292a507f64a9c7e3875d0f123ab27e3c045097a483c56d920f058a4a2c1a6836f00f60fec4eb89851f8e4a448fc867f0eaa1e7a953c45508ae4a2c02284bd1f8e2b6a94dc7050d3219e4181929a9f8f006403981370086275c4c2895907b2090c7e3812d15654a96162928b0e0a011425e834d0f1a48341b1844f1d5b104420c8171030e065456d8ead0086261456582432192296c2f7847120b9432601f804525493ab601f8043008a26141218ead2192432c28b8a5b254b161429b4a0f941e17c450c52a389e645ea950c04100864a7e6b68ddb06e6386a949c4230082010c8c9c77d232547a60208043135e1df49494159900e056255ecfb31e1e073480d4a6d8d321e2c71242d985b21b42437c86f10e623042fe807900f6182c3078abd154e29b40a991e8a53b1c0c2bf8734a5371a6437f8730a533114c938489791e6225a30fc61f0359175e2eb8017003a183c2fd850aa417152400b801d0c16482a948c24325214a5e1b6876aa50b1df494252958082010c1c9529386ba108c1cd52918dc218d43bb835307b2193c947c37511a32344479884ea51b0ad48f7528b807e010c19a82bb05ed0e4e1fa842907254a26467890310714a1e3628734a33346643a652858082010c1ad83ed07314a0e1218ddaa5030c1c726527f851237f2935d26b00e149f61808307083149ee038926b014949e621282faa4eb161439752718e021eca931c3f1088a0f32725c91710ca1002712c6ff0cf137de381857f0e5d1b06382833d0e61196e1f8878d0f3d12f631e877b0d3e196a1a6c6c1007e011425e867f069a1e8c3d086cb1c4a14c43b786dd0c6a2b2c52d8a9b0bde37da712c34d0d8212f42c287a114b619fc3d08df91535388e47988d09bf31dbc36e8d8f8c6a12bc2f88d8e9bef12bc6c7c64d119e240c69fc90f0f5502e602480b88d8312f472586c10e6a34fc6c74d938c3618c23e9c9010fa601c240cc8a1042e21c440c4d8f8d46498a6a8c07124ea09126a5c8cf1206243a3fdc9050ff534fe3ce8d3e91ef243447b874c9a7f1b2c02886c100ae159c02a80530f421d8c3ab83d113b6352c6c98d3f1b1e14f453f4d4b8d96014436080570ace1e8453f8df700aa01446a883a91bf214f46a54d519c4a14f46a84df780ae015471183a91bed392e72584bca4db085c6e7cdcf0ffd1fce48387f2a4d735143e8525d9026087a725c72d0d461b3436092611c77014402a831a9c5712b48ef47dd81fa04c20afc15f0fb9387648188569c0f1ddc700c90311f323e43a64def901e)) (q (ReplayFast.packedGroup 6 0x182c3b64995892a13623b6cc110bfa308c4ca876d0ef6305c61486dd256922d645a881e932b2c5430d8c230bfa26546148c110dba1dbc60b92b589e645ec2f6926e932b1c1c3c786970f3e19dc33c82a109b2127424a91af0cc246941be8994a56712c44408070a563053445f52af8f96207a956c4af24f94aae15786a4a5530afc20b48dd8846105a44cc2ab07f5151e279859511b2237445c8899116a174c2a381cd0b7d4a9e3e8883304d54a9645888baa5370b142085299a4de173a945c243121945c636f9170a4fb17ac8d88916a4f709741ca52719172245a937d1e70f55498e37287aaa4b70b1420f8410a4ab1f043f352538126033258acb15247230c2928c4af0b5148ee2bd84f90ac548e63878c2d8f121ec258acb151837183c6184b15985a2c543058c3097fb0cec19b807e962b306c60884cd0f0617f458a8c230c3616542798fc917fa054c2e9892d925a22ea91bc44b245f1c3c3db522b8c9a16a4913c8ab11a51516279854522f54866156807ea41b16542f7920b89e2172a904c5f50bbd29b63868a6c8a8b22f444b8544a3bf0a5c8ef51fd854a099a8fbc2ad0d4947d62c9834589e6172a1a0c345068201fa8d8c5a9114e22ea196c7d1108e0cb28b8c4af0c993dc636e87aa9b971e24553c70d0f61269e3868aa6912b2254496c8b10b7515963618564923b125426e491b8c3a1ec248bc4f123f924363bb892c920f00dc93d489389de224a482c2b51c95240e31e89a6920318dc6e548ff90ca494a47ec7a322e123ee3c1923691eb1e8491548f38f424a62478c7a524f91f7602587dc91df0aac3a748ed8de64822471c1851ee1235e07791b08c9b18d4326412180720482337c6370cdd091e01d8246849300ec124424580760912259c03d096512c601e84b0896b00f425a40a3806e028a04fc037013d028601b80a0814b00dc0524133809604ca098c04b026104be025812e816b012405a40b7809202da05dc049017509b6026826c84df0134137426b809a09aa092c039024912de01e84b684e3013413841238072048a268c04f09a1134e02784d2899f013c26744d5809e1352338c6370ce1229648688a4919b2434466481b922e206a249c91709251f5e48b87d69193245c46b48ad922e22b200ac8f1002921f6478887c906323c4418482791e2209a3f0c8f10fc1211647888448fd723c43f5489f91e2227a443c8f1110d1f0e48087c2910b2404471487b920221ea417c901105d1ffe48087fe90e72404442485990e62162429c87310a520f6439883c901b21cc40648b5919222d2455c8c9115522464648890919f23cc477423191e608c23ecc9030fb12136481884c914f240c45348c79206233a438c871118d230e43888c2910321c444048e790e2239a450c87111412396438891c911321c444448c5918a2392423c8c5108d20ce4628832905323144144879918a246a3e0c9070f8121d648388788f7f24143df482b920a20aa3a6c8ff0e99207e47e874c903b23ec3a6481b91ea1d32359c8ed0d65124e43a84928463207c11847d9903a08c23ebc81b046101c63ec80708fa31f5c03847cf8fa201c23e2c7cf00e100563e280148f8f1f1c00a47c38f8600523e0c7c10029193e31a864e8ca318d4328409580a2025242bc7a110ad47a63d09270a3cb014491d4e258c7e38924c7c57d131d0e4e3758392a3c71bcc90c50c98dd643228ebc05724a9460e3d29182a3a71e9492851cb8576496a8dbc7a1244d469e387922ea34301548f248e98c7a23a28bfc04123c545f638891f6827f014c09f51798f4a475a2aac0570aa945b614e91caa1cf0a8c8db50bd8f424682142c0550509137602b84dc89b7015c26d44d980ae136226fc05709bd1ed63d087b48f671e843d947b78f421eda3d8c7a10f611ee63d087b8a1731e848b64261808609822f1c7a30bc517863d185e088331e9420c45e78f46179a2efc7a30bbd17963d185e4847b190c11e44a18c82128233ec63f0cf904e602981388277014c09d413d80a604f2066c051019902ce01f80b282530104094413780a604da32ec63d0cb9198631e86608cf718fc33d46798c7e19e233bc63f0ced097e021825e84cf010c13342638086098a132c04304c912ee02284ba8983011426044bf808a12fa261c045098510463d2841088271e9420944158f4a105220bc7a5082d197e31e865e8cc718f433149ef80a227ba25ec6e9097941be376928a9f8f1e8c91c4f75808a45e2725c153234645da536c7a114d91efe3df8014954f1e843c48a6d8c1e1ec2522c4dd0c8212743b54a2b8d921b1c04d9200941f283c83d847520dd283e23b847921cd27f601780270a1527e60da81af011a02ca4f7c0eb0a96025604a80cc939b0b14227831c938718fc1418a6c937b1dec31e865d0f3e0a9c4c9440f881e1b424d9c6e104860b4a4d3c6430d92098c17b49a588ee41d24cfc47508f242124cdd16b21a2192c8ab4997a142192c82e49958eba1d544c9c3fb0f3d263e38184f90ad1262e1f9807e92cb1e3435183f30f3d252e7bb8ed90a7a3dd2497cf49228e14f48a1486580a601541ea45d79e2a3ee40e690208b8f409c7df81cd1e350e4e381857d0e6901ce2eb804100860e4c1a685d7234a011425e898f132a2b6c03c807b0d821a648d38073067a1c144b2867f234a24bc18c82b30d9e) (ReplayFast.packedGroup 6 0x510e73587231c2d51061538262a87f1ddc3258374a87b50f46db84751b6950f623b84791bfd50ee19a8730a8730abc1fd5437821202349005435918249142015433899a3992a18c16f02d600ca978c77f25e150be35a86bd063950b611d836ca8571bc48c75429892a12faa13c8110fe60482a12c2a10509508e119825ea8430da41648410a83f198c154918ea83b1bbc25c8662a8371bcc17d541981de03dc298517582e217e48ba47258e561c94368420f80a60144107541582f64814a0a541789fa17d42f1541582f60b2c20c52058ed24812165c6cf05920b2c47e54138b2a174aa08c2a704cd503e0168262a81b1bfc34c872ea8171e341e752f5a41a17bc97a540984864feaa03c6230e730d2c39bc7390d6a1cda93ac6eb24e923ee31b88fa8bab1da42ea85d922e61062a02c3530f0e206a464c8c9121148162f38509240949763e9925ca8071bc417c54018a06158a9ffc12d1fd9210606d8327013e351442053fd864a0b4a9fdd38506a6214a9fcce231179224632685191122234a9fbc60b0f614fd61548266a7e7225c2a1473b8e761cfc45885bca7e3133448053ef8f421e449f6c35b0ed54fae15a8400a40f15ec90353e986c2049c1cb52e1857e4b828eac78d07da4752978c6f125e14f9e9f18138a7cb1a8c039807ea7c7044408993e0a7634ec425d53e18f321e543b553df86e609129b0c4dd09b2470c9b053dd8f3a1e6c3cb867907764f6e09d93d9822604443b5532789f21c4499353d791121fba9eac70b06314c0e98186a48a6f14dc35d852e9033038440c8574a7a70da41648416a7a304849e7c3e1279b21843fb53cb89c2124409193b909614f26336826ca37f12fc25d86ef237d4f1e415826aa78b00dc06e87c4a7374e6c3e753c3871604a22b5c889100915962b2856aa013013c0259008908f1c1c3dc43298fa2211c19453c1896222043f153bf825e004413553bd8e1e11843db53bb8d6a1b0c29953278de64c9a9dcc8810ff14ede1ad9382a76b1e443da45278f261c2c14186788a3f1aec36782f487a7147c29386d087970f4c3ae83ca903b236c40e537f81ca4dfa9d9c49509754ec62bd84d8a75f196425f53ad822a1daa9d5c0fd02454ea611b8262a74f0484005809ea74b06dc0c053a388ea0fa29d0c0ff02454e7e2a684d8a73b1ff49cdc7f302454e661379397905620829cac8290fed4e4e1d4822d04dd4e4624a891d0d2e12fa9c7cd450fcd4d8e0909363026102e604180b8a71b022c07280cca7171d9c3ac83d0a7130a941315387854e09829c2c35307b20dd29c1c78d07994e0632c84c2a6ff022c059537d8bf6306a9bdc0cb08c54de6081812ea6ef03540699072a6eb021c05b537381c2035c7864f7f807200f401d8f7ea6e30ee409e46938fa22314349536f8b2a1644679536d90e220129b5c11900654da61728260a6cf14f42df534d86c64d329b2c12126c71fcc3fe53618e121b429afc1cd1e254d764268376a68f10dc9a3535b86a64bb29acc2c526214d5e14a87d4a5f31dc497c535588ae0b14907875d08314d4e1b1843b08251106220841f26a54cee3b89262a6731e1c09685bc88a70d8c229933926754d4e20984150eba1b143d953518dbe4c5a9a7c35508054d36227934b858a10629a4c4f10a394d1e0968787268123d622b88f4a60f0d8c2279306a68b0a0c1ea51a382a6468a9a1c10f02714d061ec835307614c1e1629306a67f0fb4998533d857e109420851a3886a468a99dc79108a61eca99cc6c508314cde1b1843b08214cd612187770c9d4cce3588408a6630d6c8e4525b86c610ec92d52d1883a4b42997c6ab0f554cb61ad83ed07294cae15d82f8a6530aec18e532785761b42992c76d26471e4422e870f0f654c8606c80a4a63f054c203531d8f2242f298dc24306e94bbe37192eea633164c2e652158e1e485298bc4af0ca14c5612e839aa627108c1ae92caa623108c8bc4859a4221b423a6c8590e9949ee3bf927aa61f0cc4246530d8efe463a985c6ad0b954c263b99262a60f10640ca8410a60b022c01953038f1619f2608c77b18214c061988488a5ff0cc421e8488a58f10f496352fd81c2087a97dc3530ee64bb297cc6e30f554bde20f844111e94bd6371926ea5e704b426685bea5e3097432e52ef8dca2e62976c6370f0a3802975c43918e54b1e16292c6a4870ad492152e981621bcc15d833105f148ce9198214a5cf1f4c3f443b386b20eca45ac8b50b79462e3be918aa5cb1b3c17c5231825a1e1c91852e386b2100a8d1d1a30805214e429874c91eb1c3c16288f4a5c3097447652df86ba0e5a954c42525510bbe17786d0a5bb09743788662a5b71bbc25f52d9856a0d5420352d78e221b4296ac5910b514b4e2058462a5a30afc20852cf89fa17e42f252cd86ba1daa965c2c5082d2c5615f91788edb2c543b692c31861482627e9208a59315ec2fa8630a57f1e2c95f52c7883645e2962c49909754b0e3c787070f614b0621e929a98371bcc0588532917f1de470048ad883e22fa3b6cc1b0ed916ee25786df0eea16442d488a91146388c456864d0b7619fc2628676a57f1a5c95d52bd82e245d295dc70b0ced4ae611b825e8edb1db461852b782e2107c8ba4c239156244a60bc4fd0bea05c42f24c118f161a5c3cf83f90b76131433b867b0d6a4684119865c8edb))) (q (q (ReplayFast.packedGroup 6 0x138495951db828e476a9e8c14927a14f7631f93dc8a8f180c2a34a4580ae2912449c6d9112547ae27891ea858310b416052d58ee24b52936c10324d9541606b9504a9f3050ca7c527d8b2649f2956c775255936f60298dbc85af052416b550981ae5422a62c0d72989531e06b94c6a98313a4a6040a381ae028aa37c14328dd513e376944ea7930a3c9e453df85264f7a970c42325c14b2630492c8a5ff107497f44938c72124a3ecc63b0fb108c631d82308faf18ec3eb549181de557a1c7c2a7071d240e35b8902a8e31adca48455d83f215729dbc3ed276d23ee37e88fa8173034405c5369854a4da29bbc0d726ed4dce0719372a5df1b5c97752e988564ba23eec1410fb9474624c91d091af0aac46b483f81aa0caca38883e91e71e4447948478f1e211a96ec77f25b90d3635c834ca2db010c8b655698e22032c1905567a75a02640c04f398382071479c54d986c25362a0ed203249e05a420b532b866a4caa1cdc789236d0b063bf825d11da507416082bd00660d84093839aaacb493420355638f2619f2ab0c2ab00fd557e15282e5069d5576152825eaa2712eca8984beaab71c449c6530d84be4c341305559845a091aaabc77b0cb9555607585512aa707e492955518d7615a2aa7c7110acd55362d391daaa97009425f554988f2087aaa3c1bb2945551635a86c505e9550e4228814aa3703c4a8d5541855a491aa9fc099012e1b42a9ec50d276554ee1618032aa73148c9d954d986be00ca47ed4d9042d05f647e817d006554de37184f10bde1462966c7a5259954d638784610f65470695491c12a6705b40b49200931f1bac27c830b131d4b562f892d4aa6313bc28c552faa5e2d3c5a285ff16ad54bea978cdd0c0633faa97c6050c02337a18fc7a10e1e1ec43ac86d0862f0c7c3628316aa5b18dc37c87cca5a31a5c293518b86ba106c8c5443b86c610ec968552baa4e04e42cf85dea5b74b6c299452f8a5e14cc3779428a5370d8c94d552981ce494aa93c11329661792a92c3f1079d4e7607e939caa47139c248853b29bd4eae0a093aaaa430ee409b51c38aca24749d991c30e1215a2a8fc4bb2766125c2b1551d9a8a53baa8dc52301654f1e1b983e5278e216aa29d4530d1d546626c94cd09b94eb608b93acaa2f1454a8ac08301a20282a89c6ef0cb954462e28606aa1f13a43ea550d845a09aaa85c03d09ce1f52a36d46d0141542604394c4aa0f1e5c3cd91d8aa0b074ca62545d83fe5172a81c54f09b154063ea94ff902a085a2a9d38d13de154aa7ec55101d60332a7dc1b7042d53e60dc8216a9ef0214a7854f5901e085a9e6d3cd07d10bf61b983e885e70bcc35e82fca9e715ac2695427a84e085aa15c25f2856098a32bc77d0cad53c606e8513014153be04280a0a4db050c0dc926d02615226157807ea73b05049ce9488a9db0a841fd54eb83ca4d0aa74c08301a202daa73c69f0dd21cc2a72c21511d60f9aa71c0fd23b553860f89342a9bf16dc26754dd88aa4e32a6dc2a923695366a38880e92bb25744ac807ea74b1c343db48c38032008403f438d846e0db200bc017003e01fa1bec38d06fa1daa2f9c7f50ff21fcc3f088c3102202842f98217010217049d253c189c614ec2ba53a79a8a4e9a009c0130016145c9e080a0a9af145c05054d5a7b204e2a69c529097553463c584dca567013c24892b2871f0df4131437f82520dfc1c7876aa99f160403f54cd8e1219e29d8c49527614e062919380a997051c9d0408f811e024436854c98072087c40888130fe61f4c0038122a98f14fc0e480b6a8470a74a1154c58a7a02daa61c07d016600ac25d539b80724e6aa60c4910cda1342051c0830a26028aa2cc6ed28b152fe01f80ed00fd152e2a585538aa61b42a5ec4f929771c442b154b9893213022afc5570abe1b42185c30106161b42a5bc0ff296b169c9e554b383ea4d0a16bc0ff06e60482168c2d10d560b5a32bc65723b952c625f94af805e04a2a56c143020606e4936812e8227044c09c54ab851208b412454a9855e0a9c32e455d8aba494aa53c0df246504160818105255e17428edc21723b6048aa52c55d1329528e04380b4a943233446c549f88da3812a4ece0508e6386aa4dc093240152463649490a9330fb4a35549780a601549c5549588722cbaa49c0d31ab5524617d938905f1523e44184d0a91b42c4142548b8282522607e812ea8fb51e472e84e71cd549fea3e927f1bc9521e3fa8122a90b010c01f82faa9070364a40c085013d4e2631e8643271151fe6b683731bb551f614a828f1ba551ee01e803b1bb951e627584e91cad35461168d50a8ef03640708d34a74f1fcc9d35475807200f46b74dfd871651aa194c7210651379e6f38e17051637f26f3c299051e379aa39c72d25552f3e5e88bd5095e2f3aa38c7e5016951be06c80850372027ca36c15f042d51ae31e8643288151a68cb884aa8cf192c6df5465828604c2a31c04f00963632a30c6b10ba1517e31e86430552098a915c6df095e48aaa2ec5512719516e2ca85cca8b30d2439a54578c7a190425f490380f201f407880f71205515631e863f255647dca1e5453918a1f42a28c63f0c821372a27c343055e1cc2a26c3a91af550de0209436a89737946bb83731c59512631e863f19ea33e43408cf6a88f18f431f80770d4951166eb864b1c41) (ReplayFast.packedGroup 6 0x1f2c48a87ab0d5256d2b4bc0cb04195a5636282f8ad271ba48c756918dda0bdab47c7692bfe141c2f35589ab0e56242ef568d82de14242f3568b8dda0be2b01c6372c0559b620f966ca6a7107c9a953d585760cc49ea5689a32e4c7ab43c1af036a02340c0568581ce0332b41c7510c7a45b41ca568182e24aa2b3cc5f1233557fe1b295fea6db1644b3c4607a6da181a30bc5030c2e178a202d241080959fe36785e4ac3310d4b0c565590ce5952a9dcfc72a761792712c7931c49487e382921eacfb058408c55738e0a55ca4c7c63709e6580a1c9c98f072559ee3d0870f243d2a9e30a8aa6acf318d4b095175884645d2b2ad65511ed59de0b2934caa7716742cf953b0da159d67a38ffb03824262a0ec57d09f214c292bc4f302a610d4301925684a310b41ae82bf238223b4128941cace7054cae5536581fa05049b25671857623b2b37c7070ced198e02280430cc559b60b28412acd71c3c23087b8a55b164c956508b8b3e4b3a750cea1211a144c84551d784a6475ab34c23305ed44b627e85329d7f44b42898ebeaccf05c4989566589fa4df2b31c6370dfa13cc4675661841645fc9bf81aaacbf037c14c9500aca717c42f68ccaac871b1c3b5563b86b21dc4b1d55f782ce17dc30685e10ed2505c111964b2b660824afb959122fe06b40d782ed23ae594aae4c6112b91464608d917f06f24644b21565d823606b2b2dc7090ced49ee216927aacb31dc4b2bc5912b091556ab885552b0d59563578749080158ee2c8963aaca71834ac88167044600b409d8208aca317fc951564fa2da0e62b26c64b0965592e01f804103594c662f69318ab6b17b4ada53678ef6507a0f1c12d0f0e4d9c0f15649837251b246ec35d11b9591e2758574ab9315ecae4441588aa1052b22cbbb0d022ef2b21c23f05ed59063c58676ac2b12bcb0a560fac1e06bab1fc6ef2aad58f60e68f54ac771e1c8cd5639847e0b4ab1bd197116e17b48cf563580aa015c33e56338d9e0bda418c26b10622002b18c5ed2c5f180c8fa54858b265212b16c4f10a3537166e28574ac571094ab65629ab9606fc48b562784660f42b12c4232ad9588e6f78216a8db021406c946cac431bbc8c75365a6ca04baa13c0ff028e509ab0fc039007a16c2ac2c6372b0958761b291d6ac37140c30485e2ac33054cae5924d269d4a5e0178031252d54ee163953aaa6315c4a985617a44e1942b0ac5b12692046c04e81aaac270d6494687872331584613e93b68e2b12bc3ba863509e217ac36c8e23111e233c8b887150a314cb63be932ca68b116c9a2560f823616b2b06c0bf01f1582e10580bf00fd58262d4881f9156207ab03c50b0da158160b3860d0bc1580e37e87cca69317ac9a45601806212e4a0f55ff86ce00caac1c7110a061824ac682c32b0557f63588406a1271e4c14183d09d7711cc8494eb99d76144475c55fb8c1a059ca0b55f9aaca572aafbc2230c1a059c104820b22fe57d69bf81acabe721a42e886ad1c0156163c18e00a47f059c91f541b8bf602c4a0d47c790521f1a1afc35f2b0957c6383878f0cf157be0848128abdb22ec4608e01248a1abc20455cb8bd6572a2a3c4cd0a8e23eaa42c4f30ba1506e37986c52776506ca4282572af942de85b8f1f03b63f0aac2c2bd2b0948fe30585f7247d15a627c8568abd756a40c055e9808600fc17955e7830204240da50b98e1e117485c55e58c16505aaf1c4f90a6557860178180a62b4eb40c0477f8efe4c52aefc4ef0a39577607780b28dcf1b9c46755db83160e2c1794f159e2a076c7dc55d99e223ed40ed9090abaf043ca904497892e142aaeacf1b1f7e076c8595085a10a3fd40e48ee8a10b07140e08f409e733ce48428fb303b63c3a79ccf391fd2072477355d38bf602c40da4f7b9eb63dec0ed8ed89d173aa473d81db1d152c562108b14aba3072477245698af615a2902c2cb240a105aae7c75b0bcd5736290852b0da1572e2c984f10ba1572627c921cab8f1ad4361852cab8b1a5cae1c78b0cf157060da80ef13f156fe79f908f03823fca94dc44f253556f624b84baa2f311548bc55bb80e222842ba55b9837241d2adbc77b0d2e4afc32e8661092a1bbc25d545389d6514a9eac28327a94d163c99344ab07560c2ef55b58b261742ad9c05300a20832ad8c0f7069d127e24f85a09217242c36785e2ab5f17fc6834d059a1a34142ff8ce2ab5b0c648f28320ab5714dc2998045240519ce37e84cd0a8e19caad4c02b0b41569e2c988f6ab4b03a41a755a38c22032c105541f8cc6507c12f55a186c64d340bf859d11fe09f4019559f86c6114420c521d8e224872acec2c508aa1062acdc6ed0e69566660c84391695565e141957107aa00bc09c5179858a45e2acac10702714b8e1ac81530b2a46649715593844606c28ebc2c304fa08f22aad16f23ae15542f2464f8dba1dbc32755918c1a563e2fb958dab0e50c4ac5c5e10bc6167cac4c5090065561e2ce85070bbd5616128823cab071d94368558182ca55fe1ae92a8aafb161c03f557b8ed2177aabcc6ed057e0bd2abbc7890f6555d612182b527f955ce15d86ed0da155c626c916eaadf15ec27c937caadb17dc95e529989e217bc94c556b8c5e1cdaab3c225089212229f5c35527d553260a394c8820b166c082555f8d96559aaa6c1472a99538e0a194e2a567)) (q (ReplayFast.packedGroup 6 0x10a4b5e4251a8360942637c039007a16ca20dc229090d104e20d841298cb17ec05886f32df1317638093f698ab1bac90f4c4d885a35423dac7d510be0f8222cc4590c261ed222fc61308bd30e670a87231cd12c7638087ff8f124fda32fc77b1c9d154e3ff8c710cbe30e43dd8c6f18e21c043c493f718ca317462a8a6d189a594445d88b1073617f42a992311639394634f87369c9f1c043c48bfa9aa3506c8dc4bfb8dd21a7ca73872f24921e7a497d53f2629249e08788fd812606023ffd1a518e11cae2c285368cbf4c8c5fd455398e2184c2a98c6f0f7630e4226922e88bf117c9da455398e2152e309839a876b0a246a843898ffe20bc9df4301810602d201ac47908e211dc108846521fa44748948301036e00d406780ef01d23b0c7a4820b010606347c8814711f900d601a82112b660aac1c491cd1f210e268a380e1042256cc0db82ab0072051c10b880f102a1f941c483b52e4e4504273807f00860c1486690e1051201343ea43b5ab6606dc7a480bb125e01fc00e84d88713203c3f281b7055614e40658f49016e020c03f803f1d8500d610895b3036e0aac7288e4f006a235c1a78ec305760b3417480d9239a3e440a382171022351404f9321010614347a4854b0b1900d610895b3036e1cb48a5872b055655848e68045008600d401f8f912282197c8668ec3028e192c2748927052a0364a80430188e2119423b911d225211e487e82ab2e463e440a38039076a0dbc2168385219a0e2409e8ffd009603f409087f10fea1fcc415882710220c0410b81c11e920144074834f060a43841168289295609b43ea868300fe452c39480728603394472780cf01c20364069834f228e3b0c7a483010e56154a1c4c471225211dc88e846508f243f41da83850712108c21682ab2e463e440a3821127563b0c06c92b3209e06548a195b10c614ace1cf8e511c9e52b47fe83bd29a9450eb5b8ec3219a3e4401c81ad229218c407b857f0e5a1cac46180172296149c32e8181052a561c26084db2282450c2d3851725654eae155803f11ae03bc0d496b70c6202cc00f9260876b0aacb9183fb076a3b0c6e7c2e7032217ce9a6842e876b1e341cf8f91028e394472780d92e4a06548a483b51ffa1e6c9d68dcf03823d24b93830522820f542d3851706c617cc9d54dcf828e085c6e7948aae4f011402880e92ac10ed63c683b5077623fab92c0d90f1a0e7c7288e4f209e52b47fe879b29a95c8e0c68387209e0fec1cf81a31d860364a5695951ff95c860e080d329f237bca51571f884a1052b8ec0ef069d15f62be852cae3704a40d54415858a059420a524f8dd656743b3924f243d5c660b8961aad534c2412196a9121d4b5e16292d6868b16542ff8344a4d749aca4157178bfe4bd2b79c6eb2de55c5607e939aa89f0d0ca2756838ece5a0a90fc7a5243d4c5e3ba9316ac9b13a4b2651b98f4646e2b00c6ef2c0154160439504ac0b17dcb0253d588864f529a8c77526a159b621f966ca83b1baca0e51718eea45c299ac6e126690e3e11b838e8be703642f9571388564c3ab88c22109094a3e370933504864a3ab87c6eb0e615c3625792d4ae17182c35a86bb2e134fdc3ad85dea4fb17fc93e46b3a5da1acab83c613236d21264728848ae0b17c4b1d530188564c02b81c70f230133262f685f119915c0630593bcadff10acab356fd8b2617b498587ab0d4e1aa470088bb22f55bee2c985ed081159be3c7966ea44302c491056f98b0a5bde299853709f612fab7ac70524e95bce2c287348d5f22ec4608e01248a1abc20356f1825a3624b0956ad8dca5ab2b77c61327795bb63059236add71ec48dd87b4add317b464d56e78b26164467f56e5819605e2204c43908115b8e8cb8406adc3059c103536381fa4d8ab07c14d2c1d4cce24a84c090cf219c45c9332a8771bb4382943aadbf1c0c2b340bd817a026ab6ec7a30c7e1c2c8dc48598e0621623e3c03b0f8e52aa999d3330ba55b6e36e8650adb30ad436d88ceadaf15fcb6ac6110c615b4e4f791caada307ec0d756cf8afe5b12b59c2252d655b36224895ead771614b5d56cb8e0a0c6ab64c6cf06355b162fb96c4a8c31c0ca3056c78c6e09b2b62c6090c615b0e15d831aad831aec3618730ad7f1e7439b56bd84521232b5dc6eb2451559e1989566ad73161439b56b78bf6161431856b5867a559ab04c635095e5822901c449041102ae05584ff0a6512e63779203097200cab59c4492b45500e15f9402897312e429652718c0249c445755f38e0a1cbaae7d3b322ad2a9e010812888130d640a996a32be6102230ac6150a06573c55356b18dda1cc2b57d24108015ab69219241a4821eaa8ccc60123315aae361831aa11704dc09f908aad5321341ba56a780a60144102535da6ba243a95dd18f27664aea10dc15502ae086aa27c2a72a8a513a10dc01504354c2e48789091c0222dc985421b902a086610c806504355a9637486c0a8c315f49164409a8c21022373c4ef0dcd466621c83590b26054cb5185d323131ac4356919923115a8e21c835902a657b2b50d16d07a14a2694489b2acb71e4cb2d569f86aa0de2b4ec32307ae122a468c243266a23441bc546986aa0ad4121840728d20de2914c33d24515a6e367831cad33465c4655227895e45c491392d4880b101499d517782a617b48bb886d248a) (q (ReplayFast.packedGroup 6 0x1b1c3b386b706de1a14a3583f3238218f46898af115da1b1c35b8bbf0486376c67c94571bba12bc66a957d2e4d390e1218bbe8d0b0ddc63987590ece562cacf844f07990ddeba78ca50c7a344c31f8d150eb21b1c3b383770d0a1ddc1aa958b2b3e0f341e8843128aa07ac5af96e50c564d3c67c8d072a565b9cac288688d0b0ddcac58bf50d0a0ddcba78ca50ece1d44721839903325152721c63f0c7a390a342c3770c7a18fc3b38751072a1a14721c2a90d491a163a883770eb21e7a1bbc37707ff0fb45fa43778c7a344cba783d72ea20c8c49a8bbf06de1a14a38946b05562bc457687650d921d9c321864111da02a466a80331c8617a40c98da306ee069408c83ff073a38c21bbc63d1a261b741aa87772e9e32943b287672eaa0ddc08d9643023210d409a8b5e9c87390c2f78d0f02d63f1abaac63d1a261b743638765109621348cb890f080e1eacb9a814d0bd217946874685aea25d3c1f68684926b0d543bb82b5048626cc8fc83748d0b18f4689863f1a2a5d54341868517ea0d5446b82ab07ae0ff45758af115de2bb421782cd2eae23bc49a537d9bc2192c72c4935859a18f468986dd06aa1ddc1eb8aeb15e22bbc57686c70c86190449a814d031a50c4687937d1a6e1eac6b98dc901b224240a391970fa6101c3ef82b9013d4df65788aed26f924d631e8d130dba1ddc5788aed0d8e1d940d685e50236343c49a937d8bde3354abe937caeaf1b743bb85e9034206543d58935121e2134a1f945724d736fc6988da501b2051c935575597ea0aac1eb8af115da01fc31e8d130eee0d549478333177d5d46ba883d72e9e329431e8d1315e22bb435f87650d921d9c321864107da52645fa877706aa5d545df82b5048637541ba884b232e4fac2038431086a11b40a68319063a2d7c6d883bb018a06649b557558c7a344c5fa877715e22bb436387650d921d9c35b86430c820bdc0d480b1032202a40d185e519aa00cc6878119026a341c5af97538c024bd2ba8c3ed0c7a344c36486b728d62fd417a9283177d5d3e221974d07e21d643b3959f07995d363a8865aa937043ca4d574b88860f32b72c14d02a6343c2fb8fc6ab3f18f431f82a30d49562e3ac87510f3d55461b990c4a6bb110c245523799221eec67c52358d7a1b14398522f828e08524e6c7051399457635a9550a26f0594acf4f4f8f762bb26e5c6f10d2e555a4f5c7711b1d24d69ae87aa8cf71a8c03f444d926a27dc4f5805100ae19ec2268dcb13ce24d44fb89f10bfe3d3c26685532586282a7a7c67b00ae17ec8b0493593e23d3c33d844d0bea18c4a0b805100ae372c4f395fb126a061c3028f41226e14f48984f4f889a1614501867b0f763d3c5054dcb8af61592226d2351406278c33d807500ae1eec50589e10e0e48bc6e58553089a27c44f3858d126a13342b8860522b948d633d839b14153d3e91b89e08f1f1c0c02b805109f248d233dc67b13ee182c505467b93d619ea383c7070f1e58d24f5c5ed13d519ee33d958b13cd19ee33d89350c26282a33dc6230c3a5b9431280570042007c02881b72e963d3cb8881b91e0e06044f884cd0aa619ec4f5574b838242a429e90aeadcb015c0288053200e403429e8ef28cf727c402b8055004a16443c5867b0cfa19fc34b86b513f612fc9d587752456278aac5c60f1415536e38186bb0a921cba9d2c4dd2dc905d6ac381752b1548fe34c964094ef010ca6d4a75827600bc26c46178bee185a30aca7714ea00ca165d3a50c2a0b2c91f57438bee586a165c5fd15e22bb4165974319490b2e0b882caae9315ec29b42cb8bfa2bb45789205059633e4a0b88dd084a33545df85f12e924d343b6574997ea4c24487884d19f21dc41a983d9270a5aa411f8d132b6e3454b2c8d06a74b48fc30a85fd036e1154ba45255a4aa02da91fcc730c2b48fc23093a5163e1854627860518bd185638686152e7643829d2c457247f48fc2fe9222a47f48fc58f8c5f0bfa18149d28c4eae9331cc5af8af115da505250cca19143601faba3c3a904dd5d16083813688270d74209574382e2107c902574183e604fab9fc5952b09495e2ca9256876710e41d9573d8c16563a9dec1bb1e91186630c93bcacbb0274b2e564386aa1dccb5751f38f0647ca2f3c7a32c86179a1d8c47707615cee3ad85d90f6122fe2c988be8b9f180c2e7562d8dc617bcb1648eb91d6087ab9cc9112e6f388c99a57358dbe1dbc2f787aa8937126c26c5733855209827f1c3690592106227dc4fb18a93cd679a81c11fc547ce37e91f2ae630594456572f887e474ab96c08d00655cae3be804300820e621dac04d076948b6380922ca63f054c98f874b0b995ca62ca81530ba5452e2fd857b22954cae376932aae4f14b40d48530a75713f49d55725914e4b52b91c6cf0a595c463128f1aad7b13f43758585275554a60f39528acff1c0c2b1561585aa036c16955378bee05c4b3f88dca7ef1124b88495f8c064ad2222c44512bd4efe19e87368aaf1b3c2ab8320a3331e1c8cc53b58c2215929d5c5f90a594ace2119178a49317dc8a5c2290c61451e34088fa916b0d6409687871169151e3c18546a28703dc2c651418c02483288ecf9121fb053498950e18bee461a866c1531f23572c45e8e23111e393a761c5932c29393e25791710e3a54da6a8c7532c090946379825098e3) (ReplayFast.packedGroup 6 0x189429685df246e5484b29937c9c2f18f470b976f0f76344aa33d4671ba15d9623c87230e3e39ac3178dd082ef05cc0bb573f824e0314900417782ee4802b4cc7bb19a954866898df919a951ce23d83189c87344c7218bf4a8671b243b397809d5b10cc5034e638d7e1b2435b833f2ee20c6a714c63d0c7e51ca6f2c8c32a4135de99a969927d50ffe4c289890cf50dde31e864307fd031e69885151cad02a675680c7147228f405483770d7e1adc33d833f1c51031e1f8973e81535cfcbb2837701525de472440a981523ab4b9f97650c7a32845c780c728d6398a063c3ed2e7d02a6b9f837701521b2435b83eb068e5de4a3582f481535cfc1f68ead147a5cfcbb283770d921adca358e49015236bc0c8977281535d947568e492e7e51ac51e83770d921adc0548dd1033a5dca054d7651bca35dc07f814d1c925cfca35863d1d5a32843b786dd147228f4166839f028e5d9c59780a91b365da49ce812f1b9e363c3fe8d3b1a8a4c82054cead147218fc6518a3d2eca1b1c36486430c8204d464b80330152026c06384db28663222bb3c1bd0372394c1dc8d9a9bcb3ab4b9f976506ee18f4bb3838728d63794bbc8ca117ae090cbba8b8eaef31afc35b84810e615dd6b9f9767070e51ac75683770d921adc51e81a32ee75d8c17b5767aeca3922756cead2e7e5dcc1bb86bf0d6e1cc41f6803f01de5d9c4c55773aee64a6cbb98ead03224d32bb9d73f055e3ab401f83d706ee18f41f69773064603bc4c59267066a26c44c4893514155dceb9f8ead007e0ddc35f86c90d6e1cd40788e3b13155d366968e350a2638fa756cead08ca5cfcbb283770c7a1adca4c83f307da5dccba682cd085e39246ed93e524ce090c4d8574d86ee5cfc756949907da5dcc23286c90d6e5d34bba57638d6e01ccbb15775ae7e0fb4bb283770d6e262421793e51c915dce23286bf0d921adc19f82f7085e381439a847901ea36ea4f5c6e113d53ab61bb87590ece113c9a688651d5a54cc988d06f13093ab63ac8767089e21949a6973f06ee1b2431e9307262205c4a9990c928d626bc56d8acb14b6090c75648c9919223eabb8c0eb0e6936c66908db5059e36c2b9fd77f2eea50f4bb997792efe5dd4bb894970ece1d4451c973f073210b40d381a3171e3244a9596e92ef535066bc8d4103823672bb4c7650d921d9c35b86430c820bdc0d180a903224daab9fd77917ae18f4650876f147218fc65197732efe5dd4bb894970d921adcbb482f7016210940d48c81187a54ac1aa8c9b2e6a325cb9f890eaed35de451c97732efe5dd4bb894972ed210babb8c7670c7a1d441ca91c12ee23282bbad77f2ef25dcca4b86c90ece18f435b87512ec25e0c1ca9775194228e45eb929f020e48046ed8243171e02a417d5775aeea36eabc1c377066a5de4bb994970ece1d44bc1842f2e560e640c6812703464d3c5155783a92e5d941bb86c90c7a113c9a69311260e54cc86489af15b6296c3b986dd1b1e2a6abbfd7792ee60ddcbbf83352f065e140c3934caf0b1d9c3a8842f03320e62bc1c3772efe03ccbb994972eca1d9c3a883952f0619ec7245783a54226babc0d533082d5dfea4b977f06ed5de61149778aeff1afc35b87350e625df607a93e4aef7384c6f082cf1a6d34a66ff8dd7059e34a26eac293052e3752bbcc3772eef110c92f45cf89e6173abbac4771c355dcebb983770eb21d443cf8043292e1afc31e86430d465ccca2c807eaee70ddc02194970ea2259493057658eb21d4433f97650f3d5dc636486b705ea47045eb9283171d5dbe6ea864b1c155db66e9864b1be55daea998418aed354cc9a657658cfe0ddc35f86b70e6219fc1bb86b707da5d9c0399764aecf0ddc35f86c70eca1adc4d887730e5e15fc93a86230c5229fc52f8ab70bbe5c5c566576586ee19fcbb1c6bf0d6e1cbc07b898aaec31d643b383cf06064e2aa33d4671b615d7e0cb818314555d3619a82f6ae9719fc32d437786ee0fc41bb974b2e9930e631e863f18715d2e1bb87590ece567cba5575d86e64f42badc03b05264972a95c6430c8254aabaac1ff027130e65f8868117e5240e72f8e550a2634ca1bbc9030f760dda481cc3907da30e41bb975507e651c451e8a390d8e18f435b975b00fe240ca2b92272832510abadcc390c7a18fc955575986aa0dd2baacbd728d651c431e8ca10c7e2e3c12192ab1bc9398e5eb82431bc938ae1218b8e98730ddc1cf87590ece562cb22959f079a0f4431f86410c7a137425f867f0d7e1b1cbaa8e2b187218ac30e94550ac6328c64b9227191217d42668c9b0bfe398a61cc6bf0d8e1d9431e86b70a5a489ca1e862503d6177c2b1952f1871489e6508c91192e32043b792269c5718f431f86a50552190425f947b050e1b1c3b2862f0c52188ca2a85df194228ec6488c9b0bda389c6e48e5901be052c71557558c8218f425f86c70eca5d5431786290c46515470985df2dd23242baace0b0d8e1adc70797550a5a384c28897578f763202baace0f0c7e190426e8e0d0d7e1b1c315861d28aa30e42b1853b19115d4631e863f2e9f01f435256e58c7e190426d56458c7e18f48fb958aaa5750c47e3549d8c7a18fcb2254718c7a18fc650868119454d3e3ac8767060e0c141e651c1a93a36ea342c63d0c860b8c1ffc2a504c10dde34283ff15da0ddc6398af10d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b744eb89db0d8e1adc320867f055a01fc60c84bf2832363c60743ff815218f40bb8c2b0ede1b741ff89eb0eb21d44208879f0cfe1b1c35b8641185e306425f8d8f2e4e303a617c0a90c7a30ac3b786dd0cfe18fc61786c70eca1adc32086230c52306425f8c1d09ba177c6c78c25181e17b49038e61099a304a4f5c7590ea210443cf80a913b618f461586c90ece1adc31f848d1a5227ac3524d298d7e1adcbbe873493d70aa417a839516ee4a0c5e243ff82ee02a44eb89db08220d2cb2241efae8a366a0bbc1ef17e602a4481817708221d6431e86410ea21e7c39682ad097e27ac1ff8e6324cd27ae36386b72e4d0ffe20887590ea21e7c156867f0d6e01cc05489031cc60cd403f83ff153e27ac52f4bf388225912481c63f0c860a7c14245a59a5201542d2464d9b6636da2d2c6bf0d9211549348d2883df104405486bf0d921934a198e531ba6118c0f789031c5507be05486bf0d9207bc319831a83df05dc3268dd30ece10440f78bf317ae169405494331ca6118c36486bf1c765cfa6e9c1ef0c9a05dc6e9842317ad374e0bb841103de1afc35b84230f762fd439a862f287934a63b3937c97e75cac4d745a5882202a43b387510b4a0e62326c0a90c9a11245f9464d815219345f9d4331ca519360bb81ef0c7a18fc21e94331a5210a45e68b6317e62fc458483590dca0ad43b792432d5e21ac4348e2325da19342d18be69a5310ac0bb490d9af607346a14903815218ce49a927c8b4b1b2435f8e3b0eca1d9c31f86430c8246a41c8831b0632118c06281fd03ee4daa0f7d27d120616940bb80a90cfe394c36486bf015224d418d836f28be19fc3b983530c7a07bc22a84250c6632845c783dd251e374c1d4813d1af918ce208836f28be0f64a1e819d01ce1eec69483ff177d07be20880a908c607bc61e45a586a605dc3ac86330c7a18fc3a8841f0856154c6368b810ee61e1436e82432866243499a88d11036231c48787ab0b4a31629f2c0410c86190404981090065489e36b86dd1a25394e35f86c9063224d47294903a8660ff41b7890302ee10bc20887590d9218f435b87510f3e517c17b819d016250f491349038d921afc71d8177082202a431e86b728665b34215958b24fa24d44818e6327c9240e31e817708560dbc481878508221d64319863f0ea21e7c352807b28e254842fb952aab172c146bb8b5aaa432ee46bb8d0aa8e31dccb7d92e319d550ce20887590ea219fc3cf52a1856a5aba8e0d197121938ae0f7831a926b18fc321883f85460a120bbd1c102ee38c21eecbd71c5632820bbc4111c3624d41ee8177254250ca0bbc0a9082205dc70d8935135e50ca0bbc7670d92105c70d89350c7e1d44b958395072e05dc8d4952087bb104470d893501521d9c3a8883f1b0e51c41ee972b072e5d1408381b703d607f49008dbb1aaa02040a5947f81a6527405a43dd87ba20fc6c3947101522f5c224813ca8e3104470d80a908ca118c0f584771b7520fe2088e1b01521d6431f86430ea20ea46f6828505461e7a1eec4111c3624d4054863f0c860f641ed83dd28fe37b41428311060646a41518d551c0a376c94f8e492b16361c41f8da3286e34b41678083108120fe31e8087039a20fca38868108922d6aac5c1072b1551fe2088e1b07ba0f6405483a91b0e562c1b784111c36041ca3f945f1c9219b4a288e38ab1704dc0db81f303d607f46d18dbb1aaa034ca51949d8fca203c10a493580a6015449a544d9afe366c3368d8ca4fb1044ac54db3a89a36ca8e0c63f24fa328c5728ae9082202a43b3863d0c861d4470d8e3107b22fcc1ca8397235237b41d48d872e8a041c0f981eb03fa47049b48a2aa4fb104405487670ea2386c718844924fa52741cb96832a435d1449a549d8c7e2ef431e8d110c8609949418bf2a4fb18fc2088e1b01521b2435b833105ea46a46f683a9027a361a61cc2431bad07be0f7943c926b361c1d48dec920718f431f8d11177a35dc5f944118f3a54847248c39120652741fa87672a421b24481847f08220c8c1eb863d24fa344c6398bf5066224d45df549d98721adca9089030f3a1afc364863d0c861cc41fc83f504c60bd47218dda9873548448183f907ea30e438f8e04987330e4321863d04c60cc419d949d1bb6090c93355218152509448194738d7e1b2424094729207515c4814dd19b8236cc3368dd0a9573774a558df2a84b18fc3219424a893136c72a4ddf9caa192c6ef4903920649f63ce86bf0d8e1d9431e86b70c861904397873124ea37dc2c586230c520aac2ef88c3002e499c0398033153e2adc52f8a7f159a1dc4257927ca6fb05dcace52178eb21d444c94903920651ac1c2879d1c924df4481804328d60e14321863d054e098471a94490d8e1b2435b8af11a2612bc66a9217283201fa9bec7bb28e1385e15595b092071b1c31e86b71c2e0aac9be8aed15e2240c03f923728325482481c63d1a262bc4576863f1a2a02a432182850eb21b1c3b3875f0d6e1d44bb6866d00fe03dc0779419148a240c66a537d9c2e1eec3ce86c70c7a1adc31f8ca1194632943408e5d1c92235c9be8c910a6212bc6404e178f3a18f431f8e171942328c652868128864df631f8ca3194a18f465086810d8e1d9431486231ce648dc2ef96e89c2f1e7470b84790d8e1d9431e86b72eca344ca33862b0c5e) (ReplayFast.packedGroup 6 0x1f9c18081db0aba396a00cc0b91b161f9c00c8d5701a20c040ec8e1b1c9900669408df30172362c0a092a7009a20b43fe8039075a09aca45822d039e07746ee8da51cb6010c1ff955500321f3a05cc7e70d2239349b58e0b01720aac0298de500fe06dc0f581fd007e36fc6ab8d311c5a0c0205cc63f0c8203a407b80ef1aae395c69880b90a7214f4a24536b8d2239343dc86bf0d920c8c18d81fd02794b9e3ce947c91c3038c237872306551a4634886bf0d9210c418c46918f7237cc47092e71cae51443ce8e551cba51f4336828f0e3a1a42973c2ab01ee230c09d47b98f7237ca955c0e1042d1ee63dc92a7851e4a0e3ce8e5c8f730e7c41694992a1a37722aec55d0c4a355c0e08dbe8abb18946df80df03721f3c6d295551cae15743dc527d8c7e19042db926989ba395270dce1b0382076c6df86251cb538ae155863f0c860a1418183bb060a0e7c7268d8b1aae0764a454c39809a0a3c3e7490d809a012c6f983bb1b150ffe321863d054e098435f863f03e6397471492ab28b2395c53b87b883e751e427280f71871006606e8e5680070a34026863d0c860064020890d03e649a493e8dbf01e638ac1ff83e510b6217c415826b000608b43ea8ddd054a4da469880d11aae0144932527d83e649a4486828d009a18f4321847707ce216c42f882b04d6000c11687d51bba03649b48d30a4d3052c90ccdbf23f71d6435f8ead8c4a394e3d880a89b6701346ee947b045a4a9a0f9c90d00320104146804d0d8e1b2431e8643073e0ea41d18d8b1c9a014c08397452402394c0db81fd03e6026c6df8d571b4a4da40a58e2d294651ec97343ff9cae0f5c3b3863d0c861d441ff836f1b66038406e8dbf1a624da40ce8394921b0f5c3ac87510f3e18f431f890c9cc7138c1ef40198c7a18fc00c86831cba24368fb872d28a2395c3dcc4e31ca900661eb898d121a0e8c72680191b7e38b43dc8d6f1bba0dcc0a49475051a01343ea885f07d138b60698e1a8f73006423b8dbe8d0713941efd4511ca900661eb898d121a35bc6ee8373045a0524a3a828d04d201347298019004203ec09087f10fea1fdc415882710c209b4a5583e90f720f7c3ea95410d0639724c6c7670ea21a141cb9388921b35bc0a4828d1bba08b49e343ff851a4e246ee822d04d620ac42d8e2d1b7e38ac1ff8d6f02920f921ffd3891bba38b46df8e2b051a08b4135882b10b60ffcaca8d8b028a0f921ffd3891c5a36fc1eb81b7121a041c0f483fe921b4e246ee8e2d1b7e38ac146822d04d620cc401882b10b60f5c1348d8b27160514097898d07c2040c48693e51b4938b60a58ddd045a0a34135882b10b611dc1f3490d9c5624341ef4e2b86de4e247158ddc87bf03cc3dc83df1b650ffe72b86c70d6e065c0cd83ff1a6214cc72c94970a2a26ea486c149028a35bc6c58041032e060c083890c9b67395c146804d07ca216c42f882b04d6000c11687d51bba138c02182a5187346d472a43df81e60a3402683a907be394c6c58019004203ec0838d6f28ea04843fa87d5243251f23dcc28d1872377411684751c1611dc6d98dbf10561ee41358d8b073e0e8c72681eb027936ce23b8dbf1c5a355c0688db29ca70e7c1d483a31b1639340f581369c5b11dc6df885b18723774032828d060e39341d183e51c5738d41b981991add386e1838d56987330e470580df01b6374e6df8db39a6235360ce8e3498731a1471a4c2f9bfa51ac6b7836f028e0482515c4310c6527ae1bb82cd013d24360298a2a8f730a341d4826a82c7058c90046338f7202a2208c0d301be35321ffc0412ebd0f761f8942485ef1d643a8959f0f3d07be48681b9037634f20bbcd81020e359a054c3ff015218cc0bb843105ee0f744f586c90ece07bc51c8b2f08725dac61e41ef82ee10c435f86c905ee0c841ee81ef13d610443b384371a522564584841907b2526c6c183ad1bd10f7635f86c917e50bde0f78177086202a435f86c907ba0bdc5f9c05100aa0c821eec6bf0d9218fc8d4938906310bde0f78c3913d605dc05486c90c7a1adc31f86431b660e8c17b8ddb1bda52341ee42f783de2f5c61781770862104405486bf0d921adc2178bf306320bdc49a81a32866512a6d9cc390c7a32840f780a9185e05dc21884111c3610bc6d983352c8936ce35f86c90c7a1adc320831905ee24d40588e2d0982511261cc17713d630bc6d9843103de104405486bf0d9218fc2198bcd07b2386c61c8bf306320c746ff91a908da5da40f48db69b673ab451c4c2f82ee10c4364876723f507be0bb8431082202a435f86c90ece18fc3a88db3185e0c648d4839901521afc0bb84310d920c6449a89eb082250cc2458e2d044a0e940f74c2f9b6605dc2188411066210a46174db382ee10c405486bf0d9218fc6d991a906320ddc5f9c33517e536ce054863308221d9c3a883992e5627ac0bb84310d7e1b2418c832100a24f944788127240203146c7cd29292a30f2694c43708662c8261ccb810c7a31b4208864304ca30e45e64c2f8d7e1b243b387512d060e541bb831887ff0ffc19e8bf307fd27ae1ff8bf3067202a41ff817708621afc3648903064203a44eb89db00fd0ffe0bb843101521afc3648633063105de054817707fe300c20889eb287a1afc35b87bb186218bc39a49eb88221d643a8879f015218f40bb8c2b0ede)) (q (ReplayFast.packedGroup 6 0x369407d83291a62545406386911c690ca63218641007e5cb2122c1f31cae000c01c8e63003238840a480111aae01243e78d45064e1fd4029811b0ece190c3208751008609141b78397024203ec07f80331b4a023469887b92a29091600c811b131a382c0248e21029200e431e864328be099472e82cd065100460f98e5700060c9c3fa8e6300a600647108149007218f432183771c1600446ee80432936369407f812106de4774a2f82651c6a37cc72e82cd05da30e46988d45098d004619387f506ee382c0f98e570006398c02980191c42052401c837305ae04846d280070022526c3e7803f104634c4167824486ef00647108149023626346ee837305ae04846d280fb03e24d3c09b40038032388407180d71c16355c0018376864f07cc1ff832686ef0c146f94327807207cc72b8e63003238840a487d5009e0f7a0f9c0191c42052408d87670ea20ddc1938da501fe07cc1b78399024226343fb8e0b10c24e8a0f9c1f31b7e0064710847700320c9c6d280ff1c42052424181210fee21841bb83e883e7006471084c9000637cc18181f31c99132670583271b4a03fc00c8e210292120c09087f710c20ddc00c8e2102924e8a263c08501b6027a241c3271b4a006471083770292046c01c863d0c860dcc6ee8e35131a517c13291dd05da382c72e82cd1be634c406d804d29021f7c34187d2864f38d42f980191c42052408d832701be03640698e0b1a62355c4c6803f03220144aaa949b253e396c6c5927d038a4d8a193c0191c4211dc19343778c7a18fc143829b052e3974705872d0d490c9e00c8e210292087c00c8e210292046c409881510ba211417e8ddd131a382c14b832706de0fa2193c0191c42046c4c68e0b052e18f43218265059a0c9a17ec81310ba052414982fc83d7188c2ef41e78dbe224205cc0df2a91006605c8e0b090636fc06f8147003211e493b40198032351405c848303d61fcc6df8e0b08f2079c06f855d013e002c6178ddd05220c9a0f9c7590d7e189c51540b983d602e40f3cd31032238d205cc1eb1c6a17cc0f380191a8a07cc6ab8083013e0b3405c83771bba38a472e8295098e00e435f86c9028e1a0c3e987d50fd220041808e2b16820c820f9c1e703e602e47148e5d03d600643f984c91bba0a543178dbf028e048407d80fd1b1607c43418137060a0e7c6d98df283cf07cc0f580190fe6019406c80d1024236fc6ab80fb01fa079c09c8d8a83e707ac71a81f301b217ce0c38dbe83e702e40f580191a8a1d6435f81f3013e020c6ab95551ca507ce1b7946b1bba38d424080b905560b347148e170e26090c72e829503d6131c01c86b7030e36fc0a3869300e607ca0f5c1eb1b7e120e31780b883d736940f58d3101fe02e400c87f31a8a051ca418121059a157471a836f1c160aac71484810be6485a0f5cda501fe131c05c80190fe635346df814702420dbca358ddd03d6120c14882951c1638a472e44c7809a2434a128df2890702e46d280ff00321fcc6df814702420dbc71a84831c160aac71484811b9e485a241cdbf028e369401c80df0fa61fa424195471aad120e01c8dbf028e037c6d2803f0172046c3b287670c861904028808b00660464a2e8e5b037e11e491940b9807202e46f9804d07fe120c705828b098e36fc0a38e570e464b9c3e9884308f20caa470c5150149157631e8643059a0b3c9c38ddc890723842ae84831b7d15762ae8d5711c234c40418019017237cc1ff804d25ce351401c814713d6377414487d31026085c0e38e4d168306dc70d81bb1b16575c6d248e18aba355c05c8df307fe013497380390c7a190c9b48ddd051238d40c88da5010e06746df814703761f4c3f480b48abb157471a87eb8d8e1adc17381a90a5a4dfa2aec039017237cc00c83ff0992377414492e7009a131c6df8d451a6238d4240855d059a49ac99087b9818e1a460ca8e588abb03a41558307069e215c05444c980a20aac00c8d450c7a190c021946b04c24da41b782cd1a624e9ca4081411b4a526c6c544c79a9a120e71a8d3100320ffc6a281870342369472c80c729dd0ffe72b813381ba03846e940b9a5ce395c05c80e301ae382c1828d56817302e4a1283bb1b1605041db8e4d121a00e43e987d51086200471588e11c1502e6a1283b71c9a0eec6c580b910021fac0998e0b060a355c0ec80bb0a7214f4b728e548267509414894991bb902e6a1283b71c9a0eec6c5839f0d7e1b24715948b1c160c740e182911b7e377407380432379006601c86bf0d921ff400c942507760edc715839f121a362c0f58e4d1c16522c18e814103ba073c72d8da52aaa395c07187cf05324a0a00ccdf30172362c0a092a7007201340f587cf0f72046c00c8d3107fe04cc72b43ff8ece18f432180e301c2382c6df82ab26d2067424191ac826737cc05c8d8b02824a9c01c804d0ffa07ac3e7813324fa188c72d413381fa05043ee8133075a393470d8e0b01be18bc6df41eb8c7e19043ce8e5d09ca49a200ccdf30172362c0a092a7009a00e400c87e7019e1f3c97380eb01ea355c6df81c1060100666f980b91b16050495380fd009a00e435f86c90032382c18c81eb1aae036c3e787fd0eb21d9c3af863f0ea20ffc098927d148a396c72a820309c613242638e570aa22d021ffc55d1cb607440e28da51b7e061c71a41eb81b6) (q (ReplayFast.packedGroup 6 0x3ab46e140c5818a17f409940c5802234843128d38802301a400180d901a6057406394771a320f7c1828d3b1a4a04bc69984910cda031468e80111a3e040c0dc821109a615aca324211825e34cc2db86231a710046001812f1a66124400895551a3634e40e285b702c353cc3ee40c581b2031c0ae947707be34ec0698d19060a34940978d330cda0584028949b01890586001863d0c7e010c0b08ad0818b031c06c80c51a5905863258d22818b05840208327018e03640ae80d31a320c14692947707be34ec0978d330cda000c31e863f0d0a348c32580c503fa11f45ac82131939031668f863d0c7e34bc0de80c516b1058606c80c71a3e05740698d19060a3494a3b83df1a7604bc699866d00061d6435f863d0c7e05843428d230c960c1c69781bd16b207fc3194161842206aa063c15d01c2000c25180c70be61fac71f40c781a6031ca288d59000605741ef8d5d0c8618f49b48d470c9600fc067863f02c234f40988d490cda2b4cab097611a9e0ea4613416182c2000c06980c728a23564248815d07be3574321863d26d2351c325803f019e1d64029807f053e3524336841110fe5934286858d0c4646dc054441180d2019c462868e82c3031ca2886bf0d8e188c2b6413180aa240cab09760818f031c097c54f2dc9031e0ae812f0322064c0018051286e1d9436395550bbe031c01f808b240203ec18283df0c8618f49b4863f02c214e472481310822357c6ba8d631aca35c4325866d0b6e3402098cd951ce20714098441180ca01a4001863d0b4e048c3f887f5110621f42088ced0bde12da208c0030946377ca60976c82c30574028803f011648040b091e4825f014401f808b2402057418283df0c8618f49b480590eb21d9c09784b123ca23c42a896e5099e03ec00186c70eca1d9c31f8d79023235f46bf8d8d289a069411684912792154c2f28411105915460ae808b0962479409783df0eb2366c267d45d0bcd12c60ae85510eb21afc18386328823000c01e863d0c7e08b432587c102ae3422097c12f036e06e40e2938d0aa236b2097c15d0116014401f92010eca1d9c0958119060e104407d815d060a014403280cf025e12c41d683a91c3e0aac93244b19be20e946f482ab118510460ae83070346014418286430c7a4da403388030822133c6f6400f801e12c2267c03f019e0eb41d495611c3d10464198ded2a1a376a0bbc831025d04c6095806500d2000c29c85510a9e0ca473081310922200444384ce82bb037c07087650ece10443dc8e0f00a2022c01f920102ba04ac0bb8e130326069408c417781be10443dc80e11c1e05744038051007e022c90080fb00ca000c0bb85a71ace50dc6cf8c390a7215442a78e151c1a17142db8607026130e606f80e11c1e1ee4208938d1872188c70a4c398eb217f42f3d66b015105de06f87b908220384707815d100e05dc2f34807836e07149c685511c29179e0ae812b00a200fc045920101f61d943b388071c2a55542f348078432203c3fd94650b6e514470641778bd2037c20887b901c2383c0ae800309461d9435b821302ee4e348c39207168e17bc59941778256014401f808b24021d943b381771c1207dc2f3c119034638120bbd49f02ee068c6b3417782561d943b3811b2cf90576028803f011648043ac87650ece1d440bb8d81018e51746cf85e71c2a06fc61c94cb0fe21fcc40388110432349c70985c5168e057409a81fd182a10cc7044d278352381261cc051007e022c90081770006169c3148e128007515c0014c2f81fe06ec8ed4b418382538a515c4e30fa927aea8e87ce921b03a4aa943978d220e5ca31484381fe4e6a3f7c6bf0d9218fc32182a1050a46f41db80f724e50c9e02983268fc711cc92e47b981be03646934691809e01346fa46839cd6145469d46278376588caa345f381c2524a2bec2af239915de1c8945e8abb1c74a21416382c2058a264c1412e29131e41987ec87bf18f431f872d23ed0e5e1dd9424865b16442d843299ce239842db8d94818f014c08783288007031c6d280031ade063471a41f3a71e027a063c0c71aae04cc312862328a236fc72b8e5501a606ec27195090a7a1fbc3f288a1101e15dc10b871d029639743ce8e2082671d6435f8e52818f0e5c72c80031ade01449f28da5090607cc6c581331cb618946df8143065a0f7c69880c728d90f7e0018d6f034638d2099c4831cae04cc0f98d8b24fa01440018d6f27ca3694936921883e7120c72b8051000635bc1cb8e590082041c0f992011cb602040458d31018e037405087e311424f041ef44838eb21afc3118e5287ff0ffc2f885ef168d0ffe59b85ed16650e5e0018d6f034e38d21bbc05126090cb60018d6f037207046d280111aad0c9e0839200848b1b1c35b857c83e7041cbaa40198286085a008c05127c9000e00180191c42046c14b82931c1626346ee400383e6006471081490006362c07e82451a620c9c09083ff00210c9e00c8e210c7a190c1b783731bba38d41768264848b000c6c580fd009607cc72b80191c42052408d80390c7a190c06e801102420dbc1b98ddd131a517c1328e0b1cba51f4166872108ea0cb2008c04b1cae00647108149007218fc32087f50faa138c934400383e6395c00c8e21029200e40298e63064e1fd400180111aae01243e78d45048a37741b982d70242) (ReplayFast.packedGroup 6 0x110c0bc44b7895e17c41e944b18ef6198224dc77d07ea1e7a1e9d3091a9646121e7c76f25e90dde21e841f09110c4e02584c8861b0dc42d842d7879e06ce18183d082bb0b149a6836305061e4cab488fe811718d4703407b8dc64a6203cc1d5039a3f02039cf1d03a23b8a021c5132a2900fe80f935f1f6d006e03c807b00361e248d296ef007e28644a1804115123f244f48043152a41bc4b782b514da2a0c92b8a62808700fc8d2807b00f21eec50c40418e1e1ffa01fc70f0ffe5bbc01f804300810116a1a85cc80873f2499180450ee2010c56289c913ea41bc25e8aa312ee4db455d40438ee21e2438787b308623f24991804514da010c4998a0113ca41bc25e82d712bd010e2f68043126258ec4a340438bda1dc40974041807e1e2438787b308623f24b7791a51272289451989df20de054c2f6840512d100fe7e493232dde46943b887bb127228944db89df2332287a00ec73b1175006e54d8073135e1de4020803f01160b3400d8adb0c6a090c00e8acb0bee010c0d9964b04522acc51c842f0b224d344eb878727f5010e121814d02e2281c1aa82b52dc621ba00ec08b04861b943bc85ed0f5624447119335262e296c33f803f003a01142fd90c90a6e0c4c2bd870b0f16136433b401b935e022c37282cd0ef2006c0218045097a1dec9b3866115da1bbc34b8a5b15ca17c431b87bb0df21eac51c8911121e242445b822902ba2b2c27895cb2db205344568a0682bb010401f85f7035a2acc0b8965906aa281a045d31115da261404587bb1471022e215815c80e74a5451c928513ae2a6c3b887bb01162bb456d931100e61b743758a5b0be21eac4849197251a4a4c50342f1932e42d216bc6dd0dca25e2109c6e5254107ce04180d103e60c02045c045097a3d3a02ec5fd2172017403f808b1535031e3ba922a8117017403f803f008a17f485c80c70116296ca0e82d72d7a2b2a045c05d00fe031c2fe90b914b6017403f821305e200742fe90b9011655c426c82d70d4a499c186831395da1a04572430d8082011453d8ae5159613347c991510bea169c8b1408bab92022a178c5fd21722aca159d2892669084e02e807f018e17f485c8a5b0dde084a063c08b00ba01fc00e85fd018e0acc178850325a24e92178c5fd21722acc00e84d92ae214342fe90b914f62b942f884cd05e2163457685710bee456a178c6e91aa2198a159c5fd21720acc56582d7956617fc53d42b38bfa4b4400e93a50d76084e3bd8662818f022c02e807f0bfa42e4109801d09ba010401f8ab315ca2b6c0638acb044617dc0b381ac818f1dd436f84af0bfa17ac27885ff14f6032c2b2857f0ade031c576421388b600742fe90b90a4e1c2c8b782832ae2155c0659569243a0c5c15982bb058a1cb41a796b312c205341a887690c52177c56595f9140d022e2fe90b912ba017403f85fd2172022c53d8605156505ce1aa87790be21b8c0b9408b8116230c02e807f027217dc2fe90b90a06177c3b4875b042615fc57687bb1472110ca9242138e2200742b184dd0a4e1e748494211895e46120bcc3f1091505ce920840282bb0cc4af4412fac6e45dc484932e8117017403f85fd217225645658601156501762fe90b900a2015c02e8a7f02f2140c02f8acd08b625743008ab680bb17f485c805100a601744ae845b0446083202fc05500a21b3c361832080bb181455b4059aa2a14f46e24007800e016474a400781160b347fa812f073e012477a804d1faa0c447fe83051fbe001c02e82cf1f96508c1b7838507223fa47b1846727a1016604582cd1fea012477a804d1faa0c447fe83051fbe057402c805f00ba4dfc0d4819d034614ac8098fc11ec640142d3846d2991022e7fa815d00923bd41088e9501ca022c1788173016508460268fd500923bd41888ffd060a3f7c23780491dea01347ea83051fbe001402e884082e701347ea80491dea0c147ef815d0d7a1ad46cc8d9707a61bcc375900f0e4625fa097cff5025e05741788e95059a012477a804d1faa0c447fe83051fbe001402e842d0856210423394ed1fd104be0268fd502e646a47e580491dea0c447fe83051fbe0574003805904220b3c74a8ff526fe14ac09781a9033a068c8028faf20263f047b181bd2a9908460248ef5009a3f54188815d0d6a1edc4c34173809a3f540248ef5060a3f7c0ae86bb201236646cb8675202e05ccab986eb0dd245b49bf8fcb1d2a0b3c4bd864b266640120b9d009009a3f5433a901700923bd41888847060a3f7c38f8aee82bb012477a804d1faa40246cc8d97061a0c4c2af86d109364022099c17306d65672098d39505ad04be0c88ff4818f1a0444840c5802203140638d7b033a361a08ccbdd0bda2f6a063c0c5018e00440cb81a31b75031e06280c7030a06440088dba818f0314008800309461d943b3863d0c860464063812f1a86367406b80d503de370c6da936907be519c09881a91b7504c606780c5007e04c40088d61000618f46e485a7151e4e74ab0864c825f1d943b38119018a067c09980d70c5e04ba099c0c7033a3552097c7650d8e179400184a30d6e14b47338da7039a088c1ff40c7807e190c3208376818b031406d80d10022000c25186c70d6e18fc063862f28a218a43118d7b1a8636d46e08dc91b9a0f7c18285b70a2e374429a8cbe818f037400887590d7e)))) (q (q (ReplayFast.packedGroup 6 0x30e454c8ab10ee216442d787831152236c338866f04d213143888bdb01865b24aa74d8da3b204a2571d1a515b22b8c5754d8b8af6182496485f5282e06148964c6f8b264abc9514ae38d3e5a92168c2d118de1b7c6be88d311561dbc5714c6fa34a1dbc36f8d7d11a622ac6378a989a9700dc01e84f10bde1472637c03d007217c41964ae3950217c463748d58bda2b3a168d1a505a2296241ec6dd1afa231c4878a9b0bda290a168d1a50dba35f446a883d006e00ec974822913060b4416a8323056a0ddc50249ad935a4b1c5024adf807600e4b4f4acf8b26587a55fc37923f20b523a5c8a7109a587c3a58378945f352c6be492992522b7c3dd8a2f234a2b8a548c037007a577a494c9291b162b8c38087ff157e17b4548492992521b746c68ace9b17362c4888e231afa2b3c4948d8d8cbe2b8a6c5c7ab0ee22a426c0c6e90d3e37da6bfc7710bda164cb0f88a9111e00dc01e86e3269135f601d803d0ede194244ac3a926c9150e3c184cd0dfa17fc2798595112a150a3f7d15b0a263b2a00dc01b0fdd058e00d8162864f006c1934d79803649922d2c01b0b4935be00d95329acf006cbb44d65803654aa33dc01b0cf5358e00d973c82eb006c0ba4d5d80364af232fc01b0cbd2fee00d8bfa8e73006c39c4d5780365892128c01b04a1354600d924e90b3006c42c44b9803612e26a7c01b2829353600d92049a93006caff4d478036562269ec01b2d1d34ee00d953a9a73006cb154d338036563a698c01b22e934be00d95a09a4f006cae04d258036582a691c01b2af9347e00d95829a3b006cac64d1b8036564268cc01b2ad9342600d8dbc8583006c1604d01803653620bec01b02f932fe00d95609873006ca674c2f80364ada613c01b28612ff600d95408bab006c2ea4bdd8036501a5edc01b17f927e600d89f88683006c1a0498b8036262a3a7c01b0e9d23be00d88ee962b006c9304aed803645ca1a5c01b06952b9600d921095b7006c8de4ad1803646d2019c01b006501fe00d807e9597006c8ce455f9596157c88285132201157e28b855e95973ad475985111d612b162a38b949577144c7494ab38c4a0e6a4e7caa9025a273a551c0990a152a6e3b78f7087d708cc172936928464c341f586e929212a5600d9246951f148ca618259098525ee027897a8033036400c43b580760ed24afc77112bd2a263b996a895071dc495a422d809a08b253dc7712df5298e37095748fd715c43f54a5b8f4a4b5a159c2b5056528e63b997588abb15bc2ae45478dfa151a4bfc601246121060a0897e8a0b03ac42040c98a0a03220aec44f02b911663c4845889f7190427d430181a20c02519c5f72e3128ae3be92de944b1df49664a1f8efa52c250cc77d27d1281e3be93ee872b1df41ca40078096001a500c347083a55e20f1c60503c51f1e3ba9608845b08b43e349f58dd65be24f5c77122ed27a63c9959693cb515c8df49df8eee4a3a4ebc77728d1272636d93fc936f10b4aed49af885a506a4cbc6c72abd1b6636c9530930f006c156874e930b531c6f7884292ff03f409046578cae19d4522497b81c228aa4bcc47108d641ea4bbc33127ed0f5608983d492df144c74c496983763bca4b0c6b50d76159a4acc70524520cf435e8e3a928f071c0ec8fbc9287169c07e8141279524e675390af0a264282499ce8f0a2a4002498c1c703863bd2481c57b24761594aad93ba91ff245c9fc9170848b000c25185fb048923c600d870523521e2c34c943b284645b43be8bfa8ac315842ac86d091a3080409c43998efa0e62465c01b29112246a1493b3092a53447ba86a10dde23a4a8c4887806e27aa430c0d3185d189e06986268923124427084b4908f0a9c1c5940f2785210e0e482169083153c066483182521df49e1879d0f2e544c24c837e900f0fcc9c1421d829611dc10e480389ce13ac8a84801807200dc74247f787da1df41b191d5276e2c54aca964e8fd713bc37d85428e2f528447d450f86624ca418b91e12a89004e67a82430eee1b8431a8355056a004c99a82b311a24a3c3f588cb11aa052414b9197107a101cb0a82d527421fd442287e129de143c38b832a80270ad41aa8cf504861ddc3708a9d10024c24401975906f21fdc14d8149080e21ac711883b230a585416a84e90025200e3708a9d10024c2433f82b50486213c711883b230a0b4c16a83230e3e145c67c96b919751fde3708a9d056a0d54121877715325d641bc829b029203fc09187f50fee2184401886b1c4620ec8c296152a1d200e00d83d7153e4fac218846b19220f9c1cf959904422ff42454801856a0d5412187770dc2244448789091c4620ec4269197230a0b4cb0a975906f2101c27482970292210a3f5c777056a0acc94784671aed16ce01d935681930b1c064809a8b5716cc39f85aa8f730b1418c47b7916e465c8cf473b803655f460d472d803601fcab082ad0f3d19de00d80f72a8255843cf466d8e165714a1195b68cc71ba434f95568c9b006c029807e8c670e94a454607a28a3b04289913e8be71dc42f6926f2b69179e1b990588b8b16542e845b1a7d6090c8e0401380264e6a2b5c7772635158e381857f0c1250022afc51521fd143e37188cb11aa231c3e6883d121e0b5428793088aaf1bfc91f4551883e4cda267c353011513262f687710dc649bc48b4179867a) (ReplayFast.packedGroup 6 0x3e7a511cbdb2d9928762c8878725e523de26688f7115e47b240fc029103d285e11d8284825704ac2e381b903823c1a509d09f0a2e3a924c1ca4513061372506c35506b22f124ffcbc106b22f1a4f9c0e900fd27b632c93f493bb014c02a83ca903f009c1b642a380aa0a8c03f432d8b22207c19649c7846e09922d8c3550b6123ae3ba877917e10fa614d814b11d60fa24dac9b50e461c7c82a49b5a06e1c7481d49ad8e3e441a009cbe71756004c62c49a38872303a4cec6bd0d6a2fca19bd42304ce0cdc18c49918dc24a2a4c1c02f00620db24becfaf03823c22349c64b09d21a4a4bacbc906a62fda4b6cbff06a62f324b5c30f13de1b421c9d73307290916122839292cf430488883731f15258e2fb817115da10624b0c8bf1175007600e8bba927b08ac33d862f0e71007691c8baf127a48e4b77860f003924f63058bb48fc71df41f6879e8ba70a5c3f1401d97422c04387859509e6180c3c49577241e4c8c2188b7d16e2054c1ac812d0f0e174c00e95ec926f0d542004925a7e622f2491c43706a6165409688f710aa4d02490c6812669247e7c78373218d23663048d32835710ac0d548d58b060cfc06189610e69022e1aa808a8d2b1a54b494135850604d2469c8d3191a17bc63b48d38bda17c463c48cd893212fa455c5e5021a04a2454c2ab054e0bca449c0ff2eb9222e29184ba90b3105c9e9876706d62162429c637099a224a29fc055046634721c4c63d0ef61daa0bbc6f12aad00361ad839480170a2c1c487e9016a002c0068176817714fc05d483d81a2588c18042c784124dec10341358e12558c26b80cb08b60c8416382c31a9200cc09a93448f530a941ca477f8f161a5c3bd879e8e7f1df43cf469b8bda13cc2f994850d5655922d7c08f016509ee13d869b1c491086210957f057e0d743bf86f104ba062c17d45ab8d3e1cba168c2d10b5e16ac39f8a0d142e1dc446a88a3116e2874b288a132ade26b44b3473f8b5635fc50b45ab92521eec2d587a90cfe214c39f888b18ca22a446689a7107922a627988ab150200ec3b885ed0b262b3c45488a31c4622dc32785cb15b217f41cd48cd94c226b44b648ab807623ec46c88b9119a59443278a8c911729644d387892e0e28fc52485471279214e3dd85ab10a51ea63dd85ab0f52214e56a86dd0ede35f446988ab11aa2a4a3d4c7bb0b565bd43d4483d953226b44c147a98e7e20f452845ab8e7e1ea42d585850cc61a7c429922d125516ae01e803915262ab42f689ad0b5625f4451956f116e594453948538bf61614b5c9275054a4eec428c0af00fd1ea65218a55124226b4331869f12d61be412c807e8e7f1eec3718d4b111a231c6be888f1222222c45b8d7f09e217bc3d5873f0b9617f43d4892315251ea63d48a7915b2360457547a9934e1e248db8a728e9703c42c64717854e0fea2d7c2d1125216bc38b8c2312520b442d787170e9624a401e80390f52243c45385aa8f531ea43b88a9b26761eac3dd86e310a217dc6cc84fd1b3e258a428c92513462ae44ba82c114991ea63b88637007a00e41fe88510f06164419688a3114e206c487835115364cec3d587bb0dc61ea45178a4c90a31dc4428890f114e587c2c78aa12a6e2672428c7710f561eec3718aa102e23664af28ab08e971dc401d803d00721d2c42883788e971dc43a5890f0f561b8c3dd930906a20d541a9891f10a627b23a5c03b00721d2a48fc7710c6e00ec01e80390f06164419693fb1146229c40d890f06a24c243d587bb0dc6214c4f989ff163a2812429c7a9138e2b0c4798ac88f5336640b896812bca260a38bca1714461dc438b899110a627745198a1315221ea450648538ee200f401c8adf10a3214445585aa8e2f247c6ab89dd143a1dc431b803b007a00e43c18591065a22a445188a71c46206c487835106b2498c4da896707da49ecb6d8a288b5f24a431b8717142e288c3b885f1141a28743c185910f52277442985af1321214e56f835510a516be50e87710f52277453488692bf624dc48f803d000616bc4da9243189a259a2d7c77d143a16443d18929007a000c01c878d06b60fb43b5879f0b3e19fc2d7813911520f4446d82a311f6471c6c58a1294d316443b8803d007236923d4c1712bca28da38bc92915ca2a1c3b885f1149a249401d803d0f761ea45618ac90b0a269c32f922d154229a455c867f0e2e1942572cd971b3636b43dd8ae49b5b1e9c6cfc7bb1b3e1614b328b1d15322ac44c18591056a1b9401b803b007a00e416a88391b4b229c2d74d9f80822baa6cdca050f1231743dd89fe92c71b5c37289ff2442258a6cbc7bb1b2e2b966cc85f115c9366652c8b1d14a9365e0b8803d000613f4af28c5515d5308e54387bb15cb2a4c58e8a9895231b8c5488ae3a3fe1eaa491c9230dc62a4444688c71afa2a3432f8a98945f25d455c89a325c227ca4eac6dd145e2a6a4d6c7710bda2b3c611933a8e1b1c348c3973b2c352296374869f2be51be62c583490e6d19c61b58ae48cdf1e24305921485a30b44494866f234a2b64558877b0cb6275433887850c6e2a642c88771007a00e440d88a30b5d19be571866f234a2b62337c67f125246943378a7915321dc401e80390df2236445285af0b222ac237cc8fb156119be8d2866f125119c61a98359135919be49586a10cfe1be401e803900fe)) (q (ReplayFast.packedGroup 6 0x2340594efba8ae3b4227fc537005613fc96d4a8d9aca176c5464ef5a3b20e0c130876b1dc300c42d04edd9e8614f48994edb85460c4407c4ed9a352285c1cc4ed78096401a768c6b70d8e14b229ac6b70d8e14d2765c1070275002e1d4800a951b05bc2ec8a8d0ed531960258c649d8b25ec74d95009d8307147ab4ebb95aa362c3e94b5982563eb216cc2e905b11a1e343868916b13ade15689f29d673efc84c81cf204d159ea2885669c1338248464eb18666365a17dc6b70d920bea756d33f275247741e842db85b60bac3684e2d9c5a4462755c6b70d920be2712c6bb25c9371635a969485df371471242dd85ba0bba688c6350c6e3442752c2ad2b4908d611a82649cab34a458b4c9d9186005c0c04c998e1e0c6a1c6ce55071a0e22649c6bb2c65321e86191390c9644aa2a1cc9d1926321c2a18c989d3f00e40a392329d3713a4272914c9d330dcc88f4e95835a0b9c0d745e79eda179c8364e9382965392744c04f009a01247924e71805239c273dc039007a00dc7444e53a8564ea47294ded9bda39ea747d15f09c24552746c1c303823d12743c14302963faa632c04f18c93a160dc90489cff138c2738ffe9c4b38947ad81451edd39f6731814302963f5c3908fea9bdb037c6f64e7b9bda038c06d8ea4962700e401d80371d0d0efe01595e0847708ec1df836c9617421c1d4906a960f519c6d8801c9007138c40142b3960e2c4c5858af316221a04159480ba14e3ddc84f8fbd101642ba1d2c3a522363fe41d490de874b0e947f283a31fa50e961d283ad21b52ae61d283ad20c500fe55c803e9ce300b40c04e6b8d7a5c8a731c14302963f925e3c087178d3976320929691c706444714e5b81c2012c0a1950b29fd38ee78081c11f4d38d60e48ee09c1338d488949479de2251c7fc45018aca140426e497b81c2085c40988150fa625ec4014dbd807a038471d4d8b80963822556c0df1b792a060708a80807f00fc5568ef903b23e6a5becd8b1b79238e5be88e29cb306e40e181c5209d37160a38dc49b17038c6c54019838a006272bd42b006208cca8c4e4d9d221c8474b4e179c9a385a72ac9c704ca394e321876a9c9b139c27591029c77139c92e4ba185260dcc5d04e3588e643ca716cebb21f138ae40f81809c5303f428b880a9c13013c0268fd09b2f015414f807e96fb41ec1b9905a86430b9cb8e842f0e1e0a7c1628457064110262ca840895bf41cc81b81b91fb52b3e74e81b91d1921f67ec85131fb5025e04b818090033db47b381bb1db51ed67048d96824b024c0fb8180801f37944008adf001e3d6c7bb8f6f1ee63dac0a283a909ce0a343da400f9c4a04943fa87e1001e419c7de9081051a2df23f0cfb920fe419407e83a9051a4f42007c87d0fc2139ca85800f159d38960a4814702823eca710c4e70969381e7038f8293e701444f9400f8a26003ca784e1f802e02ca70dc05500fd385e88484e921fd3856752871d1d55382ea9a870f125d382670481bb03723b52704cf5b039a3b6255ccaad1572071c0e18ee087cb0ea41f24e07a1d63f6c44a90d69beb1c747f04df39e5a1c747994df19d6e1c747594ded9bda03640708eb29bdb3a7406e90729bd31d743cf4b8d971a3c340688e9c9bcb37946f68de89ba7374c78c4ded81ba035c73d4de99d4a034478c4de581b203840698e7e9bbf15ecb6a4ddd9e321c7478f47e38f1a1f8a6e9c947212d37460e081c51e61373e7bb871d1ef937160a581431ebd36fe02880e500fd36f69bb93731e5936ce839871d20f136b67c3871d1f0536967868fb103b641da5c6c0d901a639f251ec7bb14792e2e3c392e29713089c03f4b8597162e245c6854717091b2e35c86cb0a65367e7bb8f6103823b726cdc0c301f1366638596348ca7194c37a4d979dae3d940e08f589b17035478c4b7d87522df26bfc6f50b5d35f67828d7983823eaa47ec1f911f9355e35e83189a970b3c0524c6580923bba626c0d501b639ea611c1c90382405a5fdc1c903823d8a5f9c1c11d292f1ea4e80b69783043c09d4bbb8f6207ec0c08093012f025c18d4bb58e463b425d7c7231f2d2e860a493cd02492df60a493cf02492dc6378877b231d2c0628894b6878f0f1c09d4aeb8efa0e0c3b54ae585ca577256fc04d00923c2a56ccad921da0a4485f4ad985260a5c85d4ad595aa2b6414c828b21b92b6656a90d5051e43c256ac28d05360a5c86c4acf9d360a3474f4491a7721242564c14b2eb519c621e92c114b650843384ac386aa0accb4e89de95733e9480f81c11dfd2ab655681d3037a073c7714aad807e06ec0dc8eea80f301cc03c81b9037e3bd2039caad00f201ca556cef91f36076c8144aa188ee11e47c04a938a2a144c7a547ef8ade2a4c3f7914e952714542888ec495231ad435e831a951b128468043138b4e0c4a543c6fd27e12a060698f3c94e70fd4243492d8b2a24b41a24a698ef62fea530c0f5119529562ca86010b99294615d863d0de21b42526c5ed2632479c99d4a498d9e1b143059708948701446bc489b8f2e1e6c1c788cd0ed5000628884e701ba15d444e889b10f6351400094d6947f138ca6f42df85be08d412f45678d8e1afc2b348678a7a54149eb84d090170504a5a43b181d6014446541e18b2a054c433880b10aa0ec40f04079837601e2517c591267128a677d90190382) (q (ReplayFast.packedGroup 6 0x12640d18a0f0d0f1b5c6a04499a3b214dc0d883810ed612642d0445385a21e8477d95950a1a221c6d98453034602bc38c873f091a1c6c3438e2d164e17b4595473f8f36541c1bf8d8d0b420fdc012807e8e371e7c73e877d2a0204a414388c28e331dec377955723b24f0c3cf44539b6626d40d886271afa51b46c6879b1cf905668d28158871b0e34a89415982161e24309861d0c4618943d08159027204f4089802f02220e2425f8ed1140e114a0acc10b0c4a187462687890e2602c40d781592e3a2b3c46b82ad0e7d056630e86250bfa182c30786130c46313408580af271a179c4b48fc913fa0dbc0ac879d05461c64703871b0882350238cc7190e4635045508bae82b325a44da8db302b2329ca138e0e9a832c9c5958a83164905664b48df3136a36cc6d680ff010e509c0a3836f042e27f440783fd02b1313630e862503592a8623b8aa1284e40ca5d7cfb120da418444a8f6c96fb1dc4b7e4453ab2a04f422989fc83df07bc6a04ad581be31324fec9fd035d2ab637982f893fb06b4058842e92d32ab45be410ba34a042a175c96905d606ec6bc42eb9e0a06e477841a79de23cdc1d48f268217042c309860b0c1e1894311861d035e06c4aca938d034e2ebc16dc3ff2269069e389860b0c1e1894085861d036217f43098623035e565404e938d034e36bc07787890f421c746f8803f15aa1ebc17580770e5a1df43bd81291afe27f416d4df18e3a0ffc89e4daf8f421e7415696450e1e0bae077807f1c3e005c01282bb05d6581a0d3c1a70bce1e741ff82d7155a36bc8829053201a382438d926d164e2cac591859123d536be39190f49b4f3c7c81581cd1f85362e3cf91d906fd329e39194271b59110623c8440976b112c1a74baf9fe23cf40e690428e5b03bc39645c79b6626d40dc85c715bf1c8c6fa45c79b662b7c38f85c695ab07bc6d74acfa6aa10ba313cdf10e3e2ed22acc71f2021123e2ac830a85af189c85741a7910e36cc1ff8e890e463d42086cdad0e3e2eba085c2d70e261e240d3810b0c265654312860b0bfa123c214842d1afa3a94086812b0f76234a086c87d0f76043243ec7bb1645123e16b87130f421e240d3810b0c1e182c09489fd045a1ebc23e920f26460bfc217889905d25914368432182863652116c70f2aed043659384c91655042e31182d70c2656542fe87a10c16183c312822d0346042c0948429072204341ff8adf064211e446943218882234a086cecd220a42bc8069053219e0b3ca37410b804e0434085848f07fe2b7c190871f019a01f47ac93e10b8e36ca247c8871cce4f82116c7a10f1256540d18da715721c4c56a836f0efa10a4216812707220e0421183871afa1b5c33f8e3b1ea608b4247876b235e515417b887d18f24e2c2f68f32891f3d4c55c85a1093a1c3c3d98acf062219f4247887d194e0c944694ca78bda2e5243eccb3194e32c42a38cb6891f21f40a1814b1fad08b63d087130c4e08b43b5945511a508b638985a10056123c24e80cd00fa1c3c3d98311260619143918fb120323a7482c9061020602141164ad59bda56543c487a1025200bc0168027021a042c26c83890dae38ec7a980cd00fa483c85e93230e1e3d64131842f07f61ecc9f082cd062226d44018db31b162b540dc8e7d120e393443e4e3b9cfe2cc45418b369b4f12ec26192c5005e0e241c081289afb1df41c3879e95731c8c2af4887910e3d3a313c72320e9175e2eb8e3b037606e477645e794523d4c19044419b6641cc3ce847521010e966d9879d27ea1c8c2f343219e1a3d2c6be42d78c3a188c312860f0c16184c3c487130c4e0c8c74a81ad26fe03bc46b95dd1c3e365c015801f004e0a1c15682a52986136439681392be23dfc63287550efa1dec17782d7064211f4220803f05660ffc1d2897b1f7e2ae484c48019bca3a9cb8890a92142427428980588c4f187431186250c1e182c30987890f4206b49c68627027204f4089802f02220e2426c8ee510023a249f18d5b1b8606ec6d34e899b6626d40dd8f2c9003188c31287a11e161ebc1e187231e563a243898801028e3d449f19303000651541438dbc9ea326d40dd8df29e5736cc9f187231b693c2e3d095770d7e4f8c6d989b5037606f47954ee58f420ffc7728f4f1cce4f8a772c7a10e46384c9f38f568c4f06b49c686271dca0ffc8579053201a5c847a846279ea639fc78587231f0a3cbc83a9039028e189a785c5f10bda2cda73fcb3d0ae22cca567cb590e463c2c85748878e463d5a2e3c5c7136921f66c5887d206640d48168477052636f243ecd8b1bda06e45678e7f1f9a3f5c43e828d110d0dee3b5879f06f6264a7acc7130c7e18f4352855c9dcb25a47728d7c9ea71c8c5144f2d9e5a1c7c7a94ee59e963b92795c7231e553d5e38e910c9e9f441438f91669d33433c74c8f949e9706ec0dc87231de13c363918968945328a4772cf0d037606e47724f0d9e1a07347d84f1981d21cb25accfdd2b7240e24b4cfbd1e32073481245c783724042095cb59025625a42e34e0f8e3e3e5a2aed4430aba1c7c7074f4588e211dc8744db3a36636ca7a1d0570372404a799cc01170630cc798c7712d593c967df81d91e353c2e82981b920193b0684b8fbd039e409216fc6ef0cba588416f95cc9847308c7608ef68017051400540978636025c36493ac9e03) (ReplayFast.packedGroup 6 0xb5e56a8b8c856718ac31793ba801f003c91c423b89e217ca085c5f7193902966e895d11fbd025e85485411e35003e085800f0316025c085800f031e042409487890c16184c311853709fe3bec8e88a250301025e085800f0316042c007809702123f2430588fc812f183c11687af0ffe0294321800f021604240948789031a025c31e876704760fb41fa879d28ae08b40fd8183031e52cc3118fc90566356c6e18d9103820b6a159c2f70e3a0bc43418e7284771df41c9879e814b042c11681fb001e04243c487a1014a0dfc7e48452814b003c08581830f421e2411681fb0c46182c04b87af021204a43be818d031e52cc389879f0cfe02941ca800d0ed20d741598181077e194c37a808109b21a5c11d913507fe0c4c1748a12847731946f2860b03f610c40a6823b062615cc2b882d708ca0e94adf85150a223abc5648eb8874b20041c1c5150a223a8a16bc60b08623a8416b88d3170a320c2028c3486274694178423b87fe200417b84650432203c3f2823b0fde53145498e80847708ec24e42f787fe3afc43e423b87fe39fc2028b18814b07ec3be810907060aa43b58ef5093e114c32a840e812f003c085818d0e26025c17d8eab1bfa591204bc2cd021608b40fd800f021204a41b7818d03061e843c4818f29661c4c305862304761e741bf93c3106226dc8e78303012e0b6c174908c812f3794401871d05ee025c1d281c10626029480a43a59dee3ca4791814307690c4e0e08e9700b2402a04bc71d1006379470a80971bba42b4052805885ef0ffc85a90d322b2405487282891cb508ee3d0878903f6182c3d7810902521df40c6879f1f9224bc22983bf0de21dac26c823b05e63ac433e91f685e31eec38c42e99e7a07047f842b38ed61034497423b87060aa49d441a7a6460a12090c5591fb5025e85a871d215d003e08594b30bfa1e843c4860b0c1e184c31286230c3a003c046938d1f920efc0c0819109b200b407d8117022a31941c484bf034e0bbc50c80970a1a3bec05795d327c2327413282871efe048411d846505d108ee0468181005a064450c8265193a0a1c9c682b31b2e08ec16b868682433dfc1778c65032242946e788e3101604843fa87d501ae3c4211dcf7f05de31940c8823b05d32a0492e88031d3644e211dcdcf11c608ec5e885a70fc10aceb378a0f05d1025e3d08789011a06040d380210322025c24683411a4d069e010879d0f360aca04bc7a10f1202340c08115022e4e3438981a70f324f846d786bf05ee025a0d3c191034e03bc693832f19390ba616c8c870a850b6638e872321f10b5e23b8f348477238c1788bd4834f221c50788d2801f187431186130c161e2408587a1001e1e6c7e481a71df613fc98a41a78c1e042c3058fc9001e1e6c3ce86230f121e84116823b121a069a11dc10b0c4a188c30e800f0f3a1e6c7e4860b0c2606d41df84bb045a1e243d7847b04764c8c3d0871305ae10b437a8e0b0f760b6216ec3131af50b664698e730e3a399a16bc99311320a8404b423b8cc22dc41c2842e814b144428a871d1d91003e38786250c3a06d48d2810b0c1e182c309957708160efc30e8623001e1dec25f8537154639ec26c87990efa1d4431294b305de1e8421782cd04760b642208ded1b66189c05287df05ae3aec02a831118ca03e4483828700fd0b5e23c8e16847710bc29b82bb0da20ba44698886801f187431281b50f121e7cabb8625021652cc177861d0c46184c307860b0f421c4c20583bf09b20b74589823b0c7a1d9c001945728c60314ba8964505ee50f4a238d6726060e649298287088e0b5c6e18d61074a169c0074447800649746de84e11cbd08eeabb810b08161e243cf86130c161e849d6845327c208ec22384988477184c085860b2aee102c1df86230c3a1e243d093ad030213fc25d879f08a64f84092892f0da6183c26c867f0c4a52cc0a685fd0476157c18193230cfa207c1b787bb1bca0bbc6a08b850e321c6c10f88110fe6234c39f8571190a2934641473f9b3e2104806471b801e1c6c5268c848e3715c44a590af0b4e427a38ccc7711a63cca2afc10b0c16188c3129577024a1e2407c82a31775127657b8b9717222b145c9423b8f421e243cf810b0c2655dc20593ad08a64f843058125125e1af421682e904763262220cab90882157a16ec99705523274ba8892f05ba19548b69302890f06442434499885238aa229c5d92bd50ace9d6872d0ab9069e092855d2759056621581b4821717f4085860b0c1e184c31286230c3a056411687ad0f423bec0d3938d05661e6424c8d8c85673bec38c871a834f114c16884df0f423becaca8713034e179c15985e705d631943d08efb0a1a1c4c38c871b034602c4057873f176a1e7c1438a1f100612740708b0b0e3a01c44508edd0ae9127638e8da688a71e8477d870708a61e6434e8d8d00fe02bc24c44538f4259bc26c802f093a04a43be8d8a834f1e8477d871309be114c0d382b38f320ab46c6849901de02c45da41a78646565463282d10f423bec38987190e3603bc0d180b11b2e1cfc5da879f050e1d543be8a1f07a239ac20b82b315422c2c4bd8acf01a6069a585ce870e3a398a567c97b2a023b1474746878f761a1a550d08d0e3a2c2c7e1471b8a6e06c425f8d7d295d114eaca84df18ca1e8477d896908a61e743cc8d8d18e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2e37486eb09810f1623183c52d8506ee58581bb1e1e07347d941bb837606e477342eb8256175c28882ea929f27544a74561861e158216cc2d922721c7c8794df1aa860caa6f7c455058a49626eec6bd250d1486381915d0e6908e611c9668892f148424b42599bba052c12c4ddda10605247bc489da8463c6c8348fbf2106002c83a47218e4215e22bac2cf048d00262ba95bb113a01340258009104a3f147ae93df1f9d37461c784169b9f22dc1a24dcb92f242226e2c787261536f615a960292c325848fa47478e8e35da6d7cc89099a328a2d5c6e90b5536b63318d0a991712f400e4ac38b2a164c645479388e241da3a4d6b317825a5a26bc787099d0a063c9965b299a135c140417b8c1a05ea3a3c43115851d0e22d96108d5f1e2c34b92ba8d3b1cf4357427f858609fa10ec80f0439109e1ad8398841b4eec29b891d2475082e1068bc1041509e613c869d2b850d062138341081d04d63c98d9902691abe3a387430e921abc2e841e7895e1c14376833528761cd433f856f03cd369e5e7912e96e31a5c5b892be9b4b1eec64b4d518f7630f212ec25d1b952f463b8877317a1165e31c85971c01315638495c28b4b169422a8c5500be35426cfc4f323e20d126a7c77300f5083e8858ed3059e43420bdc17b041e353a360c33d23e623ec134867f0a621b0240ec59110392dc64ca8b70882710fc2094d8b8f0e0d647004d578e0a0cd4acd491f923e445a349c1470d2526966ab909086f711d44d243698fc61e7c1fb837a85930b241b4823c9907082c641820c8a03140490e400b81aa002a2b6c6bf28a215b2361c6bb0d861cba6bfc7530eb61e7a6bcd4db2dbd327e80e81d11f6932166428c9f2135355e88b847321ed352e572901f03ba3e6a2eac5d50bc935068418f7906e64172229c11708a5329e6538ec09a7b014c4c5813c9a772b6ca8c4c85993e3212697d0572026073c39f41b3a8161e340d94c358f1a30d2692c5050056540a4e0c9c1025a2a1268fcd1f037a4ef268fd04f038e3c2264fcc9f1cb23ebc0e58fa495cb07440eb8fb685cb2b9417280292ab9329e65381bd03723fe2653d04b03863eaa64fc1bd03723ff25cbc1bb172d32760dd81b91dd1323e125823c97e72fec76f4a519d522fcc741497d9e923ff40e0909a86631e9421e8331258212141798e251b8a29441c743cb860a0f2a4bac97d12e9321e6f7937495ef2bdc7929674990b40a40e78fc099070fc45e04c7f9e423f2c0e0905e842b050c10a4c778e222942632c76d25d62d7a631c3650f1a0e22626c7730ee22f9a61ac77d27d9308e1b283d097cb03c47804bd58ee21dbc3b98be4978f330c0968c0e977709341ca49398dca24e213fc27f06352e1e05680f8958b0b0c5624b83970e00742578b82976b0d54b2a4baf88c62e861ad83ed265a1e34b504693852a1a4a5cbc0d3178d2e4e78e81d91f812e363769212970b10fc1044b398006145c2888d3496631c04acd4b19a02658f482b4b1389ca13a48a74b0b9f423bf40e0901a95bf2b7c7594af795ee070c0e08f4695ef3fec0e38ef295bf2b7c0e181b920992b7e7d681bd1ff52b5627184e7229d2b3e567907501b63a9a567c0df01b23ad2562c27306352af600184e909c2399255ccc8f193e12bc63f4aa38a260162550c30914861cd201ac03521352a061219384947f014402b856485030a040194a2586720cfc03f4a1f885e284e1a1834900fd2836514847508f22af24cfc99f21de11dc83b49b78d761b0c39a412f8ee217b421a812e935b1a7c4de45898dd61a7c33d8589015e5bda4cbc4331849264e1fb807e930b329467c8c731a1e2d7c66a961917e925f61ac8355178525ee6228b7b18c612dc5e4497789922cc459c896d8dba2a0a4a8d4a90d0d24e636e801c8b631b842d846d18d3e552c33d4095812a0c2a184c0511e310bfe17f83090da11c66aea8719202607047aa492f83aa3c4a0b0c4e302c1219e2718866924f021c478490d8fca0c02483c0791e2e3eec0e6902280f301e478181c11f5101e60dd81b91ddd01ce03c807312fa071471a42f182a60bc2090cadf024123f6b468d3c9087034c42148f181c226121eac76907a920c6a2b883080b3138c02c4251885a0942471d0852bb11ebe2fb87ae91c3037447048d581b6352a03cc14d00f12286506896c8177035c05d487d8e0a235240fc05511e1202e21589768ce71e0c339428985124e4a0f8c1f1124d200e144955882ef1a840bb48018dbe3b0a3f0c44f1a5d1f5622d8d2480b3037402c47af8f46347a39fcffb209a07448a4471b8ff61f7238cc1c503923bca158c31105610e3672e838c8d6b013c76b46878ef61a843cf4683ac1a0a8c18c467d88e60a5c7494661a21e26b48b44655ad3634ea329c4eb0d1d15ce06980df1e5d15662ac91651da6144c8ab455f8946000c18a830f2b990e0e1c189388ab3156476385111d9d156628a851722a514c635a8d5687070e0c50943c784160f1c103432f86660cbc03f449f8296050c7f3449d881a118a12cc1471f1105de12c8176893300e44a8444188823d0c0df81c51f5911068138fbf03a242ca207c3f50919025e04b90b2880b169c5d043b58326081a1d2c0a50e3e308c85b4393a2061c8c8aa431381d6163217bc0eb0c610bc62c9804485d314ec51f42db8c5214c2052c0a51b49) (ReplayFast.packedGroup 6 0x3bc3ce809b08ca0f7493f8dbb00222b441cb8003007a111c32685788137005c077889926461e7435f86b70e5e005c155807f147a07ea02cc6290136005c9c480090f3a01641ee927f1b76004400b847f07e21e7400184a328fa00f43ac863f0c821d4430e84dd06120e5c2238c83070a050c09e8d5e80b302a43ce8017001201640b140a98eb21afc00b80c508fe1ecc05440c5802e00249c482fb00b3005c44c93890c52005c07780588137026c35b800309461b1c16d800309461b1c00b86b72832119444c93890a4a016204dc01708ca2264004879d0136031431481638d6e0aac35f863f0c821cbcad2856709b63552062c2ab2e3a577400f976281374e2415582fb015a064c5688397157a36ec232801108e235b46ed8e491b4638c40a385b3073a2054a7c8d8680b3005c1558ad1072e1e7430e805d1a85005e00b8003094601642418ed080b317ec00bc6bf152e002400b805912361d643a8879f0c7e190426e83970d6e1afc3988003007a18f4542855d03f6359404d8ab90cb60f747658de71b76111c0a18d951b22144456b409b800607bc46840598012005c3ce943d091a026c36387650c7e190426e80590c46177c4698dc90aee384a02cd43d0d7e18f435b863f150a1cd406286a5288e567c1548d650d22234c02c409b80061b2431e86b70c86069417c97331bb6381469682cf1705005e0b187590ea2005c3cf86b70d7e1cc404d80090d8e1b2431181af036a2f943a582f50ada0a9c52141638c52026a00bc00900061d9c31e879d287a12348e4945f002d026e004891b0d7e1adc39a809b0aba06d40fd87590ea21e7c31f86410c6213741cb8163054e3484056807e82c718fc35f86b70e6a15740fd81af02c635940da8003094651f4364864305ea27e49bf807d0ace186c0d38de714da07be56b85111c7d026e35f86b70e6a002400187670c7a1e74a2a848d2392263400bd29f179d002600184a31236005c399800880b337246f08e2714ae2b22004c01700121d643a8805907be19dc6be8aa680b3005c0c687590ea2002418486c905ce1b1c04d832703de246c7e3863f0c821374318805905ba0ffc30980a885bb0c843af40c5800613842738e5e802f002448d800309461d643a880171df614d41ef879f0b0a235a00bc91b0c7e190426e80091a6e1a1400187590d7e1b1c3b286b70ea20b9c0d6869305fa2af4397879f2ef203dc33b862300360aac1fd864d002e230c52585df24fe06040628329036e287c16e8d60943f0314001803d2a0215e60a381431abd0bf6349871300120b9c48d81ad0eb21d44184863f0c82137469b8685000600f43ce83df00b2159c6f28d59143e087c2238811102a01bc6a2889f05fa2ce42bc8d352a2a356a50fc6850ece0e64001863f08ca287c5258a571672291c5208a530b4e13346b84a5788ee389a50fcd6f143d1a4e00487590ea20c2434986c70c4615b48a1469380125914240863d0c7e47dc173891b035a1d643a883090c82137469b86850c6201642b38de50d2624d60fd800f14791a4e6b281630c36003c5808003007a37846b986931ce50b9e3ac875105ce1cb400f95dc8e67068c29a4577800618fc32084dd1cc213840278011007a1e74713814b23be0a5c1cf9233126a06dc6fd813d07523652004c6bf152e002435b86bf0aee1ccc00184a312363b443ac863d0ea21e7c2ae8a5680131adc35f85770e66246c00184a31da200240c68fc70aba23440d18b0196722b5e6648cb88aef2a1448d800309463b44004818d1f8e18fc32084dd007a1afc35b879d0aee50f439a86311b6e567c3488ad711a6068c2458df51af6375422391c495af000c01e8dc91c4e052c22340098d7e2a5c0044385800600f41c24a978c4630b40544a6d800600f46e48d7311a20e16008814724b9002648d86b70c7e190426e800309461d6435f863d0ea21cd4768863100121e7c1c2855d03f63594054861314da55dc23d93711572359c46883ff152e06445838b3908f232b46608cd1099a383254bcd830359295e6ff8ab891a3372423c8e1283f7000c31e8a9714ae12bc56b4009923618c400184a31da21afc35b87350c7a1e7470394472ea25154acf8d65001255dc007844b1571002631f864109ba1a446db8a850006128c768803d05fa234c245842b11a252cc0c881fb05de2ce430d84470a7242746e18db10011234600184a31da200f40d680b3004e234417784471b8635846ce8b011b810bf66e48e271ae6378412c801105fa087a6acc147029635a24c6c6bf0c7a1adc31f898d05521cd4352491b8d7e1d6448d80a89a87000c01e8dcd1cd239d46ba8de300221c743494d379ab20c14348475f800637247338dab1a6e36542899648870b000c25187590eca1d7c31e8751054e0e147294d218006128c35b8643054e4c32542c0111b86038c6da4865831a0e521fdc86507f5292e001863d14962a142578aa880b3000c2518dc31a420e0c6e080591a85355600184a32e9a38fc6968d5500b238e26eac003007a1f3c92e8d451b863674a7b8d209b6f36dc6ea82911bad356602780491ab1381e31e864328be10b4b9943fb884635bc03b83fa90cb1d643b38d6f081621926ffc3dd28e537f615483949b6f37546ff4d83a71a07ba6bdcd831b6e05146bd4d838286052c6c14df5840256526f9c9b72dbd)) (q (ReplayFast.packedGroup 6 0x18049068341a54a25fa17cc77106b246641098bb284c730646078c1d03571dc4ba941a997b65c4c15d8acb170e2f6c21583412e261e5c3cd83f91b7e0bcc17c86b90de21b241318e71035502fe51180bf159505e63c496ea80f701ec34c8629144a1cda03dca250c3a18a403d81790e6e1a8c6ee87370e0a1f5422d81930d0505e603d81790c3a18a42fd85f7144a06a22aec78d07d71df416ec67d23a906a639b867b260e1cdc3518e5107360d346ab83eb0f1a1e6433e84c30f3a54bc4cf81a905ba2e8436442dda67e0b7448f8da6835319fc21781a90d2a0d6c1a5c2e707a101ee512834b0c3a18a41a687370f321e54399807b0a43059422a820880f718a439b85f70bf619ec1a581790c3a01ec1f5c0c30a410cc63008c9683f732141f5833080f739441cd85e903f601ec2ae4059899a01621dac733040d0d2e51285f702f218741cd8629069a1cdc6ee86a30f321e5433d873306960ed49124695832a08241ee82092a5e32121dac83f142e00c401685a10ba90d2e231960d017e0ed20bcc61d0c520d2c39c867f0f321e743ca848d091610c472889b707360d342f485fb0bee31c420f842b02f2260cb3f801317aa1a5444d8bd50d2a164c49c87ab121e0f9468288a104264bb45bb47b3899225dc3d986ab0dba392c623490b99361324640489b8af2226a482c2ff0e691ece3b884c90f561ecc48448fd86061cda46bc437268e58ec42a8c450f924be23a6c35316f91a564ba897b0426235a184c74d268d07ee21282bf0dda1e9419a8685265655e40c99313255207ec3aa932b066a1c14376938d06125b0c8ee90b10d2a285a1f2c3e51895230e4618d5691af2e546fc801c91a32d5c6798c2517723cc463448c3ada61a12459cc592b3231645d58905169501ee03d952f099222ca03dccbb19b22d2c301807a8abb17a46658cf31772342c25b92f917de244498984231c46063c2ae935091671dc42c98d11181e334c6678b9b19021e145269409029a4c4c5f0407b8dc6306467a8bab19221dbc3d5807b121e0534426931315022f9a359c6370d650e269628388887f1dec34b86f12575104e0b28b85083e10fc8ca84132cc1226e2648a83195d224e3dd8c0290b319b468a48019816005c66347e1884628aa3d9c8b72c6230fcb1b8c748ed7054c3b883550f5617cc48486b12d11097637184f104ba1abe63981530be509766a89673117a223c71187710d5e1eec7278c03187a328453d96ad0f0a2e3c12e8ca28ecf10a453946af8ee21f2c48988bd111e388c45d85930f76393c5eb8c0319424c249ad877b171e328c37886ae8ecb1a64a1d4315862a1c923afc0eb24a515860a987408007000c2b0436980060da23acc00315d51d460018c348e77000c5c642ff80060bfa16fc00305bd123e001848e8e67000c9ed4671800619c2397c0031c151c96001896a8e43000c44d45af800616ba364c0031b191b1e0018a5a8d7f000c90f46b7800654fa352c0032cf51a4e00191b88d23000c9934685800655ca047c003011d0c2e001830a8cfb000ca6a467780064eb21bec00306f90dfe001837e8cb7000ca83465580061c92321c00327b1190600193608c7f000c503463d80064f8a309c00327cd175600193e08b67000c3b545798dca1b8c5cd4017802e22cc47d45778dd650322b6c7bb17ad159e3dd8c9a8abb08fc8c945359a1e1804683449786b60f4220eca01068e107415f8dd10919078e09681e31f55120e5978c9719364504640447f97e63dea223c31107a1025600180e901290fee1e196c2837f327c0df81c51f450cc664283311a9639647d243eb8396352a0e9c3eb03a6075c0e581df1df1074e1f58d1f2052074c78e43eb87d60fec497901e87f706fc0e48efe87d7347c84d43e598da37e462c43dd96760f745a543df96be1eec59743dd9bf22d6a1ead69919010e762758720872f35e42b243858baa242a19bc76911f903163ad80c4866306fc5724329883a0cc2193c4791e89006e0a2801a86431d6c1ea43098122125a13fc70b04fd09e6385827885fb1e8c54642fb8eea200217ad42f0ca90b9e1818eda85bb1e3475642db846a0cda156c787124507ee3d2885883df1dc463741a7853e0faa0b1c5fb0e7503162cf87e0815310e45c5409b81be19f202cc5ff1259006e14683e4802f181450e40118526224a004c0f7197d000e8fd8009002e18f432180030ece006c1ca93690eb21d443cf83df0022015c0288d54803700440108129002e4e240018009253e004400b87590ea2000c3cf83df00a2159c4cc863f1352015c00489a1099a38e2008c0170eb21d44001879f055a0f7cb2280090d6e1afc31f864109ba2a843968d548007120c3ce86bf0d6e1cbc00d800309463b440048751002e1d6431f864109ba0c2400883f51aaa24d439640118036004400b80090eb21d440948aa702121cb40d8401b8c5200240088751002e1d6431f864109ba0c240d28d548023002400b87670c7a190c00891ab26d206d431480170c7a190c0048767002246ac9b4863f0ea21d6432084dd06123552008c0090d6e005c155879d0006128c363938900b20044a0c8ed115a2006c5218397157a026a008c059002e0024693801727120024155879d05f603bc5688397157a004400d8a430137193493f8dbb0c46238c50f4011802e0aac004938905f6) (ReplayFast.packedGroup 6 0x88c670807b2dad0db6453859324a1079e08c81e7073617f426482f1073617f43c491e90862269c2f6877103de0ed41b687b311e615dc2c4895f180a1e1c3a645898d4e1b741568c0c8aef31d44b68c7a8a9304ac20595be85e30e6c38086230b55079e08c81e703de0bc459d8c4b061a152434f8d81195e2a0ca1d85788a9332041da85930bda1dc4667863515360ab44848c0f116e17340a6934c85e304642f684c925f254bc4878d8105e218044498d0285e3229c5ad970d169d079e2f681ef06aa079c178952f0a023604186961925f22d6c5a7890f095e5c92186c3b50c022cea178c5ed0992242c8d18b3a83cf0ff42f681ef0f1247a41cd89a7086217f426487b305e224fc32f41198ee207bc18687892e0e47a44d38431089a04642a483b5154a2fa466d8c5b09de197c1aa8cfb0426079c5d6454988621dc42c88549144e31e461b8bd30cbe0d54b1d82ff264615da2a4c54917921a0c9918bc28a9316442188771264625d42a486831396197c2bb82ff181515de48789092b0a465c9f58c210eca2dba2a4cb1b11ae2fda08cc77107fe234c2f88119076a293c62285910cbe0d54662863506124c8c60543098f0e0c22226c78908ae47a2186c77103de0d3467f96532dce332c5f786e30f5624444878e23114e1134686935b2b0a30941a883891a1612bc1869350889b1dc4b298ccb0dc61eac48788a7159a1bfc3c58a692e1a342a1b6cb3712ee2cca17fc6e317aa1eaa142ca5f153e2b3447f8adc83df16142bb96f50cfe0174142807903de1bac2fd80af044657ec2c496d70da25adc29685fd2d76017c22a85db156e2ba437e84cd26de24020f7d6f50f2a0a14b7a85850dd607bc9d580af0da107be14296f50d4601743cc834d0c86214403c82852dea1a8c6df867f0b0a15dc1a6802500421e3c2d0861b2a5e17541a882ff0c5629fc0c281ef16321e9c55b8ae90a8e1f1c54541ef92a625144a689490c6e1e0c0f742ff8f1e186cb5b4079850a0174b7a86a30d3e16142bb86eb0a1a0d343c487012e0e47a41cd8c5d134e5bcc9c68431060617f426f80ef08962acc03f8053004a008c0109369016217ec49c87990f3a12fc907872f05fe16842d985db089a13b41b6836f00f2068c202812b00a6175c3d385491382273c54185a30c6a272c45a8aa480f3014c03c84050256175c3da81530b4e2a2a202c9451506253203cc0530e4a22cc03c812b0e82253203cc0791f423e9c7ce8477080901e639a8079207e225481848b380a61ed47b4847712751cd64a185d7207a225481747259296408c810902712863e6a2edca15137e29ac4f38a6514ce17b4341405d80ba0a16b7a869f0bf627d202ec78d2dea1a7c2c286eb069a01742ed8053004a008402a80b10bf65adc3ce8799097e27741e895c70a5a0d8c1ad96f30d9211f4b68828488fb11f421745dbadea1a8c428405d81da5bd4351869f0a1a2e242fd8197033a014c012805700ba189425f912f22763fd47c78943226108ce8d48233234259020e3c1c708da51fa2a4cfa3193a3ed2204c7870811142e2bf860f0c610a16b4385db035d08e619a82bb0f421a143c4953510ae0e6c38087350e4a152464c8285006200a411c80b10a15226e07e85a70245224e48788a70b2617c43b89250903b17c4371877106aa22fc69f46438c8604da35fd2a315062304355924523dd19c676581ac8503596c02b8280876b330c4d38ca90ce2310c1da8b350e1e4c8c3ff8c09197a0d640a9869b196119c67e48cc287131e341c484bc8a1f27bc35f4329887a0ca4287867127190ed6b778cc286270c4c1da461782ce185a3e3c6370f06207447d44c7898e0c02193c3270f8e11ac237906c8f8f0c9c83e847520e11ce629a8b5e8d5f1bec3e64695aa5e1562290c00f177114062908b2e8907377418d41a999f231cc3b58bf4817f01ec30e8629017e06a424185fb0bee117c34a87bb2eae324464b8c9b0f8e04d406585008d2b116c6878cf91a0e335427887710dc617ccb8b814d2b463392241c0bf260e120a290c3311935120e03d8629017e06a42fd85f7264614842f48483130914863f185e926461a5429084838dae48dc3b887ab121222dc3dd84828d2b0fb41ad878d034a56541a591d48a434c8c99f842d25de343c67c8b5f19aa13c435742638f3229120d4c0bf07e204ce5ed935c817f02fc09985f700f6098c007861d027a06a444985fb07be369409685670c0225fc7e088af2eae48dc45c962884c701ec2fb80bf04c604ce30e8521026604ea131c61d0eda17ec91c8cf91a0e098c5af41a9835202fa131cd0f19aa49c44bf41a997b60dda05fc1a92dde06a42fb85fb00f618742f482630d2a02fc91b85671aa21ce421884330416325c64080cb0f8f32242ff84c88e7358ec6d240bf8c3a02fc0d44695912602fe22480be84c730c46398cf91a0e098c6528683886658ea131cd0719f258ec21880bf817e082a12ec14d2d6506a630e923900f617dc2fd85e90352098c1ef92371126097421c8d29187909763b8869504ba1a0c8cc8cc28d2b31a417cd63b19fd098e67c8b5f1a1e097466a41a98bee17ec03d86290bd206a497788d104c62cec5a58b1716422d3c3b896e706b21e1c3d5963b0f8e243c2188b5b25da1d9c3368b5c84c7098c341869508720be234ac8b30c0233aa341cc4b18c2))) (q (q (ReplayFast.packedGroup 6 0x151600f8d6282eb007c0ba452d803e3572128c01f04a112e600f84b88997007c6a64497803e3522243c01f1a8d118600f8d388887007c6994405803e34c2062c01f01890d3e00f87d48583007c6914285803e1eba117c01f135d07ae00f8d1c83c7007c68d41e1803e34620c0c01f058105f600f8d008217007c0be4105803e32fa064c01f1871025e00f94be8113007c617407f803e309a03cc01f17f901de00f8bdc80eb007c5ed405f803e262a02bc01f0e9d015600f88ee80a7007c58a4051803e2bb2019c01f0065011e00f807e804b007c5654023838a3c4a010cd7f03d5007e0118497234a011c00f802126460094383805115c2274c4d586370ee61c3cb778955155e0ab43ff8ac680a3469499187bb004b1c1c51889e1137218dc02f870f2dde24ec51080a90ffe289a010c42d00421e44142402180ae01d403b834f0e0e015402887bb15c2274c501898108661b9415a928d10d61c3cb778317134e1ffc0f09663158d007e02391a500ae009402393232dde1eec010801f00a6274c5018955155e01e40968181158e054c7d1407980a2014c305862f11c5015e0078a34808f009401fc6230735008e0128623156e2a7c064810b004a01d4028805300ee008c56685f71236078c4ae8a7f0e3215ec2f88a5e80472a7c064802500ea01dc011857b007e180403c403f94be132454f40238bda00fc57886d70ee224ac012856f00ea015c02a804700a2014c53f858d0df613cc2ff92a30bf6151445e80970046438c80991611cde233c0a180d3042e16e42658089045e204408287c0807f00942bf8a7f03c600fc56641e380ea01dc48d802312b9042e012807500a2014c03b8a3d15e22adc2c2803f14be2b342f885f712361c644ae40c98c5e009203cc95d08c256ca011c02300a2014c03b80730c0a238c214842b032206344d8898904be294423f8c7f06e60b3c79c8481014900fe2ca856f00ae15fc2c2855714fe297c57485ff09e617bc26686fd124a172a012c07903c6009401f405f8ee2286a01fca3d15e100960f1807915e2078c2a38229153e1dc44808ae90c6e009421e84430216282c4ed85fd156e164445a40258452008c012805100a601dc0648767007e017c4ce8405260229fc12f857114be17ec2968533097e121c3bd879d0cb9151e0f182290a8e015c02893b50dae1184ad9891f0bfa2a7c53f8a831599151e03a807712b9118603a807708922572202c05700a2017caa741e380f224b4010801f004600940f1800f0c29078650a894114ce1c1c538878313ce26fc8dd817906b204b43ff85fd03c229aa0f1c22d03c6003c230895483c71c1c0db81e30a8e2aaa0f1c1b7092e48e430585fd04d6151c0db801f0042060438380530aa62b040a984f30b2a504c45d88c1116220340f18404821706dc03a805100a601dc318810b00e5151e2a3800f155d151e24b8021003e133438792390ffe060431288fe892f115c02f899d0d491016383932313a109ae218822c80f301e442b849680f3125c03c89590e0e1c042d58565163a152c0f78713080a28c451687bd1422288449d8a270dfa151c33986dd0ede24642f78d9f051e08bc4158927081209aa202c1ef163a152c38085ab0f1e10143f7876f125e5c5c22b89e2925f115c4fb47ef88ae27ea202d3230e0216ac0f7854b163a1e3c1cd85fd0862355c49c84050fde26ec52786bf148d1fbe277856113965c1454545618bde15823c7caa9076a252455284571aae4c8c3b785ef13e225ccb5689c48acb18d431b8ad2892f015c2ab807900ea009403b8ae903de297c55b84cd0e0a355c2d58e1f15ba13043b79717159a17dc54f87ef095e4532142c05500a6125a03cc2850aca29fc03c8a410e0216ac5378a65163a4ab453542858aca014402b83970cfe1a7cb6f8503125a1e3c142492d8c1e28fa2b2c05700a217f42b285fd073629fa493cfc913c1248e3828482923f08840b396a69237014402982232dc1241e377912c92031e2c6cc449787da125a47fc05700a2014c48348fb836257bc0da48f39e2a07240e28eec91db03c4059420d8af6083246bc77d1a0216ca468c0291a02264c5dd47798ef2595a466c6e9135901160a9859506b210e402248bfa1463d340e09004917353ecaca48b38296174e06f85d283af075c0e88fec912b320421a8c4a8193374c7468946811f023c064489391262cb42198b1e912710dc21c8c3a90a33fd40dc909084771b8c11d47b38cb223343ac44918922048a3b2c4e32a011d362ad89948e830e2ca114735870216ca397c3a902864de2392cc9b0bfe325a37cc0d3190e210a375c147124d1b462a789948cbf27bc342937e8bb70abc5684589884a0db42c481292ba5162621282bf11da478c1528b8886db0dac0b492a884571b9454141e7845601fa0d5c5f125f104662c5945880f701ec0f3811903de06ac1cd89a705e217f42648bd912da2f7a0d5cbe117da06ac584407b83ce04640f7854b17c226c45f682230dc601ecb6b8be30bfe2a0a0f3c11903ce0db40f784bd0946152c2c985ed0ee216242bc85cd8b52168e4538d3e8b130db434f943a8aef1ba4331869f097a1dec0f7834d135a12ec1c48965004a01fc37c92b886db152c2f681ef06da0ed452f8ccf04462a6c03d96d71212373c657436d8a9617b43b892f9121e0db456e8d032e2e) (ReplayFast.packedGroup 6 0xbec2e8891102aa055c44785190a3a13ac06e8123290109c61348a9d10da04d408e8101023e13c445b864b0482192401d8355059a1ddc32286350b2a206c2f782fb0b6a1744488849302aa055c44787c30a3214743ef80dd290109a643681350202047c3bb85930bd6192c32285a9114e243c17d41238fbe21cc3e184930a7619a426a411f8eee32ec2c9864b0c921704b2985cc820321b41aa811d026a19fc3bb86350b82047c3558269020232ec2c9881b2ca61dac3d58b3b121e21341ba83d7101632049c28c0f0a4e334c3c18cc2820309a445b811f056e0ae435886ab10da0d543bb864502462a7454c85ef05f624444878e23109a19441bc8375094a0524138810101fe1742138c015290d048e2c984af0bd6203208fc645023e164c054812312120bea091c11f0b2602a436f84f115322a742cd859910da0d5409a87770c6a465c3e685ef2c861eac203890f02ae213451c83790536052409187f110561efc3eb8667074609c208fc86d06aa1ddc31a8269023e206a134c86d0c8a242413482fb8bde0bfa134ccbb04630d54437411f90da0d5408e81350eee17048cb823119761b74b2984010f56047c48783a7109a28e2118c781026a18d427886df0f9a199436f863509e21f3437b886d116e0d5409a867f0eee19142f782ff0ba22754488890f02aa055c711884d26a219441bc8375153a33dc2528149024619e43f8826904621efa08fc5c11976303c36e96530ed62cec33f852719a61a044c78cd50dfa32ba08ec13510da1ddc322863505f6004c2c9841314ba29645cd8c4b0dc2090c1aa82b50956193c4d9961505aa0a6408e841d0142047c3ef837913ae20bc427884b02aa388c8cb881b0ca24fac25387c30fae0ebc335464f86aa090c3708777107220ec463884d122219441bc85a72611047615a835504861b842c987770fa61f143ef882b0c9e047436382d5107220dc463884d0116465c1ba840727d6055c1d3866b0ca21f6425387be8cd719ac13846c7883a0282327c2b506aa090c370877713ae2afc0ab80a08957164c27485ed1019107604284f7107d104e32282fb04ba004a17dc413083a107c4368777045212ac17d8baa8b4718045d942fb8bd61b7c3d5823b1222243c0a6888f114e0bea255c86d0486104c20e8229083e19142f789d5096e0f4c54e84ab017e431484791fd282243d44599114882721b43228cbb1736090c3278c81083e17b411485a32cda104c4e3861d2189168e20f92b10b45193e5cd886d048632ec3bb85ed2612243c4269385058a303c89b934d029a168e1868a4c883b21b43bb825d1756324412185ef2612243c484884d116e4e1460c82c5269a44dc0a68b4b14aa33aa12ec86d0bd61b7c3bb85a2826b097465d841d0daa21b43bb8135121217b43d5413584ba21b420e81351896193c2798caf09da32ec2c987770c6a1b1c607940519851b1e389864506c6113c363933d0de904d632784f3195e32ec2c986d50eee18d41aa881b0bda1dac59d8cc30f061e1c6698135181d193e65d864f189622dcada814d115a5d5a327ccbb0daa19142f688d10ed62e6c1ee87bb2dfe32022e2c6012e510976467841d10da1c4c675864f19b248dc2f784f10daa23648a085c504ba2d2a46cc77724dd193e3bb9716883b21b43bb841d01521b7c2f788d10f562444711864f047e02a42f787ab1222223c67c8bab066a0aecb48809d2c5a15bc6ab48d7884a55e220ec8cf19aa21b42f688d11736170446b8c4b00f61bb42f6864504520d1c500841d253a08fc0a68caf0c9e4fe4a4248d790da17b44688b9b0dba19142e0876b07ba01ec21596b491a35ce498448cf8bd6164c063486d97c22f9c36f85eb0c8a23ac2d1c5a30b2617ac928483f8b260ad41aa89d7080e21ac4368e230f9646142d385d089f313e436344838d3220fc241487dad0e19dc0d745838a8e160c061887d21ce120a0bfc5fb058244b40578046821705fc085427584ea323a465c5910c6e1e0c47b480d8eea585c2d447efabce06c23d7c35b0efa565433e83bd23911bf615d833508b6032c92c443f8f1610fa054ccbb001e02a2373c77b0f161dfcadb92bf07f24ecc72b444d82e24d32054ccbb01522c7465c40a9997202a42268cba8153310465d82390dce32dc658863719725bbc9918b33180e02a43b782f119691b9e65c86990c3e32ec1cd88570c4623f222bc33d0767014c39b425b8d42096caab423999e608e40078cf0847333cc11c8ba707661ebc646423999e64c8c376943b0d461a6411c43b387664c8c60a43b388ae314c15a928d10d621a470e81ef19ce32cc4068ced0c6a33ccb7789a7168e335c1d986e704d21bf43f7480d85e233ca3f7c61f19dd1f5631580be88af115c47a8cf288af107c6468cf30f76115c42b8cf084a309442c447afa34a33ca228c45123a5188631080be803f007c46b4791803e23420f3c01f03cd162600f85888653007c1944133803e04ca05fc01f017d002600f80088f1f007c5304385803e0e123b3c01f13251d3e00f8a248e5b007c509432f803e0cba19bc01f066d0bd600f82f48e1f007cad54707803e1cb217ec01f05f91a9600f8b888cf7007c5344673803e258a32ec01f1445185600f893c8b97007c46c4163803e058a2dcc01f152915f600f89868ae3007c4654565803e15f22a3c01f0cf5)) (q (ReplayFast.packedGroup 6 0x18ec31c806d11be20ac3df80871aa60adc15c8dea80db1e74723806d00d618dc31a868e80cb0054032806100b618ec31c819b032e3904695808505a607cc6c281030f7e1f6c050851505f718bc71e41f3832e34acba281b703d208846a988990e2e380c6ec82cf03e50b4e0cb8d2b010a0054030805b00d618ec31c810f10421efc081815b9d963612087c63b0c6a0dbc1c582d2802b0e7c030805b00d618ec31c8637021e36140a08d6b002a37ac137882d03060bea00ac10f1b0a051470c81411ad60194030805b0c7618e41db8e2f0336060c0cb8e411b4234ac0e78103010a1efc00a87db101202842f7815a85f7368408187c1010a0b6e0cb8d2a85a709246ec410f84460e7c030805b00d618ec31c863705a6354c09c80fb021e041c6d08d6b010e05243e08e19105a0eec1378dea85a7039c09c806d00d618ec31c8637005e009c08380cd1ad614e40a48e1907760ef46f5826d106a22242688e370bb634ea15cc63b2d8d0ade0f483bb02790a068948fed03b63cea085c10b0bc5017602e8cf484e30fc432e42698efe1a5c1fa86e684bb02fc318415f82be4aaa0f3c6ef09f105763cf82a903ce4c3a0abc59f0065047e08f81ef0139047e0ab811f00ba02740ae85ed18e6164c12e8b8126122344487867f0d02154c2938bff09ae318212ecc7325d235420aec09d0b121b740ae815700ba09740a6826904822e92134c14d0bda1b7416285930c8a090c98488d10be62444487867f0d6213cc711883b136633944908323064a338c644870b0a4e10f460982db063a0d4c267952915120f5c1d38485032a432a12ec05d0bda1b740ae81570c8a23ac9a687ab121e213412e824304d2304c9c288ad191109a60ab805d04ba191447586dd0bda257c45682430dba1eac487884d269a09a458b9385165d09a6468867f2b3a1d541a8875d11f22a2212ec64511d61b742f687ab121e4d342c98b7709ae2eca120c4f30be507c69a6814d0be505760ae815700ba164c32288eb013a17b40f88243261224444878909107622dcae4824104ba30c460e860122f6048c35889c918050976091884d09ae4e1464b4241962e135c5a741f18f4a1a445df87bb02462e3a0aec09d09f21b4c3d28691058a055c322805d11d64d340a685ed0f5617cc48889090d62388c41d88b7263205740f89137160907c60a68a55176505760ae85c113660c8c8be8739048624844e4925b1945055e08f8bcd023a048e21e841f045201d4244411f80ba02740918157023e2fd45b182b50daa2f5c1fe864511d618d42e085ed0f56242445b919703522f8c388824102a627ac98f85fd039607742fd82290ad2409c0f88fbe8483572458441a989e61aba08fc157024601742c9864511d618d41aa811f177e390c57786e1056a17b43d588d107a62a2410982311222243c256829b103620ec42683a72c2a12641bc411f82ae048c04e85fb0daa191402e88eb023e2e3c2f681550f5608a45828909116e2eccb288ddf1749047e1aa85930c6a06a48cb881b27d60d542f688d11512047c33f8681074e27642938ae68353090c11841578246017432288eb0dba17b43d5891110761eec5fa8bbf1c860d5415a8a89042604d623382d28247027402e864511d61b7409185ed0f5624248cb88b7121e229c05882230bf655bc0ab811b035a053409a948506aa2f8a0abc5ed0b2616b2091c64500ba23ac36e85ed02461eac48487b70f762d7a091c09d02464ba45eb4135abfa17ca091c64500ba23ac36e85ed0f56242445b890f109a0d5404e8135024602c437983fd05764ba411185fb2ade322434d92a3029a17f48c889fc826b0ff402e809d026a1b549748bd702ab17b43b5413580ba1b742f681a882474ba4597411f8daa1eac487884d122220ec1aa8243056a2344544821314c658541bc86890d160e9c24c411d8ada2fd202ec09d03de01743228013013a4ba491b409f82ca169202ec09d03de2f9c04e809f00ba30641a98bab023a4a444ef8c9107ae107c21e841a823b33e43408cf7246e08a413c83770676011a02ec05d058a154491b409f8b12027608e809f023e316404e812308a22d2a091c11f01525cd448488b7228233aa04ec11f023a027c62c886d026a02a40aa8c1906a617bc36f84f10eee32441ec97351222243c447884d06ea50fc11f851d246e027415f86ed24f1047e12e809f023a04d44368c4b0bda047c32586470bda1ddc937812282ab08a497f412386da17b415f87a50cfe1ddc0918c810f56243c4269385181e0d8c22892a9167605340b6962f0be632bc27682810e76334c3408cd4824717b415f87a50cfe1ddc31a843b2e5e303c59d83532c5e32bc0918cd30d0233541a396c10e75048e09195a7115e2cec2c9870919860c3409685bf098a5902091c7871985047e4368777023e229c4878f70823f164c3bb85a8820313d427b87be813f04d443687770b820404324809f1212047c65d96530f55047e04f89090c8a0bea04fc1350202192c43682410c9200ec08e82cd0c8a22dc08f84f104d22a7409185ef05f6353c905891102aa055c2cc809e824709a454e886d026a0474080811f232e192c120864900760d5416687770c8a18d41388123103616642cd85c90b8613c41aa82fb080e244415c809f911e1f0c28c851d0fbe037404f4123953a13c445b87450bde) (q (ReplayFast.packedGroup 6 0x137a021c03d000a361443f887710ea220441987e510221fe40368db9008601bc03484e709d2138471e8e471c6e019c6b5806b01d603c46a98d2b03820c02033c7fb000a3614025863b0c7203f403387bf036e070404085051aa501ae0028d850c7618dc2b282a31c325d1c6f54067800a3614a458841245e0f643ce8e18808701b46dc88770ff6220401e80051b0a02d40338d6b0086037c07081490146380c71e8deb1b4200243978e18808700f444080051b0a012c00a8071008602ec7014043800a36140258015110200f403882870b7238f402189f31aa5010e43d87df10ee220c01e80d51c6e01ac07780431a55035631c863701d1019e01e888100da36e405a88770ff600146c2804b002a18ec31c80fd0f7e019c03880d50176354c70180831a5603bc07181051c3103a629e84d081c700146c2828d0c6637ac1818e2e80cf01b46dc88810ff221fc41480051b0a005403380df01b203847018d2b1c7a0024420889b1c320dbc72081410a4a0b946ec40d5800a361405a804b002a01c405d8e0301aa0c1c71740d5800a3614a4583ad01830c146f540bb852e0a640a540b5800a361402580150382070c6a98e2f060e380c06f807105160c446f540a381b2062c695406d90fe20cc030887b0fbe220443b803d000a361402580150c7618e43178e3d00da033c07980e701da01c47018d531a5604fc14b82910146020c6f58e191bb20b343df874101fa35aa036c62f1c7a21fc419806110ee220c01e80051b0a01ac71b95230c4a3912035c88110fe00146c2804b002a18dc31a8ad1050e01c406b80e31aa6380c75b84111c8d01860028d850c6e139c27484e11c7a391c71b80f505461e3c53b805b9bd638641448dd8809f00146c2804b0c7618e40cb81831a56368404281030f7d0016035800500b501360cd8e40800b01ac02780611b420014719803d0c7618e407f804d03d2354c02480870f7e21dc036404f809a36e40028e33007a01ac00a8bc11b42013c72281ff1aa6012406980870379013e0358bc11b4236e47658d6b027603ec02681b7000a38cc00a804f1c6e29d429c86f90196354a027c0150c7218dc31a84e10922169c72086291c7a4aac29d948f101d0016002804d80d604f2002c06b009a3684002805a809b01ac5e04005807202ec6dc81b701d2380c05a8e3d01c600540268005010e02146a98d2b03fa36fc717828708da48cc27188911c6d013607f80bb1b7200e40db80b51c7a01ac00a863b0c7203546a992ab101e1efc027804d1c6e37ac53a88910182386a06ac0b51c7a03a470180150dd6071c72282011c5d02ee0db80b51c7a01ac31d863900c207b40f48da11c8a354c0248087017604ec3f380fb020e1f0401c8d6a816b03a4701806b02b636e46848061050e368409e81b703d2354c06a8087016a1fa4412882f057237ac150829d1c3237640a0805a82b701ac02d93b11c6e013c0748e0301be01ac00a803902762f040de802f1b42222c0428d2a826318bc6dc40e981d2056c70c806b1d9635ac2dc8bc1050e0a946d081311bb1056e155815a837b18ec31c813b027a03ec0db87bf29e903a60748e191c7a01ac68b81bd1c8e18f409d41bd80d6005431d8639053613ac0de8dd9054a011c4f980ef1aa634ac0248037278a020c3df80fb027506f614d806b17823b2c6d08d6b026304c40a040e98556193471e80f301d203bc6dc8d531a56020c03580151a2e18e431b88f11c8a04f4a5982011b4204ec7178867005e38dc26e874d27b9056e07b864c828318ec31a8373049101ae035814102b637ac1dd8e1926620a6c14982971c8e376470182a30666508a0adc141051a0a3c0a5c1451c3105060358d6b00720e7c00a863b0c6e052c6f5804d04de20ac40781411b72056c6a980d30f8a06f471e84e709c613ac7198e372722391a0dec0150c46210c722415b828236e41cf863b0c6e052c6f5826f1056203c416804d00d635ac01c863929c2368407f87c1010a34ac072815b036e07f4717805f12f208620add4e11b7235ac01c8015027200bc0d794d31c6618a471e80e109ce1f120a0c39f0c7618dc0a58deb04de20b43f9804d00d635ac01c8d170c7253ac6d080ff0f82021c0428d531a5607a40cf81391c82050401783670b4e38cc25d8dbf0abe201a0a5c39f002a0eec1e18e191c5e052c6dc846b02b6380c3178e3d07ce1c8c43188e50f7901b603685a70c5639020adc29f00ad052e0a483bb1c320f0c7178469073e3a4c0db81bd268636820a4c0e101be38f4701829f0b7105163ce8e46828300549d0413f85160a3c701857d1c8d01b631c86351c420bea035c06d00d636e4111959480db019470c8d17050e0a5c146829b0526380c6f58e471bb216e41e083c922fe1ecc71e8e33008e27cc0778d530cae34ac5518e3680d745fc0328e19073e005431d863706de01ac415826f1bd60f0c717846907c2565442e81b710260862035c065001a0dbc70c839f002a216c40783e108e6380c15285b91c7a038445c406587720eec9db917e802b18ec31b806b002a36e40a3814b028635ac70c8d8500ca0e7c1dd917f1bd64e640874065802a36e40a18d85028e016e7658d6a802b005402d80611b0a05040c18d6a80c3079409f405b802a016c70c8149028a056c6b5405b9b4201946b581411b0a03fc030805b00d6) (ReplayFast.packedGroup 6 0x36e2026c003008638cca8a86d11aa5002e01c863b0c6a01343f6800b008e01ac154882d1bb2208c2ba404d807601a401c8037000600146c2804b0c7618e4419882900d603d40758db91aa6019c041804d101e002c3f487c301f604a40878e1908e60852005c03b00d200e40058002809b000c01c883300d603ac6a980f51b72019c486403b807200dc00180051b0a012c00a803b0fca20ac0268e0301b61f44462805b1c8e01ac005c0f501d636e46a98067001653a471b854100c7188c722405b807218dc31a80a2809b000c0028d850c6e002407b85b91b2e0a9402d403b807200dc00180051b0a012c00a87c501b204c201cc0431c66000c14385b91c060a5c14c82911c32391c6ec8659108d00de00180431c6600ec01b8dd91a56006e0788a8f008d000e0218e33000a361400a8d170c6e18d471e80711b72000c01c803b006e018c4948d6b1bb234ac0c58da103721e2c9558813110a194c72387990f661b22001ce3d00e236e407080431c6600146c280150c7201bc0018e45003635ac10b880f102220544418823113e0ba4026401b80e2000c040818f0c61000e03780031a5601b40408e3d00e236e40218e33000a361400a8d1723a2187472085152556204c0da885d021204a4418836f010a386400d80c11c0501be0388db9000a36140e28e4500de1874720406f80da02040388db9000a36140e18e2f060e380c0218e33038a39148e880031a5638f400a851500de35ac08481290172021671e80711b72038468b8811102a351444f88d5073a376472387950eb101be0388db91a5638f428a80e1008638cc0028d85002a11e497e8811102a35143f9889f11c22354420839d059a37641b789ed1c8d000e040806d00e236e40218e33000a361468b80e500de06dc0e181c5271a38bc722855f00063c0437884c280df38f40388db90102010c719806d031635ac07080152556204440a8823113e02dc026ce37092a26549d985390a1a2064b23806f1c8e4ebc3ce804c80db02040388db91c7a00146c28d53038202146b580fd00da020c69580051b0a01c46dc8d53038238f40218e33002a345c955880f1022220c3f9884106de02d40438e36816b138c06a4087932a24749d994291eea4e448e1855b18aa14ac47482de810b01c46dc80051b0a070471e80150316063c6958e4102be545a040c0711b7238f40028d851b42040c0dc80811aa6021c036408180e236e40028d851b4206e40218e33016a021469580810bd202dc71b94a50c6102de71e80711b72005407080051b0a012c3b282871b7d02060388db9000a36140dc8e3d008638cc7208529034a4ecc6b58e37010216dc30e8e44816b00146c28103009618ec31c87c1102201c46dc80051b0a06e471e8015255501c60218e331c7a00146c2804b002a18ec31c80711b42040c05a8d2b006e037404287c10f7e1f6c05b8d5301ce011c14387cf09c653bca9e8e36816f00146c28103039a01b205ac0b5032e35aa05ac0431c66067c720809700e2368405b84c329861bc405a40b7808638cc0cf8e41012e01c46d0852b016b02d431280431c6638f40028d851c8a07443ee8081100a38dc43884952a2214e426c40b5808638cc0028d850c4a39142db8e37092a50a47ba94d112a101c60218e33000a3614038862b0c4a39142db8e3728524ecc4ca86ef030a578a038c0051b0a010c71981831ad603f401c8e3d009618ec31c80710fba1ff43e08189010238dca1493b30dde061469595e3010654a46a940818c7218dc0b040718c4a010c71980051b0a345c72281db03ba354c7179529061e1c444f2951f092a52f2036c0d7008638cc0028d850096018429c853d132a38da030c63b0c724952021c0611c7a010c098404d9c3205046ec404380c238f40028d85009a35ac07e80430c7218d403386291c82169caa680690969019e00280671b0901860268d6b008618e431a84e71c4212cc2d385131c8234ac0308e19033e36e403680051b0a06e40c98da080db038431c86350086139c25985131a5638842d38e41000a36140c98da1284e52b41ed8e5a80c318e431a804309ce12cc2898d2b009a35ac71085a71c8201840cf8db880c3051407086390c6a010c27384b30a2634ac01e84a3000a361402580150c6e19fca298287051e0a6414a8deb1c06376407781a715a208ca026c043007a18e431a80611c8e13a4259804d1b7201b470c8081000a361402580150c6e18d40048e030532037c03888e701471c7c346406d809a36e431c86350086018472384e9096600f40028d850c6e0a6c05b8e0300da38f407b85b91b2e0a946f58dd905121a3c4738834809b18d431c804300c2391c27484b3032e34ac28b804c80c300f403080a31c7a01e470180b51c3204c405bc0051b0a012c00a85d2816b028c71e86390c6a010c03084b30ae218a40788e410a2e34aa051c6350c72010c030806d0965020671e806d8a26144469581a51c81018631d863500de01a427384e11c7a38dc03c8e03001636e403080f5105a29dc4118dd9048e0b3c16d400b800a36140058067837207040e28da11aa65554722400b8016354c1d880eb1c3201ac415821c801701e470180051b0a019c2b282a31c32002c6f540678c7618dc0788d2b00ce37ac263826c80cf03c4695808300ce14e405b879d0fca087470c40678cea))))) (q (q (q (ReplayFast.packedGroup 6 0xf9445a8c0e810718d431b8ccc803300643184071809a0cf4b66804f87f21e7422b404d8e9e17a40f7804d0446013c35180530c621834469879d064e116c0268223009e1e742f481ef0d46014c318860d11a6283c2a38327040603e40d18b870d3237bc4918ed9085d013e026874f00e21cdc31180530b16088c0f7808301aa48d4b60834d009e021c0b381f711a648941508326810f17a42f181b1035a234c06b8327010e1154217408787220ac2027d2350bd20d340278705158a0c6c0ba82a1053a234c0368d7f141e10bc3be839906d2063409383c68107188c0f780d526fe2f944768207004e04ea038c74f0e6e014c2f4804d044607bc1f9802111a6116c193404f82ca19c4103404d8e9e013431786a50d461cda026c74f069a07bc02680190e6e1e643ce87950d32151c02783270106021c0c8840b00e1021e1ff879d064e1e643ca867d0cfe17a450680e5035a1b241c0834b07fe366c2f885ed076a200465540838e9e013400c87370f3a013c1938799069a1e5433e85470d3219fc2f486311bba26dc04d81ef09862c74b6784df00f2020c2f287690b3e021c23180d52cce03641ee408787a209f401980a70179020e2ec807f25a60d942d9404f8e9e013400c87370d461a643ca87990bd218c46ee89b7013607bc261834d11a65b3c26f80830bca16cc0c88171009e4ea4b48842e810717a40f788d3009a006431885d90ed25b3c58e80a50e9e1cdc3cc834d0f2a19f434c879d0cfe26dc04d84c301aa0364b3380870aba329c04180dd1b1e300a06ed0951d0a3fda041c1ef0a22020c1da8c01002e31f2043c463088e021a06cd6cf163a17a431881ef115657d406c404d8e9e026c0f784c30bd20d3438280d501ba283c4698b1d0a5a5b3c01087990f2a1a6435184df0cfa014c4db8ddd0c6201e406f85d9036206bc6df86c9175e013206fc5e50b6605bc24b849d142e56b2010c7372d82008206ec34d03de1e7439b858b01ae27e206dc6c90359036604d81ef098617a41a686250c36175c2d387b50d9222ac3cc86c2814b17c459140a38d461a9204dc09b0c46229204dc6630bd2026c3188053054a1c14a73409b8cc618bc00a8e50810707bc2f68cab163a32ba00cc58b0afe014c311839b0e9e019ca97801880cf151c91a96c10faa177c3b48d7f054e2b6c11e8442803307bc3ea857f00a6188c2c585470e9e0a1c3178019031a4d0c3af819105ae019c1ff80a514a211fc0418fc11e3a076484d840b077e12ec26c90a31c5242aa041c053050e1c4c23c81471be2087a033c0072166442c8b58f990e3211e474f84e509d2573c8b0401983de1f542bf80530c46162c2a3874f050e18bc1a68019035a197c03383f30f2e34f43b3802515b6001c03988cd0c3e0ffc26184df2166442c8b58f99162615cc23c8e9e80cf188c0f787d50afe162c2a3874f0c5e267c03680190ade0d3432f809b027a04e44b8808300ce009c4698543098623b4176899a81370bbc03983ff216639bc885916b1f3244848098f5520ae15cc04d886107d249b41d583a1172e258405140198b160d3406b81a30031035e3cb87670f361b2200cc34d2b2a1f54311858b0a8e07bc2bf874f2d8218bc2b7899f01ae349406685570e0a0064015802729ce2c2c0948c710722234c4cd854281af01cc1ff90b31da63d5424f883c81ab1c14a1d81190a8d00fe396803f1661034e6508c9b19224ab464040d18e9e1cda060c46f0f2502ee32d883081731ebc09e40b7819218c205acb050b462ee2050d61501420b52051c1ef07fe14e411c8b3701462d4c2668b570e0230b41788b51095e137c2618621229d028e0f7823907fe1e2c37f867b16a21a640f78b3716ae30b48d285fd00f61f8c58787870b75023e376929d1662186a043ca2907da06ec14b836f073e0f8c42f8845145201cc31189690bce0caa042cbe703562f82041c69904f60eca040c6350ee60d542c8881b046101e62ce84a080e319dc09280f880df1b8c278856080db1d546f4406b8dde05fa034c0310f21019e0f7838880c7034c5a0400b8d7a002a030c6b7011d016e356869c80af0af413a404f8efa0bf2026c7a305e9012e08f8b5a8087010c7fa9047039e44a2021c1d7208207747d1403b83ba077c774403984f2011a01bc0270251006e32d93c280331c141858730802b0a9402b400b8d8a0b842d740058afe1d7a001c00b1ad6000c01c8db9003234ac06c8037003638dc0028d85002a188c10b8e45101e16dc38d40398c5e000a01bc0390005006e00c8d2b0006010c7198495273e391426c80051b0a002c6b580fd006e000c02585390a9e354c068808303b6018200cc003001635ac0028d8500322224402801b0fba00e603381308037000c0218e332a7238dc002801b1b0900660218e33000654e471b888b0056006472384e5000a361431c863709a6006e2db80628033000c0218e332a360b34078800b1ad600146c293811bb2006441387f510820dcc2b88e188033002c6b5863b0c6a200c9ef8deb15b63862005c0431c66000c31d86350072002c695852301e2006c44584c3008e376401794c302520b349788247272e01aa005c0431c66000c01d800b1c0601e472384e5276238da005c03b008638cc01b8003000a36140058e4709ca38dc24a93b3273e1434722804d0fb6351402788110032) (ReplayFast.packedGroup 6 0x36b206fd00d1576400a068c227008e066406887530ec21da43ad86c90ece037c6bf40d18c4a060c06892390c56189411485e10012073e07f85ed246d03463158625030617841118199045218bc0e7923901a244ea0eacb1907bd073e3a780d8838f1dcc10940f181e20092011c1db0045070647988be837f06fc428904682af1e8c0ab801e837b1c5ca76823c80a301447f183850832141c284836b006506ee6a88c72834f1d5c18a83c4834b0d6c99895952125068e1b2962680af0d9402b401b80363e320cfc5b90c61039e0d881b508a6039a0cdc54915ed065e829896f20a1064e0c9819f0336065a0cfc00916e9066e8d28b7683272ddc0c98b6703365bb45b7419b801e2dd40c98b670e0246045798229017e142c5b5819b16ca054c2e788bd11b62db4225924b0d822dca0c9c19316da2c741cd8b6f0bfa067a0cdc19b11e9067e0f782f116d20f3c071419b83361164579866f16de2db4300842316c21dcc97a81ef16d1066e5ba92f7032f2d9c38981938f762dd20c7c7050e9e2b120bfc27d184505d61518d7e818318d43c38777281100d6060803482c3145c054415f91261db20aecdaf192d00666c7801917fe10d4601415b8b221dd46c5414b977e16c4689414998d2265c64d41478f1a1e8c1f541459aee090c3708777056a0d5443588691c4620ec4269185136658542b5837909d20a5c24c40fb86aa0ad407d93ea8283047c650413f8e0a241209bc631136e15f4361413180fa163208bd41127ea35fa08ad3432b2a06b2087c27d07a1041e6ab937e82070fc409940ff8ace343a02cc78300b10116022876c81fb451ca50892081f7073c20340f789e217b42c987710be61eac0a68911121e223c453851b2cba16b207ac76906ca045424340458c021e1c02287a706b210e42ca91890b8a1654b5140f383a2075477940ed8efa1cd2075c52f276503a600e811f1771039e084837e80c31c4403040e381ce2c440718c290a9630aa073c0e3185230ac0f7885707362c7460684310bfa307c0378fc917f1038e0078c2a8163306c0588c9280cf00140338ddd06ba105c39b877d0f4a3944382959b0f2a1e742ea8677072a5ccc0b88ee081bb0cfc2a3406786ba037403340e18c3a46da002c00500a5037e1578dfc800b0d7407080df22f21c14162831b000a4b2a070c2a1053a0e5206fc5b901bb0aac3d440d98a8e1cda06bcb2f01ae010459540d7965e035c5918b270356242445b89170bfa48e206bcb270ee22cbc06c8b2501ba17f430e860b01ae2cac25185ed25461f2c489926315ea037c59686d71505037e058872a81bb2cbc06e90b9161903761cf91a702f103664d38b2e811b182428187a30bea1bbca0b9209120615ec2999587011a045c32082c30971035e59387710c16183c5958b25165217b456191b12ca1034e687811f1a2502f60ef81dd1de5029e78381db1f59029637996f681371eec6724097a292076c7a3406d862e556c18c401baaa24452008c223057e029420b801b2afe1d741b58363099608a409b91e3033e025c46b80112872551431787b101361ce444389b500da048204dd13b2ca648da036c1d107fd004604b954511ae029415f841706d6006c0cf91e306c604dc0cb84cb045203b43ae87b100da0a8c0538011017a11d487b401191a6140486890571f32026c00840a7814e234c2809120814f02f488b4097857e029420b83632afe08a400d8717012e01b2052c1850035025e15480968137404c87183a92241006e00d809b014a029c315940305e6034c06b80d9071e057206cc2bf0f4a105c2d986770b420574018944081af1e6c24640d38f2e1232053c01b013608a447d401b803602960b884ca8037006c052862b06da0594ac0971a814b0594ac9401ba4360afcb458aad2806034c00d862f0c56029a00dc2bf05e6500c556968b2436006c05286310192095c47d40d3857e5a2c90d80d18a0202f63dd8738803754bc00d80a58c5218ac12e401b80360294053c3d509861562052c62f134a034a00dc7a50f3a1c84052862f003606d2052c6610ab2335204ec5f10bde08e204dc40f2316060cabf408785961ce203ccf7b17f63b540e2847e80e30ed43028cae8043027466740199b1e39545864009803217a40f780a900121a642f7823900420024038833f15b6187a038c0090c3e0a8434c83b280431d3c010400983de006405485ef047201c4004874f003207bc05485ef047217a4010808300e301c42f4801903de02a42f78239009a2c741a680d10d461a7c26184df0d4a011c318879d0f321e5430687330e0a355c19f89b71bba01e404380df0bb2026c1938c90813717bc11c85e908c6599c36481ad01ca32445068b4a810f17a40448c71002501c62f4801903de02a42f7823900e2162c02f808300420ce402940838b16151a038c78d0e0a19ec4b885e9003207bc05485ef0472013458e834d00e21a8c26184df0d4a18c4023879d0f32183419f867d136e377403c80df0ed2167c1e8940b04fa0b9c053803280e3355c3c687050cf61f8c226801280cf0cfc02340098b16011c311800900cd013630485632b0e137200cc5e9009a013c30a833d091a01c400c807712e2020c3818582810701348d285e90c2a0cf4027848d00e2006430d80770d3219fc2fe8971013607bc04485f10ee20ed42c8808307ba)) (q (ReplayFast.packedGroup 6 0x88c05f874307da078c0e79082816310bc0d840a582ce02940b2814d08e2119411680ff0376088c91b80b103ea2f04059811d06aa1eec05f823b0d3618c466a857b013502ce1f693b7064e372c14f8195033d02c6232822d01fe48dc0dd843308de11c411684650f7602fc2f68c31211e41d48ea832f085d02962378471044600243ea874f20e9027e847908320ea0fb419a842e812b0504019406d82ca1e9422a84152b3a1d543ae806d0342187409a406d82ca56743ae875508aa027c959971f0f4a088c399820526fe036a030c48f0129015608580de80871ce48c381d6802308a400880a500c2010c312862b0c5e089c11180550d4a0a9c454944f0a3e02c40c2805f1a7a178c231801900d9004605280430c4a015400840a580861094317879d00aa1cdc03080430c4a18ac11382230d4a06740c3805f1a7a006423182a702ee324c05285e300db028c91b83d501fe17ac39f40618d4a18941118fc907e605e2021c043054e1a92021c06d0086189411181f300da088c09e822715b61d9c352862f0f3a015402186250c560ff43d28fc9059207ac1628279040606740c2820d26fe02cc548806103a908367e482c903d658fc39b82d901a5075639b94dd2a5e073c0ea420384461894315862f0406083427f82b32d0a0c6a101c2230c5e1cdc312862b07aa48dc07f85eb110e021c1078bbe83e705e42314043808601b61f986a48087015431796bf008608b43ce87970c4a18ac3178223044e00643b38adb058a1ee4911853100da0acc38889bd07aa130c34a4043845a1e743cb86250c5618bc1118227027a028c3b38adb0a6226f40f9819d030a010a0f9c22d246e5bdc1ea84c30be2181a085c9330a2e144474840f7801218ac312913a814700141ef40838dc603da01cc5f72bf657d201ac5912cf1001e36796aa800b1d3c002956b014600163a780050012001c06b80350f3a02fc108403580121cdc3ea80530c4608441f9839b0032118c84c847921f500163a780050d46001c06b879d006a1a945074005806a07bc1a6800701ae1f543a787370b16014c317800503e6283c3cb879b0d9227e201ac74f0012001c06b80350f3a00e41cd86210c4a084201cc00701ae020c01ac1ef00120d3439b96c1246a1f5431786230b1615fc029821107360a843b3805f0f2e1e6c15386c9059200e401a952f2b0e042a01cd2d32d961a14afa400784065a94b5d8971234a080c2328009067a18543ea813d129e1cdcb6084c3009e014c2c5857f0c4635fc14385df007254bc26f80072166442c8b58b13093e529a101d1a50107020c101421186f6420c23c90ec84071c143a787370cfe07bc2d583dc840301d463841ff8dae2b8c36c41fd968a07f40ff8b4303de30b43ff82f1167a17f44bb8b3e83ff1eec8d280d683fb1c040078b42812f025c7fd41d796be341c3028ce482b71e340eb40e18f7602d407081ef03fe2ea45d8815b0c32117c22c8ba303262dfc2ff86be81c31eec05a80e103fe2ea45d88b9902b618643b89717174503862a580e0816b02d402087bb177e07bc070cbb317362eac0d5890f114e4b5425184af191502d623280e1006603845d580b509922e6c0f781fe81c303840fe8fc9134e4c8c0c992390bfa1eec5d48b7f0d7e2e8a0fec9a701c207f41008b9d173e1dc430092f503de2e42100c0e1045a10c40fe86031f9208045bc806f03de02a2100c0e112be0bc449c41ff8f762efa0fecafb03fa2bf458280e10bda1dc449c87ab121222dcb2889a715f107f658282f103f9038602080e083fb1eec581415bae02038607087bb02b62edc31f87e305e200240f7858f0cfe00745ca80c704710386070815b88ca1eec5db807b047103860c987a10efa1eec5db80090f120bc42a58bad0c86038400e8aff025a2a6c7f9890f084608e40ad8b7a83e70d0ca278a0e83db161c057870e81e7088c05f406580ca3b2a053cb1901e6029a0f4c0532451056e31a815a83af1dec0f7834d097a198c34f879f0aee4b141be415f8eda2d245a6815f2c75069e03a848a82af1e8c38286ed0d0a0aec19a8d571186141c28489ef0636069c231827d02ad06666258169876a1e240b48c4905e2311c3b786dd134e31740048c3f188a49bc1a2416982d2469462541698f7630ca0a4c6a1049e555a055c0ab097104d63998208806703fc06a8c69006630940a4800905f208e2019c03317de0d6c07f877d0f1a1f8c1a685b30cfe1a7c00481ef0b1e342c11c80c71995019e211806681ab00cc5f7842300ce03fa019c0ff006603545dc4033993605a4488890f121220ec4269197006631a49f581d71a1603fc09a823f0cc504d615a86e5026a28e2019cc9b02d2243c42682cd006630941a983d90ad6066468541698f7605a46874033a53610942118bef00662ee4372877303d2213448787ab001203fa019c03301fd07a694d842317de10940ccc0ff1772326c0cc8c2503cb1e340d1c7050cf500ce64d8bb902d2243c4268199184a24248cb89111076342c0eb81a3006631a20ebc243056a4fac51c8467136505a6372877300121eaa019cc9b1222243c711884d03323094b0e934d02da05a4019823909f6084466541a397721e341b7826728460994a0889c7046a201c01681a30862075c63491370271075e3b983550012084a0ccc77306a60f649c2856b047e) (q (ReplayFast.packedGroup 6 0x3243ce87970e0e221a001c0a5036e022c04680a3000601fc02240a39f92028a037c43500dd008e0ee802280fb0cf4222406980fa01a2036d67700d9030607a833680171b3400540b587f6118a059c49b06d102ae37782550155016e2f786e30b2a0d543d5890f0b2e380431d8dc70436016a001c00318ad02960018b492dde33e2045c0a30082022a051c00319f102360018ce88117000c11c407f80064c8c67c40358b225012001c035000501361148102808708a436481ae806b00d47e48043009a319c16585450c1617dc01892c32e161c3452484db0aa6313c26691610be205a427e831e809b010c116804d0b2210c40db877108ba48e43b685fd0f0e04b41ac965500a322bc2de4043806a010467e4035806a01347e48043192a317c04d808717d5010e02681b70ee2010c8cc932480873f2401a822d089630ea01ac9a7009a04bc3b88fc918be180497a8169036e313c4af822b0d4e1b7405a8c6b03022f2c15693248007341c02680030a6a343c3b8803525ea335402180d30dde04bc63981b704a202d411584f919c9010e02680031a1e00d40978c731a0e14d43b892f519aa06dc12880b521fa293201acca5010e000c687804d0a6a2fd404d8c73006a10ec9a98bbf029a293201ac04d0006343c5fa809b18e6107c11480d30bda14d46838591036e1dc43b6878706a64c2c9848bbf0de20ca2001c0032cce000c6838591009a06dc3b88bf50bee48f40b88461194a014405a844f0eda0d4c18480c10c6e2164689400398e601340018087194a10d401a8d15000631cc02681b7194a010c3b6805f86b61df43d181b7014a1f8c3c6875107da184c2ce83d1036609dc13e83110d4a01fc50640438c6e341c2c8804d036e1dc4b82961319aa02d41178692806b000c3be87a31a0e01340db8035194a010c05a842d0f1619f402f876d08c64ffa02fc3ed0349010e01a8ca500061df463987a31a0e164402681b70ee21e2c33e804306b60fb48494043836e1db423196f0806b021c001cd0718e62fd402f8ca5008617dc01a8cd501463454001859d0452164402681b725d22efc9f58869011a4b24458808b03ae55c46088d1281470d54b2c886927d64ba45df4043800631cc5fa83551a0e01340db843118ca0c84141827d1a2a110c2e585fd01663392001c05f194a08a46398bf506aa17dc683804d036e010c8708ce5000610c463280b31a2a4f5429380a3177e19fc3a38d1281474f54ab8916f050627a438580a2800701340db85f706aa341c2c88771006a335490492cf029a100c43496591a2a0234700808b0006344c0c88623120d0236652822915de1e1c3b683f10efe020c689842b028a2efa02fcc7317ea0d542fb8d070b2201340db8771086a00d466a80d50eda017c3c087831a2a023406f92cf029a100c8cb80f70ef6344c43796dd1c8503de967816f24122fd43d185b3092e03ccb00814a81e7188cb32405f809a06dc3b88d070b2231cc06a876d0bee10d401a8cd50f1a017c046d0e1011a55bc3a9814a80bf01340db87711a0e164463980d50eda0d5421a85f7006a33540eb8ce500be02cc68a405f98e60d5421a85f70f46037c967814d02d6100c434808b1a26318c377877f03da017a06fc59d2ae1035621a93470f0e2ed442a40b38ee2232a01ac3551a0e01340db87712e0a00d40b9876d0f06053468a961b0aa9026e0a9815506aa1aac3548407249a56d2041c0750919013606a80f7194a035406f80f70106026c218804c8107088c30b8611006603cc318856f0af6020c66a409b81be088c05f80f719ca037c04d80ff006613cc08280b30bfa45ec1158a8311822efc3559227248a09440c08c73126e2fd2059c0df044603dc04d8033020a18c42c380330bda339468380b300b22a0c68a922700be1dfa082ccd50166132207fc2230bee18340b395fb0c6204c41a7409b8446026c3d185f70c1a185c0b395fb2c0a1d4c3ad83130c61026e65280ff0bda026c6188c730d06341a04dc16508aa026a07bd6ef01bf037c1ef8fc9163e4c8c0af40df8bda2d5402083de81ab035406f91a516bd037e2f680df2e06343a06ac0d52e625c0c04380df17ea31cc1aa82712e06343c683822518621e1cb1d8b7d086217f43a480b281bf021c22495f681ab03547e48b5e81ab2c7c06f876d01aa2d3206fd31d16bd0356b1d826b16bd030e1218080816756bc67240a3932a00ac0188755283e1af4ad6409f8d2e4afcae28b71132a508c258408787ea0802032c0c30b024572026c06508ca08b40518437009a006405987a511864d6405a800903de2f149848c1d181e242445b914101aa05c42fb8050809b0194232822d014610d4237846b08e2021c00481ef069a056c06f819918c231b44e188c31536242445b9141006617dc0a3804d013e10bc628860501ed037e0ad822d06c61fdc33980db8066047c03d8cf4810f08b423281bb06c64d3499e8673029a119491b80ff0f7602d40438a4c81671eec3b640a58f1a0b72032c0a508de11ac23880b30faa0024111908320ea0aac08289f301de081403281ac81670294059809b88ca08b40bd80ff0f76341c8c180e10446568c04d85ff045648da059c22d014a11ac2388465037610cc11682232b46026c23281bb0f7630c468380b317ea0d543b9822d246e57dc07f80d30bfe4b444658d148167) (ReplayFast.packedGroup 6 0x18c402982c1258a070410281c4800f0b0c11e80072af5010e0348039000a016c2fb853f0132015c03a804305520e92021c05b007201a40028057008602cc13380ad008d02ce22180290bee01ac12988ed0c61010e03995ef00f217dc38c9587027e0564133806b0976010a02bc443046e17dc29f800500e605c438c80232b0e0244471818d085e064403c91d700ae0b8c09f800702c61304021c043038102662fb84430586063c0cf825680d300e4002805b00e605c4011808700d20fb4048c08d08c501a62fb9587088600a40be8039000a016c039863100d221941cc406984aa093402985b9008e09fc10183a48087169c0b0403988860b0c02d87a302ce581410482070ea61da43ad8311047a00e4364835f0722010a01cc1670bee06b40d782ed0071016e3d1805b03c6059cb0287530ed21d6c399845b069e09f4403405b888600b409c4001812215ec2c090e10ed2172c2fb974314660004064809900b602cc0348767031a0e62059c0990ed257bc0dd82bd00ae08f40de817480b702442bd80a521c21d6c304805a8133092c127824d022d0246b628001934e140c30485390c2e28ccba185f70452061c0c1818529d602443178463003252ec0759125224e448c75e80011f1502463c686090b960244008810e812303040c48336811b003c0054081828a07742a6808a80570374120400badde3f24005401f9fe641140e68f3e8017002c3128172801746940b9860f0c3a007c04081ad271a06bc11687ad000a04143d0808d02f6023c74a80ef08fa069400585af0efa00ac048816f01ee19f4260812b0f6a175c17585a70151023e311808a811b05cc30e801f010204143d0808f011a188c106408d8f4208b40b9861d003e020430781ad271a06bc3d68005085e1df433e808c811f06b474a813501de07bc2d74081803e05cc30e8005045a37d40468099234a05cc1168df5003e183c30e800504021e849c68307010206c40478ded085e0e1c1c8800916b22b6410887bd10920caa04cd1a5003e08b40b987ad0c1e187410081050f4202649c683070362022c10a842f01da53f409395a8813305cc1168df5003e1874002808d801204aa01fc19906aa27fa00fc099045a05cc3d6861d040204143d0803f03de007c0da887d1a4e1e64046401f88a600fc8d28623040239c41df822d0f5a04143d0842f0efa18fc00f80b30126037411a409982e6188c1008e71045a1eb430e81050f42062c0c681090fde049404c812908a6039c3be863f01ae1e7a058d37f016107162d380a90a2e04fe7458a51038a072473b40d7846a04d409f40238046035a0e5c42f1a4d06ee21789f8834b06b474a95dc82630d8c09e40658e4a3222011c06500463bac0e48fb681af035c4be40ff81fe092411540d792622e4a05ec1fb04120012055c10d0115025e04b80bd1eaa0764809403b850200ec7fa81d91e8102360dd808b042a2f92040c1310629019601181cb03be3b8a02dc28500ca0094114924901921a1cb89808c808b1bbc12d82c08087088c0b3860d2bf6081c9bf85f70361001605591a50156035c58b804316ae2d3c3c38b4b0b22021c2fb8b0901122c840028b5b099e030c040890f160a08fc0d5842b2ce22cea002c0050156021c0218b570bee022459080d7162e2c241a9822916961dc45a786d7008a2d740d28839121e06ac59d92c925d207f458287c7056a012e33f871f2c7258fa022c77b0d2e09a495f92c9132a5882021c00504d6012c3bd805b16421e940558229083e011405f80830f2e010a02dc0ab045202fc1358b0901ae2c5c1a987730b82255c4ad8465169e1e1c02d8b3b04da2df45a5426d8bfa452ca97426b810e02aa06bc04d015702ac06b41a596ba2d3c3bc8b4a81571eec002400d87da108c3f0800d143256540558ba080db1e84307800f0349000e036800281bb037400141e583ca000a06dc0db0005099619e8002800b001400141e983d2000a0d1c1a30005019e033800282af055c001418f831e000a083c107000501f603e8002826f04dc001403f807e000a004c0090005013e027800284af5b2c0014251a4be000a06cc0d9000509262878002848f25c4001408f811e000a122d3bf000509062c18002846b120c00141ef83de000a03dc07b000508ce6f98002823304640014231aeee000a09fc13f000508be91280028457355c00142258e2648da10ec5ab000508661cb8002842f1b0c0014215ad62000a107c74f00050836acd8002840b1c4c3a542038e265d3a100cb1d000507d66c0800283e7207c00141eda46a000a0f5c9cd000507762ab800283af50ec00141d5a656000a0e7d461000506eeb87800283675b5c00141a5848a000a0c0c685000505ee93a800282f355ac00141738736000a0b7c655000501de03b800282d7270c00141699bee000a0b2c4bd0005057e42b800282b7187c001405380a6000a0aac34d0005052e8e58002828f1a7c00141458d32000a09ac729000504c63938002823b1c14001410b8e06000a082c701000503fe376800281ef1ba400140f58d46000a06fc3490005035619a800281a7161400140a58afe000a051c58b0005023638986f481171cdc001407fad0a364a022c16502e21c4c7e48b57169617b436b814d07be107c1148087017e012caf7877b036a011412081fc808b107c114808307f2)))) (q (q (ReplayFast.packedGroup 6 0xc005800d014a017c12e800d0016042c10e805f00ce001402081ef00121f5401084c300b604541c1805511f606e4205819680b7042c10e84c30f4a4dfc02d816d081a5774040823301161e54131405b804200143d282eb026204e4aca8113004e069402d405f8c4a004406887e1001a002c085862f043a05cc06d400b80060034005815f00121f5402f813126864d2a02fd52f0c36001404b8d2f0ebe024c03f400b8006003400580090faa186ca97805f00d2102c89d4069801a1f5400480050882029c113862f060e036202fc44f0279000e006800280a306b40f7813b004e18f40d288ed011501060068003001a028200bc1432cbd00363dd800d0076017a006c00d000a01ec0288fc90082017c60b8bd10ea6163c3ad8b8f19222f5c64b806918060d4c0008c89002e328431a94051321005e60186ef137a1a5c33f8017194501a6028804100be031460b400d80a23f240068041080a159a028c04100be17e400780510002001c036807b171e01a4036805f000e17f400780011912325c3d18ca3012a2f5c3f187510cfe163c5434095801e328c02f800102ba01b43c6807b171e00ec0028c89192e1e8c028836f06aa03f42178ca10ef6324426f867d2cb23fbc43480fa80d31e8c2aa852725a21764034867f19421d44435973717ad01ee020805f01e6001a036c05f000e003c020806d01e62e3a036c05f0076003c00c84630082422c64b8005180604b42fc8ffb0f4e36243c3805106b2490c4348e010b223242034c7a3029a176496c875117ad017e007800d0acd01160a692d8801b01140068051801e30f2006cfc90dae1704006805080b31c2c04f400d80823f242bd85fb001a18c406880110fc20162006c0411f921844ab785fd192217b402f8fc9192e0104002800d2626300c0a6834128b5017e7e4804100b3079c0a04045801e01142e086d700a3322464887251505011602095c9008201b4ab7800502a608945c78331149901060078c91008200843b885f10ace164c0228c0300a201a402c835100be0d742b6814102ee10fc65186a50c6e4d6c3c280bf1176206cae588a32c1d017e02c835100a201140208567004230f402f836100f6328495690cd1f2217f4002814d044604ec163806480f701042b3804500a201641a8805f0ec6300c2c980210be21dc421f92dd1946128cade92ed111a31dc36c8c8880bf300c2c98771004205040d5843f121e4bb4651405980d201440228c030082159c010805900bd01a60288045180601042b38593004210b40d5856d0282243c97d843f1945017e61e8359147628dc2f8877100be05340a98005044602fc0d78c97007e046c3c3832d103a128c257856d25ba328202fc4f10dae17ca02cc051008a300c02085670b26008427885f10ee24aa40a68f910ba2328445d843f0842328c9ad856c80a3011402085670042014402c8095223a328202cc0210082159c02280511806164c11d81ab029a243c16288dd0ada19b497d8ca280a32e3c60185f10ee230f41ac96ad099208ec1098005029a10c411195a300c9011601080410ace13c42f887710dae011461e8051171e498c15a891112121c54a968ca125a2328a028c0410ace164c01085f100a21f8c1f6835b0cfe49ec0638ca080a301042b380210282132402881770bfa089c05f80b700c901160208567004213c436b81f08083008400385fd0002010464885f10ee232240d581ff122212bc44b8ca10fd6131495f815c801b17ec21187a501722e84022800c80a305dc023403f8c7618e46d4821b1b8d008601f80510332017c0b88021269a303a010c0510332017c1da803f08c215e401d800500b22f843b98021268e1eec42a87c900121eaa02fc02108ca1eec02c807b0151016601087bb00a2019c0cc405180a2001401f80210f76002401d8223199602fc0d983b5195e0d143e589131536333c0d1878b00b2334a028c3fd007e00842328895076a1eec00480a90ee204bc2c886831996303c02f8be106aa466c3c1816b19a500fe00587bb0043014400296ef1902008411181230332091c00480870132010c01f8be1173610c40e3402180a20014b778c810246066401d8ccb0dae021c5f083b50ee60d5405480212ca6334c3d58779121d008604382690041014605980b5234a01440438be080a306643b9804d00d2303c06080070bfa0ed45e38787015216445da80508183332c04d80a8816b02d40078c80816b002c64040b382463f2464040a181aa10943d281810a3e4a6c15f80ff03e6095a04cc229009e5c4a015c0a5021600ac12240798d5204043ed80a080e31f540d940699346066202dc5d50115008e00281d3000a4d0c01140578f361e5c38388fa8087013c128403b8c1a001a01cc11d01aa02d40a5402d81c22e3a014c625000f02340038223088600b409c803903c2001c0008223088600a4b428005045200ec231878d002205fa01cc0070002088c22180292d0a001401685f70452061c0ce94170bc2178c09c86bb007218bc02b94b9008601c402a81db03a239e45498f0480af05243524043a9721564bab40398c5e04da003c443005217dc0008039000e0bdc066400780b600e422185f700860014011807302e258740488075000e09cc03480570d7607a42ee802d285a1e8c2ea83a480af001403985f70e3200042ef95ef00f2) (ReplayFast.packedGroup 6 0x446bf400f83de0036075802f001a048c07680130dae003c03c87730f56242445b890f01920d5403680730b2a0d14ac2807500d600d496880e2806b01b400681230192064c06584090009003e0178013001a048c075800f01d2032c06c803500fe02e404d80ab013e1dcc98485950bfe371201ac00d0246004c00780e901b2032c0db80eb005e08a405f86d708ca0ad401e87ab1212465c203814d006a02bc0598095016e00fc0d44035801a08a40258097011200d431a863700be01640494035806a08e2025c8b7001a11942ca8345019a020406a80ad007e501201ec6d70e7a1dcc05a809701021bec6cf402f81d6003c017809d004100be0068123002603a406c80cb009a03b436b80e7005e17b404a80970136022404282b50f0e030c02f866d012659643e38839009500be00980e7001a048c07480d9019603b436b8239007a01740228031018e165437d84f30cda0ad4359802e809b03b407580730bda0132076c00d0856559c00740eb8076003a065c0cb001a11241108611041503a6138800c811b00340044023811a008a073c08d189901960468064805b02340164039811a00e206dc08d01b500ce046803281cb02340ab4019811a0062071c08d01d10176046805c81c3023448540dd811a140206cc08d1141035e04696e681ab023453c40cd811a29f2064c08d1701031e0468c18818b023465140c1811a300a05dc08d178902e60468c60816f023466e40b5811a2fb2059c08d156902be0468ab0815b023460940ab811a3142054c08d1879029e0468c9681430234644409f811a2ffa04dc08d18d1025e0468bee812b023467f4093811a3432044c08d184902160468cde810302345f1407f811a2f3203dc08d17ad01e60468b6280eb02345d24073811a2ee2036c08d176501ae0468bbc80d302346364067811a340a031c08d19c1017e0468d0a80b702346504057811a2f9a02ac08d192101360468baa808b023462c403d811a3362018c08d19d500be0468cf6804f009c38c819500e5009e0c381a1014d00760a287e28027021c006400f804e0034003822900225c4c0178773010e17f42fb80890002003c0098b8118b23184628801d18da18d4121810311422ffc01a886e803b1644043877b0efe154c4658a872e962282009c00d000e08a40089713005e1dcc2fe8001001e00141aa8013174a2ecc5d588cb0b222ef43bf801d0c6a22d40268192802700bc0088012805f0034114801101065c4c04380070c4617f42fb8089001e00146268bed179a2d8c5f38591005e021427e9527020601d45e2803d116a18d45f8402f801a021c0028909232e490c0818bc480270ad436d800d0452020c2149713000e188c2fe85f70112000400780050206069c03a813d086200c4b218869116200bc0098ceb19b21dfc01e8cf710a60082017c00d0452020c00386230bfa17dc007802f0be2008401e8d03145e038a01ec5f700d6241c35081910b8d00c69f58431034d00be1aa8747048612dc33f886f004235fc8cb80452319009e00680110452020c214800f189a00bc002823919fe5b9c0138cdf2a5e0034041841f18d210a45f78355119634343bf8d0b0c6a22d40998c24804f0034114800f005e02fc0088083083e31a42148bef06aa33fcb8985210472009c018814d077e064496c8869248a1de448a8d0d03561dfc01084bf2e9100c60068083083e31a415a842917de0d5436b8005006210c403a93eb2c8621a4b2987790af634342e3878b0efe1e642d88d0a8063069c006402f800a1704007800d04520044b898083083e10a401786d7023e31340188c61179a31645048a0518da18049b792f50bda1dfc52687ab0aa605440a78911121e242441d88a72cb222dc2d6835722f60dc435880788063054c0188bed17ce1804526403182a631341aa92d9013621a40098ceb0efe4dbcac28cf6805f2d8c5c0809b175500ae123802a804f4d0c09c9595005e009c018800d02aa18f40e78049007a0c1c181815b09ba08643178629034900f6018800d0272055431e8049022204f43c68011079a0a7c352803c80930294045403d827200c400681550c7a073c013959526861f540d24031809a04f2012c2290265008e231842f02fe09842134017844606ca008c7d5002e00443ce802301161e5c3cd815500a6028c31181ef009e0fdc00386c90006075c0dd4023841e005e3ea800d002e008c00683f5002e004420f88fb015e0092011c3f507f20fc43cd879700221e7401282c10c6202bc47d86cb0a6e10ac24080bb01f206b40fc84530cee0e3200bc00d00220fc41fc83f5002e290c07888fb0c4611ec1058022802f015c00683f507f20fc43cd879700421e744438025002e015426184bb0062012435c803d2aae145412f80ad0c4d0126962800d0246397200bc79d002236cc28b85110c4e03947968017007a1ccc364812100c602aa01ece6d0e3e384200bc5111e5a012428b8627007a36cc25485a7021a3b2c0c586c90242179c73680171c21015e00683f50022120402b405587261c7c38e90fe808314b4001c00d0082057c0058003002203443f081f501b5000e00180050082002c006805b268607bc00487d5014a07d40108af70986041c02a83830386181a02dc0030082002c3d2800d00b604c409c84190c7a1af40b4405b800a00243ea8ade8083)) (q (ReplayFast.packedGroup 5 0x6ac4849197002a599c000803b0152028400284ef002600b46de9243018a00740604015801a015407080dd00ca088c0384013801a599c0db80e4801701ec003c00d0012002c002803b002600340038265003201f2009c00d000e0dbc0f280da80170034005801f011618a4006801f001607b40068015000e004c1dd83b9003e08ba009c015036e5654009800d0036007c0db8007004a008c0f580272699008e0068022804b003400d80a5002a06dc003929b004a00e49c681d4804b003400d80a301a6007c005817913f1006e006801b003f003410740158022005200dc00b01150066006800700160fbc029808a802b004c006801b002a06dc003800b06de006404580d3004e075c9a681790161006600380190029006e0068015036e002c00d802b004a007c0458027801a02943af4025801a08c4003401f8016005400d802b000e0dbc30e80bd003e06fc227842e803f00340eb401b800e006618383ca802b005400c861d004900660068015003209941b7832f003610bcadf401b95ee113c00340158032005431280270c56006c0c1801e803300340058179003100ae006862d0115006600c8025804e238a00cc00d0016023a009c025000f0034005836f001200440038265045209141288077010601240099741003200143af802680330064006800b0022001c114825106de01dc132801303ee06dcba08083031a02643ea8009113a350200cc00d0012001c00587d504520044041836f00ee004c0c882512e820634177800d04ca08a45678465043e205c43c87bc8027003404c82290faa05540048013003245fc02840198452480a009c005027a1102003c00d0016004c3ea80190006001c0b88623042e179200cc00d0032008e005836f03ae10ba00cc00d001600443ea80410046088c0bc80d1002a024400c8966804700343ea80410012008c0488019224d008e006800b03ae003400587d5002e00ec1b788fb002207bc0049115211e11dc032913b0c46022caee80371a4d002e00680f500a60034004800b0faa09943ce836f028e02649fa8ad9028a0b4401584df01ea091c0aa81ef0452119402384c30f321e543648733019e096474c8d410d6a2b5492e400b80560dbc017800d004603d4352815503de00243ce87d5008e002c3cc87950d92084406f81ca8047003407a86a5028e0554004879d007617dc0038005042204d403080470f321e5430986c901be56fc57b819b004500be006802b028e0034050867f00b6029c004814515362324062402b86de00ac00680010216055407a802f0d4a005c023800302321e643ca842f0d9221f2015c00d005500be35280be8027) (q (ReplayFast.packedGroup 2 0x600680030bee0004004802900220052001c00d0002003c010808d0066002c018800300221f540228013000a088c00ac20f0421004e300806e8017003c010808d001a00040d5890f114e1dc406b803300061f542d484a3095e05940348067025e5c5c002801700c5000600681ef001a008400580550dc6) (ReplayFast.packedGroup 1 0x1000a001c02b4001800a001c0008003001a00241238043009e02d405d84310106107cb1d807e800b021c00040038452)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33418 : (runProg 6 (evenMask 217) (s33418,get4 s33418 0) p33418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h62 h63 h64 h78 h87 h108 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2285 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2287 108) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,Z7266,(R u1 Z4 1)⟩,⟨Z750,Z4406,Z750,Z750⟩,⟨(R (R Z1469 u30 30) u61 61),Z5431,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2414,Z6452,Z2414,Z2414⟩⟩,⟨⟨Z175,Z3641,Z7438,Z175⟩,⟨Z958,(R (R Z4553 u106 106) u107 107),Z958,Z958⟩,⟨Z1643,(R Z5597 u63 63),Z1643,Z1643⟩,⟨Z2667,Z6727,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z396 1),Z3854,Z7663,(R u1 Z396 1)⟩,⟨(R u87 Z1158 87),Z4915,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1909 117),(R Z5802 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),Z6924,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z651,Z4176,Z651,Z651⟩,⟨Z1320,(R Z5114 u63 63),Z1320,Z1320⟩,⟨(R u112 Z2065 112),Z6186,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z7107,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3488,Z7299,(R u65 Z25 65)⟩,⟨(R u78 Z787 78),(R Z4436 u107 107),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1531,Z5483,Z1531,Z1531⟩,⟨(R u112 Z2484 112),Z6502,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3696,Z7464,(R Z250 u14 14)⟩,⟨(R u68 Z1004 68),(R Z4589 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1706,(R Z5642 u63 63),Z1706,Z1706⟩,⟨(R u124 Z2707 124),(R Z6783 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3926,Z7727,(R Z461 u14 14)⟩,⟨(R u87 Z1181 87),(R Z4978 u63 63),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1957,Z5970,Z1957,Z1957⟩,⟨Z2878,Z6956,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z694 78),(R Z4280 u107 107),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1344,Z5142,Z1344,Z1344⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6253 u30 30),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7177,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3546,(R Z7353 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z873,Z4472,Z873,Z873⟩,⟨Z1583,(R Z5522 u106 106),Z1583,Z1583⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6553 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z316,Z3741,(R Z7522 u30 30),Z316⟩,⟨(R u117 Z1059 117),Z4632,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1763 u106 106),(R Z5676 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2743 117),Z6852,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4080,Z7773,(R u4 Z548 4)⟩,⟨Z1219,Z5007,Z1219,Z1219⟩,⟨Z1995,Z6038,Z1995,Z1995⟩,⟨(R u57 Z2918 57),(R Z6998 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z710,(R Z4332 u106 106),Z710,Z710⟩,⟨Z1381,Z5315,Z1381,Z1381⟩,⟨Z2295,Z6322,Z2295,Z2295⟩,⟨Z3319,Z7199,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3586,Z7411,(R u4 Z149 4)⟩,⟨Z913,(R Z4513 u106 106),Z913,Z913⟩,⟨(R u87 Z1599 87),(R (R Z5558 u63 63) u107 107),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2610,Z6638,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z352 4),Z3794,Z7602,(R u4 Z352 4)⟩,⟨Z1110,Z4696,Z1110,Z1110⟩,⟨(R u4 Z1822 4),(R Z5742 u63 63),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),Z6901,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4130,Z7827,(R u78 Z626 78)⟩,⟨(R u121 Z1271 121),Z5073,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2023,Z6110,Z2023,Z2023⟩,⟨(R u121 Z2940 121),Z7047,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z728,Z4372,Z728,Z728⟩,⟨Z1415,(R Z5362 u63 63),Z1415,Z1415⟩,⟨Z2344,Z6386,Z2344,Z2344⟩,⟨Z3376,Z7236,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,Z7275,(R u1 Z10 1)⟩,⟨Z754,(R Z4419 u63 63),Z754,Z754⟩,⟨(R Z1473 u61 61),(R Z5445 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 Z2429 112),Z6458,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u1 Z187 1),Z3651,(R Z7444 u30 30),(R u1 Z187 1)⟩,⟨(R u4 Z973 4),(R Z4558 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1656 u128 128),(R Z5607 u63 63),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2678,Z6740,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z3873,Z7676,(R u65 Z418 65)⟩,⟨(R u87 Z1164 87),(R Z4951 u63 63),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1917 117),Z5823,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),Z6929,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4188 u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1327,(R Z5118 u107 107),Z1327,Z1327⟩,⟨Z2072,Z6197,Z2072,Z2072⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7124,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7304,(R u65 Z29 65)⟩,⟨(R u112 (R u78 Z800 78) 112),Z4445,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u78 Z1538 78),Z5495,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6520,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3712,Z7470,(R u78 Z262 78)⟩,⟨(R u68 Z1012 68),(R Z4600 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1723,(R Z5654 u107 107),Z1723,Z1723⟩,⟨(R u53 Z2724 53),Z6790,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z3954,(R Z7738 u30 30),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1205 u23 23),(R Z4982 u107 107),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1968,Z5986,Z1968,Z1968⟩,⟨Z2898,Z6969,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z698 78),Z4296,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1349,(R Z5153 u106 106),Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z6277,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7181,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3551,Z7362,(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,(R Z4477 u107 107),Z888,Z888⟩,⟨(R u87 Z1587 87),Z5528,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨Z2573,(R Z6562 u30 30),Z2573,Z2573⟩⟩,⟨⟨(R u87 Z323 87),Z3763,Z7531,(R u87 Z323 87)⟩,⟨(R u117 Z1067 117),(R Z4645 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1773,Z5683,Z1773,Z1773⟩,⟨(R u117 Z2748 117),Z6861,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4088 u107 107),Z7791,(R u4 Z560 4)⟩,⟨Z1224,(R Z5017 u106 106),Z1224,Z1224⟩,⟨Z2005,Z6050,Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z7006,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z714,Z4338,Z714,Z714⟩,⟨Z1387,Z5332,Z1387,Z1387⟩,⟨Z2308,Z6334,Z2308,Z2308⟩,⟨Z3331,(R Z7205 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,Z7419,(R u4 Z154 4)⟩,⟨Z917,Z4521,Z917,Z917⟩,⟨Z1612,(R Z5565 u63 63),Z1612,Z1612⟩,⟨Z2621,Z6662,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z366 68),Z3801,Z7634,(R u68 Z366 68)⟩,⟨Z1117,(R Z4708 u63 63),Z1117,Z1117⟩,⟨(R u4 Z1834 4),(R (R Z5757 u106 106) u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2780 117),(R Z6907 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4138,Z7840,(R u78 Z631 78)⟩,⟨(R u121 Z1279 121),Z5090,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2027,Z6126,Z2027,Z2027⟩,⟨(R u121 Z2944 121),Z7057,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z736,(R Z4382 u106 106),Z736,Z736⟩,⟨(R Z1420 u60 60),(R Z5382 u107 107),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2348,Z6406,Z2348,Z2348⟩,⟨Z3385,Z7245,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,Z7281,(R u1 Z15 1)⟩,⟨Z758,Z4424,Z758,Z758⟩,⟨Z1495,Z5460,Z1495,Z1495⟩,⟨(R u112 Z2436 112),Z6472,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3677,(R Z7450 u30 30),(R u65 Z208 65)⟩,⟨(R u4 Z982 4),(R Z4569 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),(R (R Z5616 u63 63) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u60 60),Z6758,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R Z7688 u30 30),(R u65 Z427 65)⟩,⟨(R u87 Z1172 87),Z4960,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1935,(R Z5856 u63 63),Z1935,Z1935⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6936 u30 30),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4261,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1331,Z5127,Z1331,Z1331⟩,⟨(R u57 Z2086 57),Z6210,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3038 121),Z7142,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,Z7325,(R u65 Z33 65)⟩,⟨Z833,Z4452,Z833,Z833⟩,⟨Z1553,(R Z5505 u63 63),Z1553,Z1553⟩,⟨(R (R u112 Z2504 112) u128 128),(R Z6534 u30 30),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R u78 Z274 78),Z3719,Z7477,(R u78 Z274 78)⟩,⟨Z1018,(R (R Z4617 u63 63) u107 107),Z1018,Z1018⟩,⟨Z1734,(R (R Z5663 u106 106) u107 107),Z1734,Z1734⟩,⟨(R u53 Z2735 53),Z6821,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z515,Z4062,(R Z7751 u30 30),Z515⟩,⟨(R u87 Z1210 87),Z4991,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1973,Z5998,Z1973,Z1973⟩,⟨(R Z2907 u128 128),Z6979,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4312 u63 63),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1364,(R Z5161 u107 107),Z1364,Z1364⟩,⟨Z2161,Z6294,Z2161,Z2161⟩,⟨(R Z3258 u128 128),Z7190,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3569,Z7373,(R u68 (R u65 Z115 65) 68)⟩,⟨Z895,Z4489,Z895,Z895⟩,⟨Z1591,(R Z5541 u63 63),Z1591,Z1591⟩,⟨Z2585,Z6592,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z335 4),Z3780,Z7561,(R u4 Z335 4)⟩,⟨(R Z1097 u30 30),Z4674,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1788,Z5698,Z1788,Z1788⟩,⟨(R u117 Z2752 117),Z6872,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z614,Z4098,Z7801,Z614⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨Z2012,Z6060,Z2012,Z2012⟩,⟨(R u121 Z2932 121),Z7023,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z718,Z4352,Z718,Z718⟩,⟨Z1391,(R Z5342 u106 106),Z1391,Z1391⟩,⟨(R Z2320 u61 61),Z6342,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,Z7425,(R u4 Z158 4)⟩,⟨(R Z942 u23 23),Z4536,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u64 Z1616 64),(R Z5580 u63 63),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2635,Z6690,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z373 68),Z3823,Z7641,(R u68 Z373 68)⟩,⟨Z1122,(R Z4720 u63 63),Z1122,Z1122⟩,⟨(R u53 Z1879 53),(R Z5764 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),Z6911,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4154 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1296,Z5096,Z1296,Z1296⟩,⟨Z2033,Z6142,Z2033,Z2033⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7072 u30 30),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z742,(R Z4388 u107 107),Z742,Z742⟩,⟨(R u124 Z1427 124),(R Z5407 u63 63),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u62 Z2365 62),Z6414,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,(R Z7251 u30 30),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,Z7295,(R u65 Z21 65)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4430 u106 106),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1499,(R (R Z5472 u63 63) u106 106),Z1499,Z1499⟩,⟨Z2447,(R Z6493 u30 30),Z2447,Z2447⟩⟩,⟨⟨(R u65 Z219 65),Z3686,Z7457,(R u65 Z219 65)⟩,⟨(R u4 Z989 4),(R (R Z4585 u63 63) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1694 65),Z5626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2697 124),Z6775,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z436,Z3887,(R Z7695 u30 30),Z436⟩,⟨(R u87 Z1177 87),Z4967,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1945,Z5954,Z1945,Z1945⟩,⟨(R u64 Z2873 64),Z6940,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4272,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1338,Z5134,Z1338,Z1338⟩,⟨(R u57 Z2100 57),Z6224,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7167,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3530,Z7339,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),(R Z4466 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1565,Z5516,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z304 u23 23),Z3735,(R Z7491 u30 30),(R Z304 u23 23)⟩,⟨(R u53 Z1043 53),Z4625,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1744,(R Z5668 u106 106),Z1744,Z1744⟩,⟨(R u117 Z2739 117),Z6831,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4070,(R Z7757 u30 30),(R (R Z541 u76 76) u107 107)⟩,⟨(R u87 Z1215 87),Z4996,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1977,Z6018,Z1977,Z1977⟩,⟨(R Z2911 u128 128),Z6989,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z706,Z4320,Z706,Z706⟩,⟨Z1373,(R Z5171 u63 63),Z1373,Z1373⟩,⟨Z2209,(R Z6309 u30 30),Z2209,Z2209⟩,⟨Z3263,Z7194,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3579,Z7399,(R u4 Z144 4)⟩,⟨Z903,(R Z4509 u63 63),Z903,Z903⟩,⟨Z1595,(R (R Z5550 u63 63) u106 106),Z1595,Z1595⟩,⟨Z2602,Z6614,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z345 4),Z3786,Z7576,(R u4 Z345 4)⟩,⟨Z1104,(R Z4689 u63 63),Z1104,Z1104⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5716 u63 63) u106 106),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u53 Z2756 53),Z6886,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4118 u63 63),Z7813,(R Z620 u14 14)⟩,⟨(R u57 Z1248 57),Z5042,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2018,Z6074,Z2018,Z2018⟩,⟨(R u121 Z2936 121),Z7037,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z722,(R Z4367 u63 63),Z722,Z722⟩,⟨Z1395,Z5352,Z1395,Z1395⟩,⟨Z2334,(R Z6361 u30 30),Z2334,Z2334⟩,⟨Z3359,Z7230,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3633,Z7432,(R u68 Z164 68)⟩,⟨(R u87 Z950 87),(R Z4549 u63 63),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u64 Z1626 64),Z5590,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2661,Z6715,Z2661,Z2661⟩⟩,⟨⟨Z384,Z3837,(R Z7650 u30 30),Z384⟩,⟨Z1126,Z4910,Z1126,Z1126⟩,⟨(R u117 Z1900 117),(R (R Z5785 u63 63) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2807 53),Z6917,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z640,Z4166,Z640,Z640⟩,⟨(R Z1313 u30 30),(R Z5105 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2056 u48 48),Z6170,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2956 57),Z7078,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z746,Z4398,Z746,Z746⟩,⟨(R u124 Z1438 124),Z5425,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u78 Z2383 78),Z6428,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3420,Z7259,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3428,Z7268,(R u1 Z6 1)⟩,⟨Z751,Z4408,Z751,Z751⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5442 u63 63),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2416,(R Z6453 u30 30),Z2416,Z2416⟩⟩,⟨⟨(R u1 Z176 1),Z3642,Z7440,(R u1 Z176 1)⟩,⟨(R u87 Z961 87),(R (R Z4554 u106 106) u107 107),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1649,(R Z5598 u106 106),Z1649,Z1649⟩,⟨Z2669,Z6728,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z398 1),Z3861,Z7665,(R u1 Z398 1)⟩,⟨(R u87 Z1160 87),Z4917,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1911 117),(R (R Z5806 u63 63) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2835 117),Z6925,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4185 u63 63),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1322,Z5115,Z1322,Z1322⟩,⟨Z2066,Z6190,Z2066,Z2066⟩,⟨(R u57 Z3013 57),Z7112,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,Z7300,(R u65 Z26 65)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4437,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u78 Z1532 78),Z5484,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6508,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩⟩,⟨⟨Z251,Z3707,Z7465,Z251⟩,⟨(R u68 Z1006 68),(R Z4590 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,(R Z5646 u63 63),Z1712,Z1712⟩,⟨(R u124 Z2710 124),Z6785,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3934 u106 106),(R Z7733 u30 30),(R Z462 u14 14)⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u64 Z2879 64),Z6957,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4281,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1346,Z5144,Z1346,Z1346⟩,⟨Z2141,(R Z6254 u30 30),Z2141,Z2141⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7178 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3547,(R Z7356 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z882,(R Z4473 u106 106),Z882,Z882⟩,⟨(R u87 Z1584 87),(R Z5523 u107 107),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u87 Z317 87),Z3749,(R Z7525 u30 30),(R u87 Z317 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4633,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5679 u63 63) u107 107),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u117 Z2744 117),Z6853,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4082 u106 106),Z7779,(R u4 Z551 4)⟩,⟨Z1221,Z5008,Z1221,Z1221⟩,⟨Z1998,Z6042,Z1998,Z1998⟩,⟨(R u57 Z2920 57),(R Z6999 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z711,(R Z4334 u107 107),Z711,Z711⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨Z2296,Z6326,Z2296,Z2296⟩,⟨Z3321,Z7200,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3587,Z7412,(R u4 Z150 4)⟩,⟨Z914,(R Z4514 u106 106),Z914,Z914⟩,⟨Z1602,Z5560,Z1602,Z1602⟩,⟨Z2611,Z6642,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z353 4),Z3795,Z7627,(R u4 Z353 4)⟩,⟨Z1113,(R Z4705 u63 63),Z1113,Z1113⟩,⟨(R u4 Z1825 4),(R Z5746 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6902,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z627 78),Z4133,Z7828,(R u78 Z627 78)⟩,⟨(R u121 Z1274 121),(R Z5087 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,⟨(R u121 Z2941 121),Z7050,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z731,Z4376,Z731,Z731⟩,⟨(R Z1416 u60 60),(R Z5372 u63 63),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨Z2345,Z6390,Z2345,Z2345⟩,⟨Z3380,(R Z7238 u30 30),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,Z7276,(R u1 Z12 1)⟩,⟨Z755,(R Z4420 u63 63),Z755,Z755⟩,⟨Z1476,Z5446,Z1476,Z1476⟩,⟨(R u112 Z2430 112),Z6462,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3671,(R Z7445 u30 30),(R u65 Z202 65)⟩,⟨(R u4 Z976 4),(R Z4560 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1657 u128 128),(R (R Z5608 u106 106) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2679,Z6749,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z421 65),Z3874,Z7682,(R u65 Z421 65)⟩,⟨(R u87 Z1165 87),Z4952,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1919,(R Z5827 u63 63),Z1919,Z1919⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6933,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4254,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1328,Z5119,Z1328,Z1328⟩,⟨(R u112 Z2076 112),Z6202,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7128 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7305,(R u65 Z30 65)⟩,⟨(R u112 Z804 112),Z4446,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u78 Z1540 78),(R Z5498 u63 63),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6524,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3713,Z7471,(R u78 Z263 78)⟩,⟨(R u68 Z1013 68),(R Z4604 u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1724,Z5655,Z1724,Z1724⟩,⟨(R u53 Z2725 53),Z6791,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z493,(R Z3970 u63 63),(R Z7742 u30 30),Z493⟩,⟨(R Z1207 u23 23),Z4983,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1969,(R Z5989 u30 30),Z1969,Z1969⟩,⟨Z2901,Z6973,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z699 78),Z4300,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1351,(R (R Z5156 u63 63) u106 106),Z1351,Z1351⟩,⟨(R Z2158 u44 44),Z6278,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z7182,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3563,Z7364,(R u4 (R u1 Z90 1) 4)⟩,⟨Z891,(R Z4480 u107 107),Z891,Z891⟩,⟨(R u87 Z1588 87),(R Z5531 u63 63),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2576,(R Z6564 u30 30),Z2576,Z2576⟩⟩,⟨⟨(R u87 Z327 87),Z3775,Z7535,(R u87 Z327 87)⟩,⟨(R u117 Z1069 117),(R Z4646 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1776,(R Z5686 u63 63),Z1776,Z1776⟩,⟨(R u117 Z2749 117),Z6865,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4090,Z7794,(R u4 Z563 4)⟩,⟨Z1226,(R (R Z5020 u63 63) u106 106),Z1226,Z1226⟩,⟨Z2007,Z6052,Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z7012,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z715,Z4340,Z715,Z715⟩,⟨Z1388,Z5336,Z1388,Z1388⟩,⟨(R Z2316 u61 61),Z6336,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,Z7212,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3594,Z7421,(R u4 Z155 4)⟩,⟨(R Z938 u23 23),Z4524,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u64 Z1613 64),Z5573,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2622,Z6666,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z367 68),Z3803,Z7637,(R u68 Z367 68)⟩,⟨Z1118,(R Z4717 u63 63),Z1118,Z1118⟩,⟨(R u4 Z1837 4),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2782 117),Z6908,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4141,Z7849,(R u78 Z632 78)⟩,⟨(R u121 Z1280 121),Z5091,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2028,(R Z6129 u30 30),Z2028,Z2028⟩,⟨(R u121 Z2945 121),Z7069,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,(R Z4384 u106 106),Z737,Z737⟩,⟨Z1421,(R Z5386 u107 107),Z1421,Z1421⟩,⟨Z2353,(R Z6409 u30 30),Z2353,Z2353⟩,⟨Z3386,Z7246,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,Z7287,(R u1 Z16 1)⟩,⟨Z766,Z4425,Z766,Z766⟩,⟨Z1496,(R Z5463 u63 63),Z1496,Z1496⟩,⟨(R u112 Z2437 112),Z6478,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3682,(R Z7451 u30 30),(R u65 Z212 65)⟩,⟨(R u4 Z984 4),(R Z4573 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1680,(R Z5619 u107 107),Z1680,Z1680⟩,⟨(R Z2692 u60 60),Z6760,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R Z7691 u30 30),(R u65 Z428 65)⟩,⟨(R u87 Z1174 87),Z4961,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1937,(R Z5859 u63 63),Z1937,Z1937⟩,⟨Z2859,Z6937,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z687 78),Z4262,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1335,(R Z5129 u107 107),Z1335,Z1335⟩,⟨(R u57 Z2089 57),Z6212,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3040 121),Z7156,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7332,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4454,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1554,Z5509,Z1554,Z1554⟩,⟨Z2507,(R Z6537 u30 30),Z2507,Z2507⟩⟩,⟨⟨Z277,Z3721,Z7483,Z277⟩,⟨Z1023,(R (R Z4618 u63 63) u107 107),Z1023,Z1023⟩,⟨Z1735,(R Z5664 u106 106),Z1735,Z1735⟩,⟨(R (R u53 Z2736 53) u61 61),Z6823,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z517,Z4066,(R Z7752 u30 30),Z517⟩,⟨(R u87 Z1211 87),(R Z4992 u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨Z2908,Z6980,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z703 78),Z4314,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1367,(R (R Z5164 u63 63) u107 107),Z1367,Z1367⟩,⟨(R Z2162 u44 44),Z6298,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3259 u128 128),Z7191,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,Z7384,(R u68 (R u65 Z116 65) 68)⟩,⟨Z897,Z4496,Z897,Z897⟩,⟨Z1592,(R Z5543 u106 106),Z1592,Z1592⟩,⟨Z2598,Z6594,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z339 4),Z3782,Z7562,(R u4 Z339 4)⟩,⟨(R Z1098 u30 30),Z4676,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1789,(R Z5701 u63 63),Z1789,Z1789⟩,⟨Z2753,Z6878,Z2753,Z2753⟩⟩,⟨⟨Z615,Z4104,Z7805,Z615⟩,⟨(R u57 Z1239 57),Z5031,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2013,(R Z6061 u30 30),Z2013,Z2013⟩,⟨(R u121 Z2933 121),Z7025,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z719,Z4356,Z719,Z719⟩,⟨Z1392,Z5344,Z1392,Z1392⟩,⟨(R Z2321 u61 61),Z6350,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7221,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3620,Z7428,(R u68 Z159 68)⟩,⟨(R u87 Z944 87),Z4537,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1623,(R Z5583 u63 63),Z1623,Z1623⟩,⟨Z2639,Z6694,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z377 68),Z3830,(R Z7646 u30 30),(R u68 Z377 68)⟩,⟨Z1123,Z4906,Z1123,Z1123⟩,⟨(R u53 Z1885 53),(R (R Z5767 u63 63) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),Z6913,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z637,(R Z4156 u107 107),Z637,Z637⟩,⟨Z1302,Z5097,Z1302,Z1302⟩,⟨Z2042,Z6154,Z2042,Z2042⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7074,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z743,Z4389,Z743,Z743⟩,⟨(R u124 Z1429 124),(R Z5411 u63 63),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6418,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3413,(R Z7253 u30 30),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3477,Z7296,(R u65 Z22 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z4432 u106 106),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1527,(R Z5477 u107 107),Z1527,Z1527⟩,⟨(R Z2453 u107 107),(R Z6494 u30 30),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z225,Z3690,Z7458,Z225⟩,⟨(R u4 Z990 4),(R (R Z4586 u63 63) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),(R Z5631 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,Z6780,Z2699,Z2699⟩⟩,⟨⟨Z440,Z3891,Z7699,Z440⟩,⟨(R u87 Z1178 87),Z4971,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨(R u64 Z2874 64),Z6942,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4274 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1339,(R Z5137 u63 63),Z1339,Z1339⟩,⟨(R u57 Z2102 57),Z6226,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7173,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,Z7341,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),(R Z4467 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1580,Z5517,Z1580,Z1580⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6544 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z306 u23 23),Z3737,Z7508,(R Z306 u23 23)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4626,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5671 u63 63) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u117 Z2740 117),Z6833,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4072,(R Z7763 u30 30),(R (R Z543 u76 76) u107 107)⟩,⟨(R u87 Z1216 87),(R Z5001 u63 63),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1982,Z6022,Z1982,Z1982⟩,⟨(R u57 Z2914 57),(R Z6992 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z707,Z4324,Z707,Z707⟩,⟨Z1375,(R Z5182 u63 63),Z1375,Z1375⟩,⟨(R Z2210 u44 44),(R Z6310 u30 30),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7195,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3581,(R Z7401 u30 30),(R u4 Z145 4)⟩,⟨Z905,(R Z4510 u63 63),Z905,Z905⟩,⟨(R u87 Z1596 87),(R Z5551 u107 107),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2607,Z6618,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z346 4),Z3789,Z7582,(R u4 Z346 4)⟩,⟨Z1105,(R Z4690 u63 63),Z1105,Z1105⟩,⟨(R Z1814 u100 100),(R Z5717 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u53 Z2757 53),Z6889,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4119 u63 63),Z7819,(R Z621 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5046 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2020,Z6078,Z2020,Z2020⟩,⟨(R u121 Z2937 121),Z7038,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z723,(R Z4368 u63 63),Z723,Z723⟩,⟨Z1396,(R Z5353 u106 106),Z1396,Z1396⟩,⟨Z2336,(R Z6362 u30 30),Z2336,Z2336⟩,⟨Z3372,Z7232,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,(R Z7434 u30 30),(R u68 Z166 68)⟩,⟨Z952,(R Z4550 u63 63),Z952,Z952⟩,⟨Z1633,Z5592,Z1633,Z1633⟩,⟨Z2663,Z6716,Z2663,Z2663⟩⟩,⟨⟨Z387,Z3839,Z7656,Z387⟩,⟨Z1127,(R Z4911 u106 106),Z1127,Z1127⟩,⟨(R u117 Z1903 117),(R Z5790 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),Z6920,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z641,Z4167,Z641,Z641⟩,⟨Z1315,Z5107,Z1315,Z1315⟩,⟨(R u112 Z2058 112),Z6174,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7079,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z747,Z4400,Z747,Z747⟩,⟨(R Z1441 u76 76),Z5426,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6434,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3422,Z7261,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,Z7269,(R u1 Z8 1)⟩,⟨Z752,(R Z4417 u63 63),Z752,Z752⟩,⟨(R (R Z1471 u30 30) u61 61),Z5443,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2419,(R Z6454 u30 30),Z2419,Z2419⟩⟩,⟨⟨(R u1 Z180 1),Z3645,Z7441,(R u1 Z180 1)⟩,⟨Z967,(R (R Z4556 u106 106) u107 107),Z967,Z967⟩,⟨Z1653,Z5600,Z1653,Z1653⟩,⟨Z2670,Z6733,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z401 1),Z3866,Z7674,(R u1 Z401 1)⟩,⟨(R u87 Z1161 87),(R Z4920 u63 63),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1913 117),(R (R Z5810 u63 63) u107 107),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6926,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4186 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1325,Z5116,Z1325,Z1325⟩,⟨(R u112 Z2070 112),(R Z6193 u30 30),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3014 57),Z7114,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,Z7301,(R u65 Z27 65)⟩,⟨(R u112 Z794 112),Z4438,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u78 Z1534 78),(R Z5487 u63 63),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6512,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3708,Z7466,(R Z254 u14 14)⟩,⟨(R u68 Z1008 68),(R Z4592 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1718,(R Z5649 u63 63),Z1718,Z1718⟩,⟨(R Z2715 u100 100),Z6787,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z466 u14 14),Z3942,(R Z7735 u30 30),(R Z466 u14 14)⟩,⟨Z1197,Z4980,Z1197,Z1197⟩,⟨Z1965,Z5978,Z1965,Z1965⟩,⟨Z2895,Z6964,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z696 78),Z4282,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1347,(R Z5147 u63 63),Z1347,Z1347⟩,⟨Z2143,Z6262,Z2143,Z2143⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7179,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3548,(R Z7358 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨Z885,(R Z4474 u106 106),Z885,Z885⟩,⟨Z1585,Z5524,Z1585,Z1585⟩,⟨Z2560,(R Z6557 u30 30),Z2560,Z2560⟩⟩,⟨⟨(R u87 Z321 87),Z3756,(R Z7527 u30 30),(R u87 Z321 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4634,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨(R u117 Z2745 117),Z6856,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4084 u106 106),Z7783,(R u4 Z554 4)⟩,⟨Z1222,(R Z5011 u63 63),Z1222,Z1222⟩,⟨Z2001,Z6044,Z2001,Z2001⟩,⟨(R u57 Z2921 57),Z7003,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z712,(R Z4336 u107 107),Z712,Z712⟩,⟨Z1385,(R Z5326 u63 63),Z1385,Z1385⟩,⟨Z2299,Z6328,Z2299,Z2299⟩,⟨Z3323,Z7202,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3589,Z7415,(R u4 Z152 4)⟩,⟨Z915,(R Z4516 u106 106),Z915,Z915⟩,⟨Z1606,Z5561,Z1606,Z1606⟩,⟨Z2618,Z6646,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z361 68),Z3799,Z7628,(R u68 Z361 68)⟩,⟨Z1114,(R Z4706 u63 63),Z1114,Z1114⟩,⟨(R u4 Z1828 4),(R Z5749 u63 63),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6905,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z628 78),Z4134,Z7837,(R u78 Z628 78)⟩,⟨(R u121 Z1276 121),Z5088,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R u121 Z2942 121),Z7053,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z732,Z4378,Z732,Z732⟩,⟨(R Z1418 u60 60),(R Z5376 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2346,Z6394,Z2346,Z2346⟩,⟨Z3382,Z7242,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3467,Z7279,(R u1 Z13 1)⟩,⟨Z756,Z4421,Z756,Z756⟩,⟨Z1485,Z5448,Z1485,Z1485⟩,⟨(R u112 Z2431 112),Z6466,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3674,(R Z7447 u30 30),(R u65 Z206 65)⟩,⟨(R u4 Z978 4),(R Z4565 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1658 u128 128),(R Z5609 u106 106),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2689,Z6752,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z422 65),Z3875,Z7683,(R u65 Z422 65)⟩,⟨(R u87 Z1167 87),Z4953,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1924,(R Z5831 u63 63),Z1924,Z1924⟩,⟨(R u117 Z2846 117),Z6934,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4256,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1329,Z5122,Z1329,Z1329⟩,⟨(R Z2079 u100 100),Z6206,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7133 u30 30),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7308,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4448,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),Z5499,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2495 112),Z6526,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3716,Z7472,(R u78 Z268 78)⟩,⟨(R u68 Z1015 68),(R Z4605 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1726,Z5659,Z1726,Z1726⟩,⟨(R u53 Z2731 53),Z6797,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z512,Z4050,(R Z7744 u30 30),Z512⟩,⟨Z1208,Z4987,Z1208,Z1208⟩,⟨Z1971,(R Z5990 u30 30),Z1971,Z1971⟩,⟨Z2904,Z6976,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z700 78),(R Z4309 u63 63),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1358,(R Z5157 u107 107),Z1358,Z1358⟩,⟨(R Z2159 u44 44),Z6282,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3256,Z7184,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3566,Z7366,(R u4 (R u1 Z91 1) 4)⟩,⟨Z892,Z4481,Z892,Z892⟩,⟨Z1589,Z5537,Z1589,Z1589⟩,⟨Z2581,Z6570,Z2581,Z2581⟩⟩,⟨⟨Z329,Z3776,Z7536,Z329⟩,⟨Z1076,(R Z4648 u63 63),Z1076,Z1076⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨(R u117 Z2750 117),Z6870,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z599,Z4092,Z7797,Z599⟩,⟨Z1228,(R Z5025 u107 107),Z1228,Z1228⟩,⟨Z2008,Z6054,Z2008,Z2008⟩,⟨(R (R u57 Z2929 57) u61 61),Z7013,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z716,Z4346,Z716,Z716⟩,⟨Z1389,(R Z5339 u63 63),Z1389,Z1389⟩,⟨(R Z2318 u61 61),Z6338,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,Z7215,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3595,Z7423,(R u4 Z156 4)⟩,⟨(R Z940 u23 23),Z4530,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1614,(R Z5576 u63 63),Z1614,Z1614⟩,⟨Z2623,Z6668,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z371 68),Z3805,Z7639,(R u68 Z371 68)⟩,⟨Z1119,(R Z4718 u63 63),Z1119,Z1119⟩,⟨Z1871,(R Z5762 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2783 117),Z6909,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4145,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1282,(R Z5093 u107 107),Z1282,Z1282⟩,⟨Z2029,(R Z6130 u30 30),Z2029,Z2029⟩,⟨Z2946,Z7070,Z2946,Z2946⟩⟩,⟨⟨Z738,(R Z4385 u107 107),Z738,Z738⟩,⟨(R u124 Z1424 124),(R (R Z5389 u63 63) u107 107),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u62 Z2354 62),(R Z6410 u30 30),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R Z7248 u30 30),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,Z7288,(R u1 Z18 1)⟩,⟨(R Z779 u14 14),Z4428,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1497,(R Z5465 u106 106),Z1497,Z1497⟩,⟨Z2441,Z6482,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z214 65),Z3683,Z7453,(R u65 Z214 65)⟩,⟨(R u4 Z986 4),(R Z4574 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),(R Z5621 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,Z6761,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R Z7693 u30 30),(R u65 Z430 65)⟩,⟨(R u87 Z1175 87),Z4962,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1939,(R Z5865 u63 63),Z1939,Z1939⟩,⟨Z2865,Z6938,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z688 78),Z4266,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1336,Z5130,Z1336,Z1336⟩,⟨(R u57 Z2095 57),Z6218,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7159,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7335,Z35⟩,⟨(R u65 Z843 65),Z4456,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1556,Z5510,Z1556,Z1556⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z302 u23 23),Z3722,Z7484,(R Z302 u23 23)⟩,⟨(R u53 Z1032 53),(R (R Z4619 u63 63) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1736,(R Z5666 u106 106),Z1736,Z1736⟩,⟨(R u117 Z2737 117),Z6825,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z531,Z4068,(R Z7755 u30 30),Z531⟩,⟨(R u87 Z1212 87),(R Z4993 u107 107),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R Z2909 u128 128),(R Z6982 u30 30),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z704 78),Z4317,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1370,Z5166,Z1370,Z1370⟩,⟨Z2206,Z6302,Z2206,Z2206⟩,⟨(R Z3260 u128 128),(R Z7192 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3574,Z7386,(R u68 (R u65 Z117 65) 68)⟩,⟨Z899,Z4497,Z899,Z899⟩,⟨(R u87 Z1593 87),(R Z5546 u106 106),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2599,Z6602,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z340 4),Z3783,Z7567,(R u4 Z340 4)⟩,⟨(R Z1101 u30 30),Z4677,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1790,(R Z5704 u63 63),Z1790,Z1790⟩,⟨(R u53 Z2754 53),Z6884,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z618,Z4108,Z7806,Z618⟩,⟨(R u57 Z1242 57),Z5032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2014,(R Z6062 u30 30),Z2014,Z2014⟩,⟨(R u121 Z2934 121),Z7031,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z720,(R Z4365 u63 63),Z720,Z720⟩,⟨Z1393,Z5346,Z1393,Z1393⟩,⟨Z2322,Z6354,Z2322,Z2322⟩,⟨Z3355,Z7224,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3621,Z7430,(R u68 Z160 68)⟩,⟨Z945,Z4538,Z945,Z945⟩,⟨(R u64 Z1624 64),Z5587,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2649,Z6702,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R Z7648 u30 30),(R u68 Z378 68)⟩,⟨Z1124,Z4908,Z1124,Z1124⟩,⟨(R u53 Z1888 53),(R (R Z5778 u63 63) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2805 u126 126),Z6914,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z638,Z4157,Z638,Z638⟩,⟨(R Z1310 u30 30),Z5098,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2052 u48 48),Z6158,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2954 57),Z7075,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z744,Z4390,Z744,Z744⟩,⟨(R u124 Z1433 124),(R Z5414 u63 63),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u112 Z2376 112),Z6422,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3417,(R Z7254 u30 30),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3481,(R Z7297 u30 30),(R u65 Z23 65)⟩,⟨(R Z783 u48 48),(R Z4433 u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1528,(R (R Z5480 u63 63) u107 107),Z1528,Z1528⟩,⟨(R u112 (R u108 Z2481 108) 112),(R Z6496 u30 30),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩⟩,⟨⟨Z228,Z3691,Z7461,Z228⟩,⟨(R u68 Z999 68),(R (R Z4587 u63 63) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1700 65),Z5638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2701 124),Z6781,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z450,Z3892,Z7702,Z450⟩,⟨(R u87 Z1179 87),Z4974,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1949,Z5962,Z1949,Z1949⟩,⟨(R u64 Z2876 64),Z6943,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4277 u107 107),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1340,(R Z5138 u106 106),Z1340,Z1340⟩,⟨(R u121 Z2126 121),Z6234,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7174,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,Z7345,(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,(R Z4468 u63 63),Z859,Z859⟩,⟨(R u87 Z1581 87),(R Z5520 u63 63),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6545 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u87 Z310 87),Z3738,(R Z7512 u30 30),(R u87 Z310 87)⟩,⟨(R u117 Z1056 117),Z4628,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1761 u100 100),(R Z5672 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2741 117),(R Z6839 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4073,(R Z7764 u30 30),(R (R Z544 u76 76) u107 107)⟩,⟨(R u87 Z1217 87),(R Z5002 u106 106),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1984,Z6034,Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z6995 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z708,Z4326,Z708,Z708⟩,⟨Z1377,(R Z5186 u63 63),Z1377,Z1377⟩,⟨(R Z2212 u44 44),(R Z6312 u30 30),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R (R (R Z3289 u48 48) u60 60) u63 63) 64),Z7196,(R u64 (R (R (R Z3289 u48 48) u60 60) u63 63) 64),(R u64 (R (R (R Z3289 u48 48) u60 60) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3583,Z7407,(R u4 Z146 4)⟩,⟨Z908,(R Z4511 u63 63),Z908,Z908⟩,⟨(R u87 Z1597 87),(R Z5554 u107 107),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2608,Z6622,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z347 4),Z3791,Z7586,(R u4 Z347 4)⟩,⟨Z1107,(R Z4692 u63 63),Z1107,Z1107⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5724 u63 63) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6895,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4120 u63 63),Z7820,(R Z622 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5050 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2021,Z6094,Z2021,Z2021⟩,⟨(R u121 Z2938 121),Z7040,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,Z4369,Z724,Z724⟩,⟨Z1397,Z5355,Z1397,Z1397⟩,⟨Z2339,Z6370,Z2339,Z2339⟩,⟨Z3373,Z7234,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3637,Z7435,(R u68 Z169 68)⟩,⟨(R u87 Z954 87),(R Z4551 u63 63),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1634,Z5593,Z1634,Z1634⟩,⟨Z2665,Z6719,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z3840,Z7657,(R u1 Z389 1)⟩,⟨Z1128,(R Z4912 u107 107),Z1128,Z1128⟩,⟨(R u117 Z1905 117),(R Z5792 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),Z6921,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z644,Z4173,Z644,Z644⟩,⟨Z1316,Z5109,Z1316,Z1316⟩,⟨Z2059,Z6178,Z2059,Z2059⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7080,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z748,Z4402,Z748,Z748⟩,⟨Z1447,Z5427,Z1447,Z1447⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,⟨Z3424,Z7262,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,Z7274,(R u1 Z9 1)⟩,⟨Z753,(R Z4418 u63 63),Z753,Z753⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5444 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2423 u48 48),(R Z6456 u30 30),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3647,Z7442,(R u1 Z186 1)⟩,⟨Z970,(R Z4557 u106 106),Z970,Z970⟩,⟨(R Z1655 u128 128),Z5602,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2672,Z6734,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z415 65),Z3868,Z7675,(R u65 Z415 65)⟩,⟨(R u87 Z1163 87),Z4937,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1914 117),(R (R Z5813 u63 63) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z6928,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4187 u63 63),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1326,(R Z5117 u106 106),Z1326,Z1326⟩,⟨(R u112 Z2071 112),(R Z6194 u30 30),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3015 57),Z7116,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,Z7303,(R u65 Z28 65)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4440,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1537,Z5494,Z1537,Z1537⟩,⟨(R u112 Z2489 112),Z6518,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u78 Z256 78),Z3710,Z7468,(R u78 Z256 78)⟩,⟨(R u68 Z1010 68),(R Z4598 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1720,(R Z5653 u106 106),Z1720,Z1720⟩,⟨(R u53 Z2722 53),Z6789,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3951,(R Z7737 u30 30),(R u78 Z472 78)⟩,⟨(R Z1203 u23 23),(R Z4981 u106 106),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1966,Z5982,Z1966,Z1966⟩,⟨Z2897,Z6965,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z697 78),Z4290,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1348,(R Z5149 u106 106),Z1348,Z1348⟩,⟨Z2154,Z6270,Z2154,Z2154⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7180,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3550,(R Z7359 u30 30),Z88⟩,⟨Z887,(R Z4476 u106 106),Z887,Z887⟩,⟨Z1586,Z5526,Z1586,Z1586⟩,⟨Z2572,(R Z6561 u30 30),Z2572,Z2572⟩⟩,⟨⟨Z322,Z3757,(R Z7528 u30 30),Z322⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4636,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1770,Z5682,Z1770,Z1770⟩,⟨(R u117 Z2747 117),Z6860,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4086 u107 107),Z7784,(R u4 Z557 4)⟩,⟨Z1223,(R Z5013 u106 106),Z1223,Z1223⟩,⟨Z2003,Z6046,Z2003,Z2003⟩,⟨(R u57 Z2926 57),Z7005,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z713,Z4337,Z713,Z713⟩,⟨Z1386,Z5328,Z1386,Z1386⟩,⟨Z2302,Z6333,Z2302,Z2302⟩,⟨Z3325,Z7204,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3591,Z7417,(R u4 Z153 4)⟩,⟨Z916,(R Z4520 u107 107),Z916,Z916⟩,⟨Z1611,Z5562,Z1611,Z1611⟩,⟨Z2620,Z6658,Z2620,Z2620⟩⟩,⟨⟨(R u68 Z365 68),Z3800,(R Z7633 u30 30),(R u68 Z365 68)⟩,⟨Z1116,(R Z4707 u63 63),Z1116,Z1116⟩,⟨(R u4 Z1831 4),(R (R Z5753 u106 106) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),Z6906,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z629 78),Z4137,Z7838,(R u78 Z629 78)⟩,⟨(R u121 Z1277 121),Z5089,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2026,Z6122,Z2026,Z2026⟩,⟨(R u121 Z2943 121),Z7056,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z4380,Z733,Z733⟩,⟨(R Z1419 u60 60),(R (R Z5381 u63 63) u106 106),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2347,Z6402,Z2347,Z2347⟩,⟨Z3384,Z7244,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,Z7280,(R u1 Z14 1)⟩,⟨Z757,Z4422,Z757,Z757⟩,⟨Z1487,(R Z5453 u63 63),Z1487,Z1487⟩,⟨(R u112 Z2435 112),Z6470,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3675,(R Z7449 u30 30),(R u65 Z207 65)⟩,⟨(R u4 Z980 4),(R Z4568 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1659,(R Z5613 u106 106),Z1659,Z1659⟩,⟨(R Z2690 u60 60),Z6756,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z424 65),Z3876,Z7685,(R u65 Z424 65)⟩,⟨(R u87 Z1169 87),Z4958,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1933,(R Z5834 u63 63),Z1933,Z1933⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6935,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4258,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1330,(R Z5126 u63 63),Z1330,Z1330⟩,⟨Z2083,Z6208,Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R Z7134 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7324,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4449,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1548 u126 126),(R Z5502 u63 63),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z6533 u30 30),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3718,Z7475,(R u78 Z269 78)⟩,⟨(R u68 Z1016 68),(R Z4608 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1729,(R Z5662 u63 63),Z1729,Z1729⟩,⟨(R u53 Z2732 53),Z6798,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z514,Z4058,(R Z7745 u30 30),Z514⟩,⟨(R u87 Z1209 87),(R Z4990 u63 63),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1972,Z5994,Z1972,Z1972⟩,⟨(R Z2906 u128 128),Z6978,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4310 u63 63),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1359,(R Z5159 u107 107),Z1359,Z1359⟩,⟨(R Z2160 u44 44),Z6286,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3257,Z7185,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3568,Z7367,(R u4 (R u1 Z92 1) 4)⟩,⟨Z894,Z4484,Z894,Z894⟩,⟨(R u87 Z1590 87),Z5538,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2582,Z6590,Z2582,Z2582⟩⟩,⟨⟨Z334,Z3778,Z7553,Z334⟩,⟨Z1088,Z4673,Z1088,Z1088⟩,⟨Z1787,(R Z5697 u63 63),Z1787,Z1787⟩,⟨(R u117 Z2751 117),Z6871,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z612,Z4097,Z7799,Z612⟩,⟨Z1234,(R (R Z5028 u63 63) u107 107),Z1234,Z1234⟩,⟨Z2010,Z6058,Z2010,Z2010⟩,⟨(R u121 Z2931 121),Z7018,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z717,Z4348,Z717,Z717⟩,⟨Z1390,Z5340,Z1390,Z1390⟩,⟨(R Z2319 u61 61),Z6340,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,Z7216,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3596,(R Z7424 u30 30),(R u4 Z157 4)⟩,⟨Z941,Z4532,Z941,Z941⟩,⟨(R u64 Z1615 64),Z5577,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2634,Z6689,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z372 68),Z3806,Z7640,(R u68 Z372 68)⟩,⟨Z1120,(R Z4719 u63 63),Z1120,Z1120⟩,⟨(R u53 Z1874 53),(R Z5763 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),Z6910,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4150 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1288,Z5094,Z1288,Z1288⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7071,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z739,(R Z4386 u107 107),Z739,Z739⟩,⟨Z1425,(R Z5396 u63 63),Z1425,Z1425⟩,⟨(R u62 Z2356 62),(R Z6412 u30 30),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R Z7250 u30 30),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3473,Z7290,(R u65 Z20 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z4429 u106 106),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1498,(R Z5469 u106 106),Z1498,Z1498⟩,⟨Z2442,Z6486,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z218 65),Z3684,Z7455,(R u65 Z218 65)⟩,⟨(R u4 Z987 4),(R Z4576 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),(R (R Z5624 u63 63) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),Z6762,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R Z7694 u30 30),(R u65 Z431 65)⟩,⟨(R u87 Z1176 87),(R Z4965 u63 63),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1942,(R Z5914 u30 30),Z1942,Z1942⟩,⟨(R u64 Z2868 64),Z6939,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4270,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1337,Z5133,Z1337,Z1337⟩,⟨(R u57 Z2097 57),Z6222,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7161,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3527,Z7337,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),(R Z4465 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1559,Z5513,Z1559,Z1559⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6541 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z303,Z3733,Z7486,Z303⟩,⟨(R u53 Z1041 53),(R (R Z4620 u63 63) u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1738,(R Z5667 u106 106),Z1738,Z1738⟩,⟨(R u117 Z2738 117),Z6827,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z540 u76 76),Z4069,(R Z7756 u30 30),(R Z540 u76 76)⟩,⟨(R u87 Z1213 87),Z4994,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1976,Z6014,Z1976,Z1976⟩,⟨(R Z2910 u128 128),Z6986,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z705,Z4318,Z705,Z705⟩,⟨Z1372,Z5168,Z1372,Z1372⟩,⟨Z2207,Z6306,Z2207,Z2207⟩,⟨(R Z3261 u128 128),Z7193,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3575,Z7392,(R u68 (R u65 Z118 65) 68)⟩,⟨Z901,Z4500,Z901,Z901⟩,⟨(R u87 Z1594 87),(R Z5547 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2601,Z6606,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z341 4),Z3784,Z7572,(R u4 Z341 4)⟩,⟨(R Z1102 u30 30),Z4680,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1803,(R Z5709 u106 106),Z1803,Z1803⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6885,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z619,(R Z4117 u63 63),Z7812,Z619⟩,⟨(R u57 Z1244 57),(R Z5035 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R u121 Z2935 121),Z7034,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z721,(R Z4366 u63 63),Z721,Z721⟩,⟨Z1394,(R Z5351 u63 63),Z1394,Z1394⟩,⟨Z2323,Z6358,Z2323,Z2323⟩,⟨Z3357,Z7227,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3632,Z7431,(R u68 Z162 68)⟩,⟨(R u87 Z948 87),Z4540,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u64 Z1625 64),(R Z5588 u106 106),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2660,Z6714,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R Z7649 u30 30),(R u68 Z379 68)⟩,⟨Z1125,Z4909,Z1125,Z1125⟩,⟨(R u53 Z1891 53),(R (R Z5782 u63 63) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,Z6915,Z2806,Z2806⟩⟩,⟨⟨Z639,Z4158,Z639,Z639⟩,⟨(R Z1311 u30 30),(R Z5101 u63 63),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2055 u48 48),Z6162,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2955 57),Z7076,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z745,Z4392,Z745,Z745⟩,⟨(R u124 Z1435 124),Z5423,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6424,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3418,Z7257,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3483,Z7298,(R u65 Z24 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z4434 u107 107),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u78 Z1529 78),Z5482,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u112 Z2482 112),Z6498,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3692,Z7462,(R Z249 u14 14)⟩,⟨(R u68 Z1002 68),(R (R Z4588 u63 63) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),Z5639,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2703 124),Z6782,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z456,Z3922,Z7719,Z456⟩,⟨(R u87 Z1180 87),Z4975,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1954,Z5966,Z1954,Z1954⟩,⟨(R u64 Z2877 64),Z6944,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4278 u107 107),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1341,(R Z5139 u107 107),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6246,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7176,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3545,Z7346,(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,Z4469,Z864,Z864⟩,⟨Z1582,Z5521,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u87 Z315 87),Z3739,Z7518,(R u87 Z315 87)⟩,⟨(R u117 Z1058 117),Z4629,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5675 u107 107),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u117 Z2742 117),(R Z6844 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z545 u107 107),Z4076,Z7772,(R Z545 u107 107)⟩,⟨(R u87 Z1218 87),Z5004,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1986,Z6036,Z1986,Z1986⟩,⟨(R u57 Z2917 57),(R Z6997 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z709,Z4328,Z709,Z709⟩,⟨Z1378,(R Z5189 u63 63),Z1378,Z1378⟩,⟨Z2215,Z6318,Z2215,Z2215⟩,⟨Z3317,Z7198,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3585,Z7408,(R u4 Z147 4)⟩,⟨Z911,(R Z4512 u63 63),Z911,Z911⟩,⟨Z1598,(R Z5555 u107 107),Z1598,Z1598⟩,⟨Z2609,Z6630,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z351 4),Z3793,Z7599,(R u4 Z351 4)⟩,⟨Z1108,Z4693,Z1108,Z1108⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5731 u63 63),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u53 Z2759 53),Z6898,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z623 u14 14),Z4126,Z7821,(R Z623 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5053 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2022,Z6102,Z2022,Z2022⟩,⟨(R u121 Z2939 121),Z7042,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z725,Z4370,Z725,Z725⟩,⟨Z1400,Z5357,Z1400,Z1400⟩,⟨Z2342,Z6374,Z2342,Z2342⟩,⟨Z3375,Z7235,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z3639,Z7436,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u87 Z956 87),(R Z4552 u63 63),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1637,Z5594,Z1637,Z1637⟩,⟨Z2666,Z6725,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),Z3841,Z7661,(R u1 Z392 1)⟩,⟨(R u87 Z1157 87),Z4913,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1907 117),(R (R Z5795 u63 63) u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),Z6923,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z645,Z4175,Z645,Z645⟩,⟨Z1317,Z5111,Z1317,Z1317⟩,⟨(R u112 Z2064 112),Z6182,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2981 121),Z7087,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z749,Z4405,Z749,Z749⟩,⟨Z1461,(R Z5430 u63 63),Z1461,Z1461⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨Z3425,Z7265,Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33418 ok33418)
