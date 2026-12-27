import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s41662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16980549821) (lf 1130531064717836382) (lf 90117)) (node (lf 56628540203047) (lf 15436144742) (lf 8560118003799113007142) (lf 56628540203047)) (node (lf 1613893) (lf 1144037459110920220) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 9298140900131284402234) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1384601) (lf 3326229) (lf 5903633721598635327502) (lf 1384601)) (node (lf 103915728511117) (lf 1144013269854748679) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513093) (lf 136351925076026) (lf 15906513093) (lf 15906513093)) (node (lf 66527500738633) (lf 9372063005305799114848) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 3178833) (lf 8560027921910960783380) (lf 1204243)) (node (lf 33538930286613) (lf 1144034161046044762) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794259) (lf 9297996777246626889772) (lf 1794259) (lf 1794259)) (node (lf 7584211047) (lf 1022424877485293588) (lf 7584211047) (lf 7584211047))) (node (node (lf 120409073868947) (lf 125353386082309) (lf 8191291202118238208026) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 837764092583575580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272265) (lf 9372062977818008420398) (lf 15101272265) (lf 15101272265)) (node (lf 8389566517) (lf 1022420480646676518) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 7674512144379207122956) (lf 1597573)) (node (lf 7046766631) (lf 1008900883457245228) (lf 8560145030894435418160) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 98967589650476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 9150548944137946316878) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3227941) (lf 7674566188674247294990) (lf 13624270987)) (node (lf 34637770711055) (lf 963872583899070522) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 138552827412566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789388457) (lf 9372081032898448162936) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29139004497941) (lf 3342685) (lf 8191237155624174780436) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 1117018059967332357) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118761350267028) (lf 9298239971626505338924) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114718383) (lf 1022425977131155478) (lf 17114718383) (lf 17114718383))) (node (node (lf 1946378253) (lf 102263641554972) (lf 6936768493214165762080) (lf 1946378253)) (node (lf 11658900734477227884572) (lf 1080959575597105180) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1126021967331868826) (lf 9298140896832749518900) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8121147447) (lf 1022431476434206768) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1155205) (lf 2040033) (lf 7969714092754625363980) (lf 1155205)) (node (lf 15637881001) (lf 981880385338818606) (lf 7969930293024530235454) (lf 15637881001)) (node (lf 5436416071) (lf 136351119769646) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 8412697199984778100822) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 43433863553039) (lf 3244337) (lf 7674701296663068655630) (lf 43433863553039)) (node (lf 62125695688749) (lf 963883579015348302) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781587041621250719886) (lf 136354743648356) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958125) (lf 1022435872064864268) (lf 1958125) (lf 1958125))) (node (node (lf 83573018345606) (lf 3375473) (lf 7674593214670058078230) (lf 83573018345606)) (node (lf 31339772813353) (lf 1144040757645852679) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1026916379263418414) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175145169) (lf 1022435873004388378) (lf 16175145169) (lf 16175145169))) (node (node (lf 1297089471455658008) (lf 126452897726492) (lf 7674701306558673305632) (lf 1297089471455658008)) (node (lf 1432179320012849198) (lf 139646432886812) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 52232909938767) (lf 9298239976024551850036) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543863466164312) (lf 1022424880169648188) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598033) (lf 3178765) (lf 6936804511016068513804) (lf 598033)) (node (lf 12550758539) (lf 1144009971924451374) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 13825065014) (lf 14564335817) (lf 14564335817)) (node (lf 8781695141208057757862) (lf 8855464095949909688410) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3350935) (lf 6493974571253223391252) (lf 3288473613)) (node (lf 16174686377) (lf 1035945571099918422) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 8043564137036567134252) (lf 16174948559) (lf 16174948559)) (node (lf 7584194661) (lf 1022431474152505358) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805780631) (lf 3473785) (lf 7674566195271317061658) (lf 10805780631)) (node (lf 1116994424494424216) (lf 12080021532) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 9150566940944269787182) (lf 1777753) (lf 1777753)) (node (lf 2056439) (lf 1130525562998865952) (lf 2056439) (lf 2056439))) (node (node (lf 55528894341157) (lf 12080685108) (lf 7010555471708161441828) (lf 55528894341157)) (node (lf 1548473) (lf 981902372551442460) (lf 1548473) (lf 1548473)) (node (lf 1144037465621479638) (lf 1135026961187029046) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16712016057) (lf 1022431477776384068) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 155655) (lf 69826975096895) (lf 6493893502061884063756) (lf 155655)) (node (lf 88859811120685952419553286) (lf 16912449541) (lf 8191291208715307974694) (lf 88859811120685952419553286)) (node (lf 1614019) (lf 1135032458745249820) (lf 1614019) (lf 1614019)) (node (lf 123710025113761) (lf 9371954898024021098554) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1138699) (lf 3277079) (lf 6936651389728249266190) (lf 1138699)) (node (lf 130303739076749) (lf 119855693643830) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756332376260) (lf 123159127523406) (lf 129756332376260) (lf 129756332376260)) (node (lf 108807456308923179341512744) (lf 9371981942711529554020) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812127763) (lf 3342673) (lf 8560081965106489327636) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 1026943869403299936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 8265105209906579554348) (lf 14430134467) (lf 14430134467)) (node (lf 8523735143) (lf 1022439171136667668) (lf 8523735143) (lf 8523735143))) (node (node (lf 119859250946194) (lf 229383) (lf 6789140497428692369440) (lf 119859250946194)) (node (lf 1548349) (lf 1026915279751708700) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1135006070465806388) (lf 16711884953) (lf 16711884953)) (node (lf 2040053) (lf 1022425978204897318) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597575) (lf 17114800369) (lf 5903651734897633214476) (lf 1597575)) (node (lf 3825606697) (lf 1080958476085460999) (lf 8191327243009885143088) (lf 3825606697)) (node (lf 118211393167559) (lf 123156845821996) (lf 118211393167559) (lf 118211393167559)) (node (lf 64328208785445) (lf 8412697195586731589710) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1155085) (lf 3162407) (lf 7674584203072756809742) (lf 1155085)) (node (lf 97318524477583) (lf 1008908580172857402) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945543) (lf 131956025983066) (lf 122609573945543) (lf 122609573945543)) (node (lf 9150666052579048063144) (lf 1022399588180606988) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10182836931263069331460) (lf 3375461) (lf 8560289130689348747284) (lf 10182836931263069331460)) (node (lf 9002857884217955877012) (lf 1144039658134208517) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154915709076) (lf 6862999539014284247086) (lf 134154915709076) (lf 134154915709076)) (node (lf 62129454063665) (lf 1130525562327777302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214830101) (lf 119852807454725) (lf 8560081971703559094304) (lf 2214830101)) (node (lf 103916399665325) (lf 981883680853491740) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389402715) (lf 8855446060660679245876) (lf 8389402715) (lf 8389402715)) (node (lf 7986798679) (lf 1044959919931719728) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3195139) (lf 6789140486433576091660) (lf 1105927)) (node (lf 3959791659) (lf 1035923580733145134) (lf 8560262136579375169606) (lf 3959791659)) (node (lf 5973286981) (lf 102266661453876) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 8855446079352376918102) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593105863934074886) (lf 3473719) (lf 6789077440436839301140) (lf 9961593105863934074886)) (node (lf 11216124826914795126800) (lf 1026933973664432206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 136354877866086) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 1022398488803180558) (lf 1941675) (lf 1941675))) (node (node (lf 1253401) (lf 3482023) (lf 7674674279463350894614) (lf 1253401)) (node (lf 66524279136281) (lf 1144046255673950320) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415303) (lf 8264979110216524578862) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 1022407286104293408) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15100813465) (lf 136348368306204) (lf 8560172043696106668064) (lf 15100813465)) (node (lf 140200551866543) (lf 1080966172666970140) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357932669026382) (lf 9372080995515052818484) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 16712130793) (lf 1022435875286089788) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 79791760605869320014184452) (lf 3293453) (lf 7010609501709550452748) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 927840488345157684) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 15301640246) (lf 1695947) (lf 1695947)) (node (lf 62129454243941) (lf 9372026973210245202010) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3227973) (lf 7305631310497920057364) (lf 5436219409)) (node (lf 3691421747) (lf 1144031962022789206) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573265) (lf 9297942734051098345516) (lf 123709085573265) (lf 123709085573265)) (node (lf 7315693613) (lf 1044959917650018318) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 3391869) (lf 7010510430214329516058) (lf 12416393365)) (node (lf 34638576115739) (lf 14362001436) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691792317210438467608) (lf 9150593962542034059310) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056419) (lf 1022418281489170468) (lf 2056419) (lf 2056419))) (node (node (lf 99517145063587) (lf 12483338298) (lf 7010591500505180471332) (lf 99517145063587)) (node (lf 12416589985) (lf 1135024762163740700) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 1144037459110920246) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 1022431477910601798) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 286731) (lf 14093884496544902398014) (lf 5682263784414951669772) (lf 286731)) (node (lf 8486285992611741450374) (lf 17046741118) (lf 8560118009296671146032) (lf 8486285992611741450374)) (node (lf 15369576645) (lf 1135033558256893980) (lf 15369576645) (lf 15369576645)) (node (lf 15101272225) (lf 9298276008120105762874) (lf 15101272225) (lf 15101272225))) (node (node (lf 2885902347) (lf 3195163) (lf 6125012664882062114830) (lf 2885902347)) (node (lf 8707655931444491223180) (lf 131950321729590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129755929673868) (lf 138552290541646) (lf 129755929673868) (lf 129755929673868)) (node (lf 136904835916005) (lf 9372063007504822370404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161191059) (lf 3178841) (lf 8560117993903508357140) (lf 14161191059)) (node (lf 101716973740181) (lf 1135030259721961477) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352197) (lf 9298140892434703007788) (lf 14564352197) (lf 14564352197)) (node (lf 8523735087) (lf 1022405086409916438) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143888236565) (lf 95666437472284) (lf 8191093047033168429088) (lf 18143888236565)) (node (lf 33539064438813) (lf 1135001672419213340) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376087627) (lf 8264979113515059462196) (lf 6376087627) (lf 6376087627)) (node (lf 16980549813) (lf 1130525563401519142) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 2089185) (lf 8191048000041778364428) (lf 1335443)) (node (lf 11879653543) (lf 1135001673158066220) (lf 7674701319752812838968) (lf 11879653543)) (node (lf 127008023109831) (lf 138550008840236) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 8855446074954330406990) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9887652997285959254020) (lf 3309863) (lf 8560036925811680657422) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 1080966174210916410) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609573945487) (lf 125359358771296) (lf 122609573945487) (lf 122609573945487)) (node (lf 9150666052578913616040) (lf 1022408384273760268) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12147957909) (lf 3359079) (lf 6789122477532624715798) (lf 12147957909)) (node (lf 34638441930775) (lf 1080990363332509798) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 8412526041208705155118) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488242360368) (lf 1022408385213284378) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 33537050976269) (lf 123154228576284) (lf 8191183119025716002848) (lf 33537050976269)) (node (lf 16980091053) (lf 1080962874132037660) (lf 16980091053) (lf 16980091053)) (node (lf 191321466421276) (lf 8855464075059188760628) (lf 191321466421276) (lf 191321466421276)) (node (lf 16712130775) (lf 1022424879901212728) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 581639) (lf 3416479) (lf 7305649320498383061004) (lf 581639)) (node (lf 11745468587) (lf 1080959577141149742) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 123157382692916) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 8855473100950141190230) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927837190414786694) (lf 3309881) (lf 5903651739295679725588) (lf 927837190414786694)) (node (lf 132503030849709) (lf 1144027563976278094) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192721) (lf 138554572243056) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958059) (lf 1022407284896333838) (lf 1958059) (lf 1958059))) (node (node (lf 5972893719) (lf 3424627) (lf 8191246163922941165590) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 1144050653250650117) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068487) (lf 9371783754641110941742) (lf 135804653068487) (lf 135804653068487)) (node (lf 974899) (lf 1022420480244023328) (lf 974899) (lf 974899))) (node (node (lf 2617548835) (lf 138546786828295) (lf 7969930276531855818784) (lf 2617548835)) (node (lf 1564861) (lf 963883575726948380) (lf 1564861) (lf 1564861)) (node (lf 123710025162959) (lf 1135009369000722486) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905775456441) (lf 1044959920737026108) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1646727) (lf 3260687) (lf 8191237151226128269324) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 1026919680147488820) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893198019) (lf 17046683702) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 8855464099248444571744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940559) (lf 3162439) (lf 8560009907512451268628) (lf 14026940559)) (node (lf 12148170915) (lf 1026940570734198874) (lf 12148170915) (lf 12148170915)) (node (lf 15101206673) (lf 8264952087519248678956) (lf 15101206673) (lf 15101206673)) (node (lf 16175177901) (lf 1022405086275698708) (lf 16175177901) (lf 16175177901))) (node (node (lf 14564139161) (lf 3539325) (lf 6936804518712649908250) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 15435874332) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272279) (lf 9298185929530488422446) (lf 15101272279) (lf 15101272279)) (node (lf 1859763) (lf 1022425978070679588) (lf 1859763) (lf 1859763))) (node (node (lf 99517413531813) (lf 14362402902) (lf 7969840206738331500580) (lf 99517413531813)) (node (lf 855787295642878112) (lf 1035947767908483100) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690018385) (lf 1144040757645852726) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072827) (lf 1022435876628267088) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114783967) (lf 6789068428839538032652) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 810742499852582956) (lf 7674692308155511570480) (lf 1384489)) (node (lf 47834058006599) (lf 1144046255204073500) (lf 47834058006599) (lf 47834058006599)) (node (lf 827491) (lf 8265105228598277226574) (lf 827491) (lf 827491))) (node (node (lf 11476770955) (lf 3244321) (lf 6125039686479826386958) (lf 11476770955)) (node (lf 1433647) (lf 139646903238710) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 125358687682646) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789404841) (lf 9298276032309361573990) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013756563) (lf 3342681) (lf 8560136008302017871892) (lf 12013756563)) (node (lf 101716973625493) (lf 1035953267547095140) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 9298185928430976794668) (lf 14564237461) (lf 14564237461)) (node (lf 17114718439) (lf 1022418280549646358) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944730714125) (lf 98959536390151) (lf 7674593220167616217120) (lf 15944730714125)) (node (lf 68723570810925) (lf 927837185984806940) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 8486430114392524308532) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023543) (lf 1130506872374657072) (lf 2023543) (lf 2023543)))) (node (node (node (lf 106501) (lf 2072817) (lf 6936696424625011425292) (lf 106501)) (node (lf 12416524453) (lf 95666437537838) (lf 8560145037491505184828) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 119858445107246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 8855473096552094679118) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11610988683) (lf 3522861) (lf 8560081961807954444302) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 1135009369739460666) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 138553498501216) (lf 122609439662223) (lf 122609439662223)) (node (lf 909355) (lf 1022421578413490188) (lf 909355) (lf 909355))) (node (node (lf 10256777027746147745798) (lf 3309929) (lf 6936714444521079078934) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 1135033558861054054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 837765192095285294) (lf 65427317907479) (lf 65427317907479)) (node (lf 16175194289) (lf 1022421579353014298) (lf 16175194289) (lf 16175194289))) (node (node (lf 1318945) (lf 125353251864604) (lf 7969840204539308245024) (lf 1318945)) (node (lf 34638576148527) (lf 102258474139676) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 8855473082258443518004) (lf 69825498701915) (lf 69825498701915)) (node (lf 1144050661371723990) (lf 1022439173552586808) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1630343) (lf 3227913) (lf 6789194529629104635916) (lf 1630343)) (node (lf 11745452195) (lf 1135002772669693998) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 136351522422836) (lf 15638012103) (lf 15638012103)) (node (lf 135805726941383) (lf 9372026971011221946454) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731791) (lf 3473723) (lf 7674539170375017906196) (lf 2214731791)) (node (lf 11879686313) (lf 1008923973335646294) (lf 11879686313) (lf 11879686313)) (node (lf 12396716473473078771728) (lf 139654889193596) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056363) (lf 1022420479036063758) (lf 2056363) (lf 2056363))) (node (node (lf 3825475609) (lf 3375481) (lf 6493974574551758274586) (lf 3825475609)) (node (lf 136901614280873) (lf 1144052852743716988) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571222) (lf 8855364992568851546158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056437) (lf 1022431475360464928) (lf 2056437) (lf 2056437))) (node (node (lf 11476983971) (lf 11543814188) (lf 8560262115688654241824) (lf 11476983971)) (node (lf 1564849) (lf 1035941170838618140) (lf 1564849) (lf 1564849)) (node (lf 140202699612367) (lf 1135024762163740726) (lf 140202699612367) (lf 140202699612367)) (node (lf 16712114361) (lf 1022439173955239998) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1646725) (lf 3195157) (lf 6124985643284297842702) (lf 1646725)) (node (lf 95119232770189) (lf 1135006070465789957) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 123157785346106) (lf 14698504331) (lf 14698504331)) (node (lf 66527500754985) (lf 9298194964217533874272) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 3293511) (lf 7010501419716539875348) (lf 11879587985)) (node (lf 837768498751226002) (lf 1135026961187028997) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 837764092583657516) (lf 6107619411) (lf 6107619411)) (node (lf 2072813) (lf 1022413882368851988) (lf 2072813) (lf 2072813))) (node (node (lf 10404224881745549475850) (lf 3441023) (lf 8191201130125690634266) (lf 10404224881745549475850)) (node (lf 103916399583387) (lf 17046683676) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930391) (lf 9371981913024715604014) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389599349) (lf 1130525563267301412) (lf 8389599349) (lf 8389599349))) (node (node (lf 8412526037914533249156) (lf 15033491552) (lf 6936768496512700645414) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 1035951066443415580) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 8043708259921224646714) (lf 6510288929) (lf 6510288929)) (node (lf 2072701) (lf 1022439175700070488) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155653) (lf 16980484285) (lf 5460875833932270125068) (lf 155653)) (node (lf 88858040197222780681601030) (lf 16107217008) (lf 7010609516003201613862) (lf 88858040197222780681601030)) (node (lf 1459205866317692932) (lf 1035953265466703900) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15101321433) (lf 9371927876426256826426) (lf 15101321433) (lf 15101321433))) (node (node (lf 1646745) (lf 3162391) (lf 6051207674188580175886) (lf 1646745)) (node (lf 130304007577741) (lf 102263507337270) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027366541) (lf 138550948364346) (lf 14027366541) (lf 14027366541)) (node (lf 66527500738601) (lf 9372081019704308629600) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3244369) (lf 7010510426915794632724) (lf 1543675923)) (node (lf 31339638464533) (lf 1144034161180262490) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 9371783753541599313964) (lf 1728707) (lf 1728707)) (node (lf 8523751535) (lf 1022425976996937748) (lf 8523751535) (lf 8523751535))) (node (node (lf 120409073868939) (lf 126452897726469) (lf 8560226083593100328986) (lf 120409073868939)) (node (lf 9224227824150619963546) (lf 927836086473162780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711950553) (lf 9372080992216517935150) (lf 16711950553) (lf 16711950553)) (node (lf 7852564533) (lf 1130506871703568422) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1138823) (lf 17114833145) (lf 8559955859918876213260) (lf 1138823)) (node (lf 3288670245) (lf 1026915281966759980) (lf 8191237171017337569328) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 11543167020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 9298122896727891165262) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3260709) (lf 7969714093854136991758) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 981886982274367546) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300615) (lf 139652339056726) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899593) (lf 127558583541864) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 3277151) (lf 8560172037099036901396) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 1117018060839911524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154915823764) (lf 9372026947921477763116) (lf 134154915823764) (lf 134154915823764)) (node (lf 16040714415) (lf 1022431474689376278) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093878299) (lf 113254932381701) (lf 7674638256163890004000) (lf 4093878299)) (node (lf 12685107381) (lf 1135002771930857500) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331803290) (lf 9371927873127721943092) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8523800679) (lf 1022435874480783408) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1220741) (lf 1974497) (lf 8191075021639542636556) (lf 1220741)) (node (lf 8560118009301034123428) (lf 1008901982968873006) (lf 8191327250706466537534) (lf 8560118009301034123428)) (node (lf 5973286983) (lf 138550143057966) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 8855419057754612645974) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961448974183116652550) (lf 3309873) (lf 7969930266636251168782) (lf 9961448974183116652550)) (node (lf 62125695672361) (lf 981897977390645326) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297806) (lf 138553766936676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941731) (lf 1022439170599796748) (lf 1941731) (lf 1941731))) (node (node (lf 963853893275631750) (lf 3408241) (lf 8560036930209727168534) (lf 963853893275631750)) (node (lf 31339772813337) (lf 1144040758250029158) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 1116988373153005614) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145137) (lf 1022439171539320858) (lf 16175145137) (lf 16175145137))) (node (node (lf 1297089471455658000) (lf 131950321729564) (lf 7969849211738563002400) (lf 1297089471455658000)) (node (lf 12819325103) (lf 981886979388424220) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451415) (lf 9372026952319524274228) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466164280) (lf 1130511271226540092) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 335897) (lf 3195149) (lf 7231952416195958210572) (lf 335897)) (node (lf 6862972516324592599178) (lf 98965106638900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 14362001462) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 9298185953719744233562) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3547567) (lf 6789122476433113088020) (lf 5435957261)) (node (lf 16174686353) (lf 1080981567239487574) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 8264925065921484406828) (lf 14027448465) (lf 14027448465)) (node (lf 8389533805) (lf 1022435872199081998) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416393367) (lf 3187075) (lf 8191075029336124031002) (lf 12416393367)) (node (lf 1531963) (lf 442396) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 9298140893534214635566) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 1044959918857977888) (lf 2023651) (lf 2023651))) (node (node (lf 88253503491431971867082756) (lf 12080701492) (lf 8191147092427720228900) (lf 88253503491431971867082756)) (node (lf 12685025441) (lf 1008923970718318620) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465621479630) (lf 1026943867054456886) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 16711884985) (lf 1022435875822960708) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 286727) (lf 69826438225983) (lf 7010402336126691033100) (lf 286727)) (node (lf 127005338443943) (lf 16912523388) (lf 8560226090190170095654) (lf 127005338443943)) (node (lf 15369543875) (lf 1144039658134208540) (lf 15369543875) (lf 15369543875)) (node (lf 15101321377) (lf 9371972912422530613306) (lf 15101321377) (lf 15101321377))) (node (node (lf 1006739467) (lf 3293463) (lf 7305586271203111387150) (lf 1006739467)) (node (lf 130304812884109) (lf 123154228576310) (lf 130304812884109) (lf 130304812884109)) (node (lf 114362766885004) (lf 125358150811726) (lf 114362766885004) (lf 114362766885004)) (node (lf 108807751456828358694338600) (lf 9298240002412830916708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10134659219) (lf 3408215) (lf 6936804515414115024916) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 1035951068523839584) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 9298122878036193493036) (lf 14430134419) (lf 14430134419)) (node (lf 7449927759) (lf 1130525562193559572) (lf 7449927759) (lf 7449927759))) (node (node (lf 119859250946186) (lf 1105948) (lf 6936714450018637217824) (lf 119859250946186)) (node (lf 33539064504365) (lf 1035922479140667420) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930377) (lf 1144013269854765108) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114357) (lf 1022431475763118118) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1204363) (lf 17114800353) (lf 6493947545257412608012) (lf 1204363)) (node (lf 7046832169) (lf 1116987274514333740) (lf 7010609525898806263864) (lf 7046832169)) (node (lf 118211393151171) (lf 125355869110316) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 8855419053356566134862) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 80999653353768227677749252) (lf 3211559) (lf 8191093037137563779086) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 1026922978548154426) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 136354072559706) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855486620552901755048) (lf 1022401787203895308) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516071190675) (lf 3391845) (lf 8559982887014198624278) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 1144039658604183652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 7600869301964008489006) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 1044959918186889238) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 33537319477261) (lf 119855693643804) (lf 6936804522011184791584) (lf 33537319477261)) (node (lf 139100906021037) (lf 1008905279020367900) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510305309) (lf 9298167918430513791028) (lf 6510305309) (lf 6510305309)) (node (lf 7986798647) (lf 1022420481854636088) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 122887) (lf 3227907) (lf 6936714439023520940044) (lf 122887)) (node (lf 3959808043) (lf 1035923580867362862) (lf 8191327260602071187536) (lf 3959808043)) (node (lf 7047028805) (lf 113261777895476) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 9371954913417183887446) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 783705509597364358) (lf 3178809) (lf 6936651393026784149524) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 1035941172919189582) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192783) (lf 138553901154406) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958115) (lf 1022399588314824718) (lf 1958115) (lf 1958115))) (node (node (lf 1677910037) (lf 3539313) (lf 7010609507207108591638) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 1144046255808168048) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 8412553062806469427246) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 1022408385615937568) (lf 974965) (lf 974965))) (node (node (lf 15100813457) (lf 136348502523932) (lf 7674737335355692335136) (lf 15100813457)) (node (lf 139650796044462) (lf 1116994970222805020) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025195735) (lf 1008908577555300406) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712130777) (lf 1130522266342981692) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1187975) (lf 3162383) (lf 7674692288364302270476) (lf 1187975)) (node (lf 33538393350157) (lf 981883683739484212) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 16107044918) (lf 1663171) (lf 1663171)) (node (lf 66527500755045) (lf 9298276025712291807322) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956877) (lf 3260741) (lf 7674566191972782178324) (lf 9731956877)) (node (lf 3959857203) (lf 1144031962157006934) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 9371729710346070769708) (lf 15101206729) (lf 15101206729)) (node (lf 8389500973) (lf 1022399588717477908) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 3416479) (lf 8560036932408750424090) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 14630469660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 9298167915131978907694) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056403) (lf 1022420480512458788) (lf 2056403) (lf 2056403))) (node (node (lf 99517413499043) (lf 12483354682) (lf 7231952429390097743908) (lf 99517413499043)) (node (lf 1515697) (lf 1144031961552699420) (lf 1515697) (lf 1515697)) (node (lf 6510338137) (lf 1035953265466703926) (lf 6510338137) (lf 6510338137)) (node (lf 1040507) (lf 1022435875957178438) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548875) (lf 14093884496544365527102) (lf 5903624713299868942348) (lf 548875)) (node (lf 1035920284480454790) (lf 17046757502) (lf 7010609521500759752752) (lf 1035920284480454790)) (node (lf 15369576645) (lf 1144040757645852700) (lf 15369576645) (lf 15369576645)) (node (lf 15101206689) (lf 9372062984415078187066) (lf 15101206689) (lf 15101206689))) (node (node (lf 5033385995) (lf 3244315) (lf 7010456380421731205134) (lf 5033385995)) (node (lf 8707709976289488486540) (lf 136348368306230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756332327052) (lf 139651802185806) (lf 129756332327052) (lf 129756332327052)) (node (lf 128108608659657) (lf 9372081021903331885156) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403111059) (lf 3211609) (lf 7010609506107596963860) (lf 10403111059)) (node (lf 103915996995733) (lf 1135030260326170720) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564352149) (lf 9371927868729675431980) (lf 14564352149) (lf 14564352149)) (node (lf 16175194343) (lf 1022407285433204758) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143888236557) (lf 95666571690012) (lf 8560027928508030550048) (lf 18143888236557)) (node (lf 68723570860077) (lf 1144008871808172060) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087579) (lf 8855274923874838855732) (lf 6376087579) (lf 6376087579)) (node (lf 2007269) (lf 1044959919260631078) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597587) (lf 16980582641) (lf 8559982881516640485388) (lf 1597587)) (node (lf 12416524455) (lf 1144008872278605868) (lf 8191237175415384080440) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 139649520484396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 9298167932724164952142) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9887652997286160605188) (lf 3326247) (lf 6936768483318561112078) (lf 9887652997286160605188)) (node (lf 7010555477762724118670) (lf 1116994971095728186) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 126458870415456) (lf 131405666967695) (lf 131405666967695)) (node (lf 909421) (lf 1022413881831981068) (lf 909421) (lf 909421))) (node (node (lf 810731505810817156) (lf 3408231) (lf 7674566193072293806102) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1080990361923141639) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 9150395804158429397038) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 1022413882771505178) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1946329101) (lf 123151744991239) (lf 8560118000500578123808) (lf 1946329101)) (node (lf 139100905971885) (lf 1116991671687872540) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826911) (lf 9150611980239078457396) (lf 1826911) (lf 1826911)) (node (lf 17114783975) (lf 1022425979412856888) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1171591) (lf 3383707) (lf 7674584201973245181964) (lf 1171591)) (node (lf 11611234467) (lf 1116988374025961518) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 125356405981236) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 9150621006130030886998) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 927837190347636870) (lf 3359035) (lf 6493947549655459119124) (lf 927837190347636870)) (node (lf 11879702697) (lf 1144027564110495822) (lf 11879702697) (lf 11879702697)) (node (lf 12396716473473078771784) (lf 139654083887216) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1859787) (lf 1022408384407977998) (lf 1859787) (lf 1859787))) (node (node (lf 2214797333) (lf 3473779) (lf 8191291199919214952470) (lf 2214797333)) (node (lf 12416622761) (lf 1144050653720461432) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 8043708253324154880046) (lf 122609976533143) (lf 122609976533143)) (node (lf 811059) (lf 1022421579755667488) (lf 811059) (lf 811059))) (node (node (lf 11208532131) (lf 138547525812252) (lf 8191291205416773091360) (lf 11208532131)) (node (lf 12819308721) (lf 981897974504865820) (lf 12819308721) (lf 12819308721)) (node (lf 140202833862871) (lf 1144016568389681206) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905775325369) (lf 1022425979815510078) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1187973) (lf 3293455) (lf 8191327223218675843084) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1035926879402246196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 113262180548666) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243913) (lf 9298185957018279116896) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715085) (lf 3211591) (lf 6493992585651732906004) (lf 10805715085)) (node (lf 12148170899) (lf 1035947769988956250) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 8855247897879028072492) (lf 16174948497) (lf 16174948497)) (node (lf 16980484325) (lf 1130491477332590612) (lf 16980484325) (lf 16980484325))) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 8560117997202043240474) (lf 7969822190145161576596)) (node (lf 94905178124557991190806554) (lf 16107044892) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 9371972905825460846638) (lf 14564384969) (lf 14564384969)) (node (lf 1728691) (lf 1022431475628900388) (lf 1728691) (lf 1728691))) (node (node (lf 125906229502117) (lf 14630821978) (lf 8560136017098110894116) (lf 125906229502117)) (node (lf 1597507) (lf 1135026961187029020) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1144046255204073526) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089211) (lf 1022439175163199568) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 17114783935) (lf 6936642381429482881036) (lf 1138821)) (node (lf 2751782949) (lf 94566925910060) (lf 7969840213335401267248) (lf 2751782949)) (node (lf 56630151028807) (lf 1135043453861691420) (lf 56630151028807) (lf 56630151028807)) (node (lf 843875) (lf 8412679181188222074958) (lf 843875) (lf 843875))) (node (node (lf 13624254603) (lf 3277089) (lf 6493974567954688507918) (lf 13624254603)) (node (lf 34637904994343) (lf 139646432886791) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 126458199326806) (lf 52232238784527) (lf 52232238784527)) (node (lf 136904835915945) (lf 9372063008604333998182) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 3391835) (lf 7674701299961603538964) (lf 14161240211)) (node (lf 134702591025317) (lf 1035953267681312868) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449493) (lf 9371972904725949218860) (lf 16443449493) (lf 16443449493)) (node (lf 16040911055) (lf 1022420479572934678) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537051025429) (lf 98965106622492) (lf 7969741125347505913888) (lf 33537051025429)) (node (lf 68723570810909) (lf 1008901980485435420) (lf 68723570810909) (lf 68723570810909)) (node (lf 122610245066907) (lf 8855364995867386429492) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523817079) (lf 1022421580829409328) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 172037) (lf 2072801) (lf 7010483400919983849484) (lf 172037)) (node (lf 15637749925) (lf 95666571755566) (lf 7969930291925018607676) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 9298239990318203011150) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11611021453) (lf 3457327) (lf 6936804512115580141582) (lf 11611021453)) (node (lf 8781505959783715618958) (lf 1144016568860000314) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 139653010145376) (lf 131405532684431) (lf 131405532684431)) (node (lf 811051) (lf 1022424876948422668) (lf 811051) (lf 811051))) (node (node (lf 84023517546404981246148614) (lf 3359083) (lf 8191093041535610290198) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 1135033558995271782) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 927837185984872494) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177961) (lf 1022424877887946778) (lf 16175177961) (lf 16175177961))) (node (node (lf 53328528777241) (lf 125351036682247) (lf 8191201133424225517600) (lf 53328528777241)) (node (lf 69823216705591) (lf 123151745204252) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 9150620987438333214772) (lf 53332690001999) (lf 53332690001999)) (node (lf 2039929) (lf 1130525564609478712) (lf 2039929) (lf 2039929)))) (node (node (node (lf 139271) (lf 3260681) (lf 6936768482219049484300) (lf 139271)) (node (lf 12550791339) (lf 1144009971319816197) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 138550545711156) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 8412724223781565628506) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473615) (lf 3522875) (lf 8191048004439824875540) (lf 3288473615)) (node (lf 132503030833321) (lf 1026938371710943318) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716473473078722576) (lf 6641611587432091074604) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1663147) (lf 1022421578547707918) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3408249) (lf 6789122479731647971354) (lf 5972959257)) (node (lf 136901614280857) (lf 1144052852877934716) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076770979996205891734) (lf 9298086850338686091310) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007267) (lf 1130517866417356832) (lf 2007267) (lf 2007267))) (node (node (lf 12013854883) (lf 11543830572) (lf 8560289137286418513952) (lf 12013854883)) (node (lf 1564833) (lf 1080977167783411740) (lf 1564833) (lf 1564833)) (node (lf 140202699579599) (lf 1144031961552699446) (lf 140202699579599) (lf 140202699579599)) (node (lf 136905641238745) (lf 1130525565012131902) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1253521) (lf 3227925) (lf 7010429358823966933006) (lf 1253521)) (node (lf 103915460059277) (lf 1135006071070359604) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415749) (lf 125356808634426) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642341) (lf 9371981940512506298464) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3342663) (lf 7231862348601457147924) (lf 14027071633)) (node (lf 1482805) (lf 1135026961791287386) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 1144008871808253996) (lf 5839151171) (lf 5839151171)) (node (lf 16980484269) (lf 1022418280415428628) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404368996933625331722) (lf 3473791) (lf 8560136011600552755226) (lf 10404368996933625331722)) (node (lf 105015911276699) (lf 783720896249823260) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509721) (lf 9298239972726016966702) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131109) (lf 1044959919126413348) (lf 8121131109) (lf 8121131109))) (node (node (lf 8412526040113556504708) (lf 15301910628) (lf 8560081975002093977638) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 1080987063388209180) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 9298086856935755857978) (lf 6510223393) (lf 6510223393)) (node (lf 8389566525) (lf 1130525566756962392) (lf 8389566525) (lf 8389566525)))))) (node (node (node (node (node (lf 548869) (lf 1139548161054703804) (lf 5903597691702104670220) (lf 548869)) (node (lf 88859811084653856798556166) (lf 16107233392) (lf 7674701309857208188966) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 1080989262411497500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025179297) (lf 8412724206189379584058) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1646761) (lf 3211543) (lf 6124994650483552600078) (lf 1646761)) (node (lf 103915460010125) (lf 113258623778870) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513037) (lf 139650460008506) (lf 15906513037) (lf 15906513037)) (node (lf 66528037642313) (lf 9150621013826612281444) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 3260753) (lf 6936768486617095995412) (lf 1812111379)) (node (lf 33538661720085) (lf 1026943867054456837) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 9298086849239174463532) (lf 1728659) (lf 1728659)) (node (lf 7584211023) (lf 1022431474555158548) (lf 7584211023) (lf 7584211023))) (node (node (lf 102264984453258) (lf 131950455947269) (lf 8560289133987883630618) (lf 102264984453258)) (node (lf 9224218816401005428890) (lf 981879282806915100) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272217) (lf 837768490630168628) (lf 15101272217) (lf 15101272217)) (node (lf 16980582645) (lf 1022421580158320678) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204359) (lf 17114833137) (lf 5903633720499123699724) (lf 1204359)) (node (lf 3825541157) (lf 1035922481221517356) (lf 7969930285327948841008) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 102266124582956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 9371909873022863589454) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3309861) (lf 8560009904213916385294) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 981886982408585274) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945547) (lf 123159932829786) (lf 122609573945547) (lf 122609573945547)) (node (lf 136904835899561) (lf 1022395190134030348) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182728842672787832836) (lf 3318163) (lf 8560181044298291658772) (lf 10182728842672787832836)) (node (lf 9002857885867424759956) (lf 1135032459349426276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070428668052) (lf 9372062976718496792620) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9372026984762097385646) (lf 1022435872735952918) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888187405) (lf 113258757996572) (lf 7969786161343779700768) (lf 18143888187405)) (node (lf 12685107373) (lf 1144009971319816220) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 8412724202890844700724) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523800663) (lf 1022439173015715888) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1351813) (lf 1144052860462170336) (lf 8560009903114404757516) (lf 1351813)) (node (lf 1400875) (lf 1008901983103090734) (lf 8191291226307494019142) (lf 1400875)) (node (lf 7047028807) (lf 139649654702126) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 9298140915524447191126) (lf 1892455) (lf 1892455))) (node (node (lf 9961593089371192508422) (lf 3424565) (lf 8191327224318187470862) (lf 9961593089371192508422)) (node (lf 62125695672337) (lf 1008919575154917454) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125265038) (lf 139653278580836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056429) (lf 1130525561656688652) (lf 2056429) (lf 2056429))) (node (node (lf 117657945956486) (lf 3441009) (lf 6936768487716607623190) (lf 117657945956486)) (node (lf 66524279136309) (lf 1135039056419192944) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653084887) (lf 1135002771930923054) (lf 135804653084887) (lf 135804653084887)) (node (lf 132506789224625) (lf 1130525562596212762) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1297089471455625232) (lf 131948911755271) (lf 8191210140623480274976) (lf 1297089471455625232)) (node (lf 17114325179) (lf 1008908577555300380) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 9298276004821570879540) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496543863466033208) (lf 1022425979681292348) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598041) (lf 3244301) (lf 7674674273965792755724) (lf 598041)) (node (lf 1417261) (lf 837768495663366196) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 14630469686) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 9371981937213971415130) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3178821) (lf 6936696429023057936404) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 1117010364392734806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178595529) (lf 8855220876281263800364) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194605) (lf 1022439170734014478) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 3219847) (lf 8560009910810986151962) (lf 14563877015)) (node (lf 34638710399003) (lf 12482723868) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882121) (lf 8412724199592309817390) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023635) (lf 1022408385884373028) (lf 2023635) (lf 2023635))) (node (node (lf 88255274378863047984037892) (lf 1089590) (lf 8560081973902582349860) (lf 88255274378863047984037892)) (node (lf 1548465) (lf 1026938369496236060) (lf 1548465) (lf 1548465)) (node (lf 1144037465621446862) (lf 1080987063388209206) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 136904835801273) (lf 1022439174357893188) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 548871) (lf 14093884496544902529118) (lf 7674485122781442850828) (lf 548871)) (node (lf 127005338427555) (lf 16912449543) (lf 6936804530807277813808) (lf 127005338427555)) (node (lf 15369543875) (lf 1080990361923141660) (lf 15369543875) (lf 15369543875)) (node (lf 15101272273) (lf 9298239979323086733370) (lf 15101272273) (lf 15101272273))) (node (node (lf 1812045835) (lf 3326231) (lf 7674521152677973508110) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 125353251864630) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963874826322060) (lf 131955220676686) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 108807751488355205487591464) (lf 9372026978707803340900) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403094675) (lf 3424599) (lf 7674674278363839266836) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1035951068658057312) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 8486484153190006341676) (lf 14698569923) (lf 14698569923)) (node (lf 7449927727) (lf 1044959918052671508) (lf 7449927727) (lf 7449927727))) (node (node (lf 981886983751221386) (lf 94566925828124) (lf 7010501426313609642016) (lf 981886983751221386)) (node (lf 33539064504349) (lf 1080958476085461020) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930329) (lf 7600896326860307644468) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980549861) (lf 1022435873809694758) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 2089209) (lf 6789095450437302304780) (lf 1335435)) (node (lf 7046897705) (lf 1135001672419213317) (lf 7674692312553558081592) (lf 7046897705)) (node (lf 127007486173379) (lf 131952938975276) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280612) (lf 9150566958536455831630) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887580933094851559428) (lf 3227943) (lf 6936723447322287325198) (lf 9887580933094851559428)) (node (lf 105015105904783) (lf 1026922978682372154) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 138553095848026) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150634525732254580904) (lf 1022405085738827788) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268876947) (lf 3424613) (lf 6051252714582900473878) (lf 10268876947)) (node (lf 31339772796951) (lf 1144039658134208519) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 8043591159733843034158) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992432) (lf 1022405086678351898) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214830093) (lf 119855827861532) (lf 7674674284960909033504) (lf 2214830093)) (node (lf 12685058221) (lf 1026919677798285340) (lf 12685058221) (lf 12685058221)) (node (lf 8389353501) (lf 9371954894725486215220) (lf 8389353501) (lf 8389353501)) (node (lf 17114800375) (lf 1130506872911527992) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 188423) (lf 3293443) (lf 7010501415318493364236) (lf 188423)) (node (lf 3959775267) (lf 1080959575597105157) (lf 8560262142076933308496) (lf 3959775267)) (node (lf 5973352521) (lf 117659824472116) (lf 5973352521) (lf 5973352521)) (node (lf 108203214755541699262988326) (lf 8486529212276024311894) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 927820697673220230) (lf 3227961) (lf 7674521155976508391444) (lf 927820697673220230)) (node (lf 11216124826914660876304) (lf 1135020364721520718) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434513) (lf 139653412798566) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056431) (lf 1022401787338113038) (lf 2056431) (lf 2056431))) (node (node (lf 2214797335) (lf 3359091) (lf 8560136009401529499670) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 1135043453861691397) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415255) (lf 9150422825756193669166) (lf 135804250415255) (lf 135804250415255)) (node (lf 958515) (lf 1022413883174158368) (lf 958515) (lf 958515))) (node (node (lf 123156108083344) (lf 138546786828293) (lf 7969885240535582031904) (lf 123156108083344)) (node (lf 12819341497) (lf 1135009369000722460) (lf 12819341497) (lf 12819341497)) (node (lf 123710025195727) (lf 1026922976333217846) (lf 123710025195727) (lf 123710025195727)) (node (lf 16712130745) (lf 1022439173821022268) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1253511) (lf 3211535) (lf 7969840193544191967244) (lf 1253511)) (node (lf 33538124849165) (lf 1008905281503756340) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794251) (lf 16643981366) (lf 1794251) (lf 1794251)) (node (lf 57731273498697) (lf 9372081016405773746266) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715087) (lf 3293509) (lf 7969714097152671875092) (lf 10805715087)) (node (lf 3959873587) (lf 1008926172224684122) (lf 3959873587) (lf 3959873587)) (node (lf 16174948553) (lf 6862999537914772619308) (lf 16174948553) (lf 16174948553)) (node (lf 16175177957) (lf 1022401787740766228) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416458905) (lf 3441021) (lf 6936768489915630878746) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 15033171996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 9371954891426951331886) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056371) (lf 1022421580024102948) (lf 2056371) (lf 2056371))) (node (node (lf 125905692565667) (lf 13825531982) (lf 8560118002699601379364) (lf 125905692565667)) (node (lf 1515681) (lf 1008926169741606940) (lf 1515681) (lf 1515681)) (node (lf 6510338129) (lf 1144039658134208566) (lf 6510338129) (lf 6510338129)) (node (lf 1007707) (lf 1022439174492110918) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548883) (lf 115457101795695841518534718) (lf 6051198665889813790732) (lf 548883)) (node (lf 1035923583082487942) (lf 783720902088310828) (lf 7231970450385677025328) (lf 1035923583082487942)) (node (lf 1876165) (lf 1117024657037197340) (lf 1876165) (lf 1876165)) (node (lf 1013431976446263456) (lf 9372080998813587701818) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9597722763) (lf 3178785) (lf 8559982882616152113166) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 138547391594550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 119861129461846) (lf 1695823) (lf 1695823)) (node (lf 128108608659625) (lf 9298240003512342544486) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013723795) (lf 3227993) (lf 7674692292762348781588) (lf 12013723795)) (node (lf 99517816152213) (lf 1144037459580928096) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 9298167914032467279916) (lf 14161584277) (lf 14161584277)) (node (lf 16175194319) (lf 1022408384944848918) (lf 16175194319) (lf 16175194319))) (node (node (lf 33537319477275) (lf 98959536390149) (lf 6494001599448057430048) (lf 33537319477275)) (node (lf 68723570860061) (lf 810743593928343580) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107586587) (lf 9297996781644673400884) (lf 6107586587) (lf 6107586587)) (node (lf 16443547829) (lf 1022418282294476848) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597603) (lf 16980582625) (lf 6493974566855176880140) (lf 1597603)) (node (lf 15637749927) (lf 810743599364210734) (lf 8191291218610912624696) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 98967723868206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 9371954909019137376334) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 95117487743115) (lf 3375405) (lf 7231916388498450808846) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 1116994971229945914) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 131956428636256) (lf 122609439695047) (lf 122609439695047)) (node (lf 892971) (lf 1022418279878557708) (lf 892971) (lf 892971))) (node (node (lf 1237015) (lf 3424615) (lf 8560009908611962896406) (lf 1237015)) (node (lf 34638307581975) (lf 1117019159478976517) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 9297969756748374245422) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175194345) (lf 1022418280818081818) (lf 16175194345) (lf 16175194345))) (node (node (lf 4093878293) (lf 123154362794012) (lf 7010609512704666730528) (lf 4093878293)) (node (lf 1135011022429913260) (lf 1135006070465789980) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690034775) (lf 9298185932829023305780) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783959) (lf 1022431476971077688) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1237127) (lf 3178761) (lf 8191093036038052151308) (lf 1237127)) (node (lf 12550774955) (lf 1135002771930857477) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 126455917625396) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 9150666042126304673878) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3391803) (lf 6789095454835348815892) (lf 1187857)) (node (lf 11879702673) (lf 981902375437156438) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632502259728) (lf 138555109113976) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859755) (lf 1022413881966198798) (lf 1859755) (lf 1859755))) (node (node (lf 3825410069) (lf 3539315) (lf 6051252716781923729434) (lf 3825410069)) (node (lf 12416622745) (lf 1144050653250650119) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 8412643134799017001006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395718072385586) (lf 1022424878290599968) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476967587) (lf 139646903238684) (lf 8560226086891635212320) (lf 11476967587)) (node (lf 12819308705) (lf 1008919572671741980) (lf 12819308705) (lf 12819308705)) (node (lf 122610245099727) (lf 981897974504865846) (lf 122610245099727) (lf 122610245099727)) (node (lf 16712114409) (lf 1022431477373730878) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1253509) (lf 3326223) (lf 5534689832924518449166) (lf 1253509)) (node (lf 97318390292621) (lf 1080962875541815348) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 117660227125306) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243881) (lf 9371972933313251541088) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456909) (lf 3227975) (lf 6789140490831622602772) (lf 11879456909)) (node (lf 12550824099) (lf 1080983766396960858) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 9297969755648862617644) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1941733) (lf 1022407285298987028) (lf 1941733) (lf 1941733))) (node (node (lf 1269787) (lf 3383707) (lf 7674692296060883664922) (lf 1269787)) (node (lf 105016045559963) (lf 16643981340) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885015) (lf 8855473078959908634670) (lf 16711885015) (lf 16711885015)) (node (lf 9224480056518695862450) (lf 1022435873675477028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6641602578041397330052) (lf 14630838362) (lf 8191291207615796346916) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 1144034160575987740) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 1144050653250650166) (lf 53332689952801) (lf 53332689952801)) (node (lf 2056411) (lf 1130525566220091472) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1204357) (lf 17114718431) (lf 7010429357724455305228) (lf 1204357)) (node (lf 3288670247) (lf 837764097616855084) (lf 8191201142220318539824) (lf 3288670247)) (node (lf 56630687899719) (lf 1144050653250650140) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 8486466157483194499150) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3326241) (lf 6789122473134578204686) (lf 10403045515)) (node (lf 26941189316623) (lf 139647037456438) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 131955757547606) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905372803301) (lf 9372081023002843512934) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 7969849205141493235732) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1080989263820882020) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443285653) (lf 9298194935630231552044) (lf 16443285653) (lf 16443285653)) (node (lf 16040911023) (lf 1022421579084578838) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946378261) (lf 9060139036) (lf 8560036935707285307424) (lf 1946378261)) (node (lf 68723570745373) (lf 1026916379263352860) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610245001371) (lf 9298086853637220974644) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147495) (lf 1022424879364341808) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 303109) (lf 16712081633) (lf 7305631306099873546252) (lf 303109)) (node (lf 12416589993) (lf 837765197128482862) (lf 8560226102284798001212) (lf 12416589993)) (node (lf 1646665) (lf 125356003328046) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 9372026966613175435342) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774698310208405636) (lf 3178801) (lf 7674674275065304383502) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 1144016568994218042) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297862) (lf 126459138850916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 614443) (lf 1022425976460066828) (lf 614443) (lf 614443))) (node (node (lf 10256777044238822162438) (lf 3457387) (lf 6936723451720333836310) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 1144040757645852677) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 981880382318624814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175177937) (lf 1022425977399590938) (lf 16175177937) (lf 16175177937))) (node (node (lf 1297054836503805968) (lf 125353386082332) (lf 8560136014899087638560) (lf 1297054836503805968)) (node (lf 69823216705583) (lf 126450682740764) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 9371981916323250487348) (lf 69825498701911) (lf 69825498701911)) (node (lf 66528440295481) (lf 1044959920468590648) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 204817) (lf 3293449) (lf 7674638245168773726220) (lf 204817)) (node (lf 11745452171) (lf 1144009971790233646) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 139650057355316) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 8855446081551400173658) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957263) (lf 3309885) (lf 8559982885914686996500) (lf 5435957263)) (node (lf 11879686289) (lf 1026938371845161046) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 783720896786710572) (lf 14027448521) (lf 14027448521)) (node (lf 9224444023323630321834) (lf 1022424877082640398) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3424633) (lf 6936696432321592819738) (lf 5973155865)) (node (lf 16711622825) (lf 11543085084) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 9298122879135705120814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007251) (lf 1022435873407041568) (lf 2007251) (lf 2007251))) (node (node (lf 8338730055520019054755) (lf 11678031918) (lf 6789194542823244169252) (lf 8338730055520019054755)) (node (lf 12685090993) (lf 1117005965339246620) (lf 12685090993) (lf 12685090993)) (node (lf 9371954918371161194702) (lf 1008926169741606966) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 136905641107641) (lf 1044959920871243838) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1384593) (lf 3277077) (lf 7231790287708884205582) (lf 1384593)) (node (lf 103915728511141) (lf 1144013269854748677) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415693) (lf 126456320278586) (lf 14027415693) (lf 14027415693)) (node (lf 62129454227529) (lf 9298240000213807661152) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027202705) (lf 3440975) (lf 7674584206371291693076) (lf 14027202705)) (node (lf 31339638579237) (lf 1135026961187028999) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151123) (lf 8264979109117012951084) (lf 5839151123) (lf 5839151123)) (node (lf 1941677) (lf 1022420479438716948) (lf 1941677) (lf 1941677))) (node (node (lf 10404369013426366930962) (lf 3539327) (lf 8560145018799807512602) (lf 10404369013426366930962)) (node (lf 105015911211163) (lf 810742494416699420) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043081) (lf 9372026949020989390894) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131061) (lf 1022413883576811558) (lf 8121131061) (lf 8121131061))) (node (node (lf 8412526040113757855876) (lf 15301927012) (lf 6936804525309719674918) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 1117015860944044060) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 9371909862027747311674) (lf 53332287299617) (lf 53332287299617)) (node (lf 8389500989) (lf 1044959922616074328) (lf 8389500989) (lf 8389500989)))))) (node (node (node (node (node (lf 90119) (lf 2089087) (lf 6124958620587021942796) (lf 90119)) (node (lf 88859811120682653817520134) (lf 16644104312) (lf 7969930279830390702118) (lf 88859811120682653817520134)) (node (lf 1459221259681832964) (lf 1117018059967332380) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15101321425) (lf 9298167921729048674362) (lf 15101321425) (lf 15101321425))) (node (node (lf 7379454317793767374980) (lf 3227927) (lf 6789077437138304417806) (lf 7379454317793767374980)) (node (lf 130304812884133) (lf 117656670355510) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906414733) (lf 119860592590926) (lf 15906414733) (lf 15906414733)) (node (lf 66528037642281) (lf 9298194966416557129828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570207763) (lf 3293521) (lf 8191147083631627206676) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 1026943869269082208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 8043744281021662281772) (lf 14698602707) (lf 14698602707)) (node (lf 7584210991) (lf 1022435872601735188) (lf 7584210991) (lf 7584210991))) (node (node (lf 119857170497674) (lf 229381) (lf 6493992592248802672672) (lf 119857170497674)) (node (lf 9224227823600260169882) (lf 1008900880973791260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 1008905279020384308) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 1022424878693253158) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335431) (lf 2089213) (lf 6051207673089068548108) (lf 1335431)) (node (lf 7046766629) (lf 1080958477495304236) (lf 8191291214212866113584) (lf 7046766629)) (node (lf 98531217821735768226848774) (lf 119858310889516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 8265123242996786741326) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 6493992582353198022670) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1008908580038639674) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 125358956118106) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579048063176) (lf 1022398488668962828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10182836929063844724740) (lf 3375457) (lf 8191291198819703324692) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 1135032459483644004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134154513055892) (lf 9372080991117006307372) (lf 134154513055892) (lf 134154513055892)) (node (lf 1974385) (lf 1022439171270885398) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477269) (lf 117656804573212) (lf 8191147090228696973344) (lf 33537319477269)) (node (lf 16980091067) (lf 963869282075574300) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 8486511179185817124916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800631) (lf 1130525564072607792) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1613957) (lf 3162371) (lf 6493992581253686394892) (lf 1613957)) (node (lf 3154485291) (lf 1026916381478387758) (lf 8191327255104513048646) (lf 3154485291)) (node (lf 5436416069) (lf 12080037940) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 8412724221582542372950) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3424567) (lf 5903633724897170210836) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 1008919575289135182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 131956831289446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941707) (lf 1044959917515800588) (lf 1941707) (lf 1941707))) (node (node (lf 117657878806662) (lf 3457393) (lf 6936804516513626652694) (lf 117657878806662)) (node (lf 66524279136297) (lf 1135039056553410672) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610110881943) (lf 1144009971319881774) (lf 122610110881943) (lf 122610110881943)) (node (lf 16174948529) (lf 1044959918455324698) (lf 16174948529) (lf 16174948529))) (node (node (lf 10625756950164750401552) (lf 131950455947292) (lf 8560145022098342395936) (lf 10625756950164750401552)) (node (lf 17114325167) (lf 1026922976333217820) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418639) (lf 9372062981116543303732) (lf 69825364418639) (lf 69825364418639)) (node (lf 113643491687329514818043960) (lf 1022431477239513148) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 598057) (lf 3260685) (lf 8560117989505461846028) (lf 598057)) (node (lf 33538393350181) (lf 837768495797583924) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 15033172022) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 9298239996915272777818) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3195205) (lf 7010483405318030360596) (lf 5436088337)) (node (lf 1466419) (lf 1135024762768031830) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 9150368781461153497132) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389501029) (lf 1130525561790906382) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780629) (lf 3375485) (lf 6936714446720102334490) (lf 10805780629)) (node (lf 33539064422427) (lf 13825064988) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882073) (lf 8855446057362144362542) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023603) (lf 1022413883442593828) (lf 2023603) (lf 2023603))) (node (node (lf 88255274414891845003001860) (lf 1105974) (lf 6936804524210208047140) (lf 88255274414891845003001860)) (node (lf 1548449) (lf 1035945568885194780) (lf 1548449) (lf 1548449)) (node (lf 1144036915530088654) (lf 1135030259721961526) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9187586568371679461560) (lf 1044959921273897028) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 155659) (lf 14093884496544902529086) (lf 5534689831825006821388) (lf 155659)) (node (lf 783718705347707014) (lf 16912539772) (lf 7231952435987167510576) (lf 783718705347707014)) (node (lf 1646789) (lf 1117019159478976540) (lf 1646789) (lf 1646789)) (node (lf 123709622460577) (lf 9372026955618059157562) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1812062219) (lf 3162395) (lf 8191029986742780477454) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 126452897726518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756332376204) (lf 136353267253326) (lf 129756332376204) (lf 129756332376204)) (node (lf 132506789404901) (lf 9298276031209849946212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013707411) (lf 3473751) (lf 7969822183543728963604) (lf 12013707411)) (node (lf 101716973740197) (lf 1080987064797626464) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 8855419034664868462636) (lf 14698569875) (lf 14698569875)) (node (lf 8523735119) (lf 1022401787874983958) (lf 8523735119) (lf 8523735119))) (node (node (lf 981886983751221386) (lf 94567060045852) (lf 7674584212968361459744) (lf 981886983751221386)) (node (lf 68723570860085) (lf 1116987273641295900) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150593986187843141784) (lf 7896044232040197341236) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072821) (lf 1022439172344627238) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597579) (lf 2089201) (lf 6936669403027247153164) (lf 1597579)) (node (lf 11342766245) (lf 1135001673023848492) (lf 8560136028093227171896) (lf 11342766245)) (node (lf 127008023044291) (lf 136350985551916) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 9298140911126400680014) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887652990688889487364) (lf 3260711) (lf 7305658328797149446158) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 1080966174076698682) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606508239) (lf 139652607492186) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052579047833768) (lf 1022407284762116108) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12147925139) (lf 3457381) (lf 6493974572352735019030) (lf 12147925139)) (node (lf 34638441930791) (lf 1144039658738401380) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 8264952088618760306734) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510795824) (lf 1022407285701640218) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4093911069) (lf 123151744991237) (lf 7969822190140798730272) (lf 4093911069)) (node (lf 16980091061) (lf 1035926877187244060) (lf 16980091061) (lf 16980091061)) (node (lf 8389402653) (lf 8486529193584326639668) (lf 8389402653) (lf 8389402653)) (node (lf 16712130791) (lf 1022421581366280248) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 319495) (lf 3326211) (lf 7231862344203410636812) (lf 319495)) (node (lf 3959775243) (lf 1080959577006932014) (lf 8560289163674697580624) (lf 3959775243)) (node (lf 7047094345) (lf 119858847760436) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 9150611998930776129622) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7600842263877932630150) (lf 3277113) (lf 8559964871516177481748) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 1135020364855738446) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 136355548954736) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958091) (lf 1022405085873045518) (lf 1958091) (lf 1958091))) (node (node (lf 3825410071) (lf 3391859) (lf 7674701301061115166742) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 1135043454465704056) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976631495) (lf 9297996778346138517550) (lf 122609976631495) (lf 122609976631495)) (node (lf 974947) (lf 1022418281220735008) (lf 974947) (lf 974947))) (node (node (lf 1335331) (lf 138547391594524) (lf 8560181050895361425440) (lf 1335331)) (node (lf 12819341473) (lf 1144016568389681180) (lf 12819341473) (lf 12819341473)) (node (lf 140202833862875) (lf 1116994970222805046) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905775456473) (lf 1130525564877914172) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384583) (lf 3244303) (lf 8560136003903971360780) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1026919680013271092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 16912449590) (lf 1663115) (lf 1663115)) (node (lf 57731273498665) (lf 8486529217773582450784) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456911) (lf 3342661) (lf 8191075026037589147668) (lf 11879456911)) (node (lf 12550840499) (lf 1008926172358901850) (lf 12550840499) (lf 12550840499)) (node (lf 16175079633) (lf 8043591158634331406380) (lf 16175079633) (lf 16175079633)) (node (lf 1974509) (lf 1130488178797658132) (lf 1974509) (lf 1974509))) (node (node (lf 14563942553) (lf 3473789) (lf 8191147086930162090010) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 15301640220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900407449987383320) (lf 8486529190285791756334) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1859795) (lf 1022424878559035428) (lf 1859795) (lf 1859795))) (node (node (lf 125906229436579) (lf 14362386518) (lf 7010609514903689986084) (lf 125906229436579)) (node (lf 1450145) (lf 1026940568519524380) (lf 1450145) (lf 1450145)) (node (lf 6510338081) (lf 1117019159478976566) (lf 6510338081) (lf 6510338081)) (node (lf 1007675) (lf 1044959921408114758) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548899) (lf 17114783983) (lf 6493920523659648335884) (lf 548899)) (node (lf 1035923583015338118) (lf 783720902222528556) (lf 7305757426680649449520) (lf 1035923583015338118)) (node (lf 1630279) (lf 1135039055815114780) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 8043744299713359953998) (lf 1859683) (lf 1859683))) (node (node (lf 10403029131) (lf 3211553) (lf 6051252710184853962766) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 139646432886789) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 123159664394326) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905372803303) (lf 9372026979807314968678) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3277145) (lf 7969840197942238478356) (lf 14161207443)) (node (lf 103916265447573) (lf 1144037459715145824) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449541) (lf 8855464070661142249516) (lf 16443449541) (lf 16443449541)) (node (lf 16175194287) (lf 1022413882503069718) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214830107) (lf 98964972404764) (lf 6789149504627947126816) (lf 2214830107)) (node (lf 33538661785629) (lf 95661135872028) (lf 33538661785629) (lf 33538661785629)) (node (lf 6107521051) (lf 9371783757939645825076) (lf 6107521051) (lf 6107521051)) (node (lf 2007221) (lf 1022420481317765168) (lf 2007221) (lf 2007221)))) (node (node (node (lf 7158066364012550996100) (lf 2072825) (lf 6789122472035066576908) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 810743599498428462) (lf 8560289150480558047288) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 102266258800686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 8855464089352839921742) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731940491) (lf 3457325) (lf 7674638246268285353998) (lf 9731940491)) (node (lf 8781442908838841073806) (lf 1135009369605242938) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491847) (lf 136354475212896) (lf 131406606491847) (lf 131406606491847)) (node (lf 909411) (lf 1022420478901846028) (lf 909411) (lf 909411))) (node (node (lf 10256632912558071889926) (lf 3457383) (lf 6789140491931134230550) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 1117019160351539302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 9371756733043346669614) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194321) (lf 1022420479841370138) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093878285) (lf 125351036682245) (lf 7674692299359418548256) (lf 4093878285)) (node (lf 1564735) (lf 1144013269854748700) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 9371972909123995729972) (lf 53332690034767) (lf 53332690034767)) (node (lf 16577781975) (lf 1022435875017654328) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1368199) (lf 3211529) (lf 7010510422517748121612) (lf 1368199)) (node (lf 11611234443) (lf 1135002772535476270) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 131953475846196) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 9298239994716249522262) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3440955) (lf 6936669407425293664276) (lf 1140973581)) (node (lf 16174686383) (lf 1008923973201428566) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540187664) (lf 139654620758136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056395) (lf 1022418280012775438) (lf 2056395) (lf 2056395))) (node (node (lf 5972893717) (lf 3252619) (lf 6125039693076896153626) (lf 5972893717)) (node (lf 16711622837) (lf 1144050653854679160) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 8486430111093989425198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023669) (lf 1022425977802244128) (lf 2023669) (lf 2023669))) (node (node (lf 12013838499) (lf 139647037456412) (lf 8191327234213792120864) (lf 12013838499)) (node (lf 1564857) (lf 1026933971449659420) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 1035945568885194806) (lf 140202699612375) (lf 140202699612375)) (node (lf 16712114393) (lf 1022435875420307518) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1384581) (lf 3178773) (lf 5903624714399380570126) (lf 1384581)) (node (lf 103915460059301) (lf 1116991672560844852) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 119859250413626) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755017) (lf 8855473106447699329120) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 3260743) (lf 6936714443421567451156) (lf 14026940557)) (node (lf 12550824083) (lf 1117012563281772634) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9371756731943835041836) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 1022408384810631188) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738724379) (lf 3408255) (lf 7969840201240773361690) (lf 50031738724379)) (node (lf 103916399648923) (lf 16912449564) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 9298194936729743179822) (lf 14564384921) (lf 14564384921)) (node (lf 2007157) (lf 1022439172210409508) (lf 2007157) (lf 2007157))) (node (node (lf 8412490009117514285188) (lf 15033475168) (lf 6789194543922755797030) (lf 8412490009117514285188)) (node (lf 5570601027) (lf 1026943867054456860) (lf 5570601027) (lf 5570601027)) (node (lf 6510288977) (lf 1144052852273938486) (lf 6510288977) (lf 6510288977)) (node (lf 2056379) (lf 1044959922079203408) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335429) (lf 17114587327) (lf 7305577262904345001996) (lf 1335429)) (node (lf 3825541159) (lf 981879285692973100) (lf 8560136023695180660784) (lf 3825541159)) (node (lf 56630687948871) (lf 1144052852273938460) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 8855401038958056620110) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3178789) (lf 7231844330904412749838) (lf 11476787339)) (node (lf 34637904994319) (lf 927843786880041018) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 136353804124246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388489) (lf 9372081028500401651824) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3244381) (lf 8560145015501272629268) (lf 1220629)) (node (lf 134702322458773) (lf 1080989262411497479) (lf 134702322458773) (lf 134702322458773)) (node (lf 134154915823812) (lf 9371981911925203976236) (lf 134154915823812) (lf 134154915823812)) (node (lf 17114718415) (lf 1022424877619511318) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537051025421) (lf 102263507337244) (lf 6789194540624220913696) (lf 33537051025421)) (node (lf 11658617006051033448476) (lf 1035923578652311580) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1126021967331868874) (lf 8855419039062914973748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8121147479) (lf 1022425978875985968) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 565253) (lf 2040049) (lf 7674566187574735667212) (lf 565253)) (node (lf 15637815465) (lf 927837189676056622) (lf 8191327249606954909756) (lf 15637815465)) (node (lf 4899528773) (lf 131953073193006) (lf 4899528773) (lf 4899528773)) (node (lf 8707908163813707907236) (lf 8265123247394833252438) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1171471) (lf 3211569) (lf 7674692289463813898254) (lf 1171471)) (node (lf 1450033) (lf 963883578881130574) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 131956697071716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 109412288176133264657432618) (lf 1022431474018287628) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118207768879251) (lf 3285391) (lf 7305658333195195957270) (lf 118207768879251)) (node (lf 1515577) (lf 1144040758115811430) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 1008901980485500974) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175177905) (lf 1022431474957811738) (lf 16175177905) (lf 16175177905))) (node (node (lf 10625756950164750401552) (lf 126450682527751) (lf 7231979448788838760480) (lf 10625756950164750401552)) (node (lf 69823216672815) (lf 138546787041308) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 9150666023434607001652) (lf 69825498701903) (lf 69825498701903)) (node (lf 66527500640313) (lf 1022421581634715708) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335889) (lf 3326217) (lf 8560081960708442816524) (lf 335889)) (node (lf 12550758563) (lf 1144009971319816199) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 12482723894) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 9371954915616207143002) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3309887) (lf 6051252713483388846100) (lf 2214731789)) (node (lf 16174686381) (lf 1035945570965700694) (lf 16174686381) (lf 16174686381)) (node (lf 15101206735) (lf 6862972516317008347180) (lf 15101206735) (lf 15101206735)) (node (lf 1941613) (lf 1022425976594284558) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3449251) (lf 7010483408616565243930) (lf 10268893333)) (node (lf 16711622809) (lf 11677319196) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 8265123225404600696878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 1022439171941974048) (lf 2007219) (lf 2007219))) (node (node (lf 1351717) (lf 11678048302) (lf 6936768495413189017636) (lf 1351717)) (node (lf 12685090977) (lf 1135020364117164060) (lf 12685090977) (lf 12685090977)) (node (lf 1008928926708973774) (lf 1080983764853276726) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 16712016089) (lf 1022425980218163268) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1646737) (lf 3293461) (lf 7674512145478718750734) (lf 1646737)) (node (lf 97318390243469) (lf 1144013270325116980) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624713357) (lf 131953878499386) (lf 13624713357) (lf 13624713357)) (node (lf 62129454227497) (lf 9372026976508780085344) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7674638256168252850316) (lf 3457359) (lf 8191093040436098662420) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 1135026961925505114) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 8855274919476792344620) (lf 1761491) (lf 1761491)) (node (lf 1957999) (lf 1022421578950361108) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426366930954) (lf 113258757996549) (lf 8560181047596826542106) (lf 10404369013426366930954)) (node (lf 9224227824150620029098) (lf 94561624227868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043033) (lf 9298276001523035996206) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566565) (lf 1022418281623388198) (lf 8389566565) (lf 8389566565))) (node (node (lf 1368103) (lf 15436128358) (lf 7674674288259443916838) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1135030259721961500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738332016672) (lf 8265123232001670463546) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 14020088513050675347516) (lf 1044959923018727518) (lf 14020088513050675347516) (lf 14020088513050675347516)))))))
set_option maxRecDepth 524288 in
private def p41662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b43ff93b7925a257c4b653b59222220e4b188828b1b1634043539182da4e424a7c96b129e1d529d9c4990a662b029d8c1bf272b4e5444353af922621e64b2887899fb0e3c67e53ad99ee0e3c68153ab889215ba725d39310ad38d644c81c69c4b040c09c4e199c3216d42db85b91c49386670c8e350b82392a70cc5c30b8a38629d4ce270b8e38fa9d3c5bd0b7e385a9d2c1650281218e46688c082ff05fc43153a3886e131a9d0c2eb05da3622463c95f118d4e7e3c1939d92be25464a88754922b255c48a539b912a4e664b1886aa72f24549cac9571131243e3d4853b121e19229c9c96510c54e4607c8086a71f0eec1de8d44a71b03ec043538b90c625944425389960e2c2404353878ade216e034885b122d4e16226815b0bfa15bc26d9383922a255c48148a192ae2282597cb2b165e021a9c0c0f1010d062e0b880868313062c015818885c30b8c1708086a6ff0b449bec71705714dee28383fd086514a611181e28a4314843ae8528a6f31fd438f847310421d942cf5377a6ce169436e850f0a1a095c1298036a6eb0ff41fc851ea6e70bdc17a931aa6771fbc1dd933a921b257c486537181fa021a46dc8e311b54be616782b492e70b3c15c4937929224da407c7ef07764be23a8c97311a61fac407875106d54dbe9488966a6db4c4c36e536b8f461c24406536981de03329b3c6d30ede16929b2c41f0c914d8e3af82f50a3e102401b536189c213029afc46909114c7622f8086a4ab1fdc929838524aa0bd417b931c911f258c447535d91364d6e42d8068a4a71fdc36d825f04c2494a9acc899119b255c466535784761aba468c92511a14d262b89348a6ab195c356493d8e06203235fc93d0d7d4d4e378932f88e64cba4b4c7f70b421dcc1c3485190a225a2429c85312ce1ffa9a8c7f704b60f0c1c1534f84b61b729a6c7f704b60f2439088210ece0e1a9a5c41509114d2627f8558a68f1d7c3b98522a68b1fdc12d83c90e420dfc3b38820a687158429148138fd6204a9a0c7f704c2060c1c2533f80fe020c0e6533d8e2a4b2a99dc7a710214ce60898146a66f1c0c3d3880ca66b1e3c2915333857e0fc22aec5030a0a00da2abc55d0eca155a998c7110fd61e9c1df880ea65f1c5436e532d88ea11c401b532b8fd61e8c384880e8c9f186c32753298c3e1c6c21887b70cc94c9e234930aa64b08d4117863ca647187c31182109277214c49d86bea6431614043491b92d6246a98ec47926394c7e0528181263b11dc01b531b88de11ac01b53198066061a98bc3ab0df60a3a98ac93512f14c4e3108623006d4c463d285c710194c3e4b4896b128547a6116822723d14c3692c8940a6171bf496553098e064c1e3f5880ea60b1bd436e530384b60ae2980c61d0dee4b2a97fd2f512e524d64af8934a5fb091c16082a2a5f725e4406490f926e252448752f985da0daa97bc24b05da0dca406c7eb10194bd64ba89669177252445d52f3841e1c7410952f180ae083c38e9296a5df0d3c03488cf10b724fc42d52ed87f210d2195c045045e074c0fc432186421d7c19540bd80820a0405e52eb90f205fe4b2889682fb05fc007817ca5d3037c0de52e78222043c3ba52e585de0dfa971c7670ee61552970c53f0a8a1dd28e6d2e1239a11048e852e1888611348e552df808605a404352dd8cae116495952db8f2a0c9296cc1d303ed4b5e19283210f161e5411d86aca5ab1e5c19252d380b20fec2348432a5a34b2c36e87f5031d4b3e118822f051d1aa67ab84411eb112d625a83fb086510e635492cd087210dc25483f909114b36229845509111aa625a86a8a5971fdc12a86dca5931c6c963c4690db94ace02b92b2a58b015c1198086a587043409952c184520d2a95fc185030e0df495ec59d0db94aee086816902654ae63fa929b256f094437e92b588da1b72959c213006a10da958c5510a9e1dd2957c455095213d2956c05908b2021a955c04125454aa608d8501030d4a9e30f87f30f661dd2952c28525354a8e086831902654a8694d929f8dfa0a3a94ec4630fc21d04357529b808202f294cc05725314a5e11792968003004400081e30dd2079a1efc3d507d20f7c909529780ae074c10942a7854e4a5a94cc213003e021a94bc0570462085294ac013000e0004034842110aa23c64b188f089d713ac043435d86ba0d7c043529388c6021a93ac5010fea173493a529192ea234a947c7eb05da1e9c1b9926f101d4a36236928b8fea14042cf5251a4a2169a930c7f524c14a263fb8255074a0e0a943c6fb07620a4a1b7c7eb077a1c44125881324de0dba932c6190f061ba4932528585de0ca2941c61d0c754a06443895710dd49fe280927d8fea11b42d2527b86ae0c92493d259124d49e62058036a4ef07c404352698fea49a293ac4730b3d49ce3fa85070baa11cc2d352718c3a1054321526b8f021bac1cc87fea4c314042d248d58fd649ac429896724c2235442889771022204c3a586b30ffd49861b6874d24c149be4bb926d92d62352935c7eb11a625cc1b68751102149a628384730baa167a933c2eb06d520163f88804a4cb078431752638fe21e3c37c8804a4c30dbc35a87fea4bf117c357525d90d6258c480525b85ea084a92cc97512e5495e3c78804a4ab16943b98384a4a71694928c50d0a1e00da354c3fb08751a9e35380850d51) (ReplayFast.packedGroup 6 0xdb2a1dc2f9005a0612a1cc09d01a54fce37a93f2a86f187420a8525286b4b9c099543381ca50c642b88c3059550be0f98322a85b08b410f8962a8571404a14c4150a3d509e3c99282a84b1e349415423882a13fc2b887930a3d508626f941f88d24d2e37a934aa83b02749b4541b813a0332a0bc4df08d212f2a05c2d505a6021a9fcc6f50f264fce20a9282a7c703c406853dd81f607329e4c5430b1d4efe11b81fca77308fc35542dd85ba0b6404353a3822605029c8c85711860b329c2c5630f814dde125837291fb23f4486853a897f1b3c25f536587f210da9b1c2f726c54bf601c93c8a5ef1fa49dc52a38fea4dda947c053282d499e30e93f8a4a3008c9d1490f8c36243a712c7f524a125d6073938492d71ea49b2443980b210e24b2c3bb251d258e30d940a92bf1fd49f948d3834e234a4aec7ef24cd255e0268e2492ab186c9df49538de24f8a4a6c6f127b9252611e93908aff1ec42bf4529807a14a24a3c70725f924fe1dc92f6926305a4951464d8c361932315c6190c55048e01d81228c93186c32441e5807a07920f3c03d03cd078e01e81e2880700fc2014405807e1012057c039015d02c601c80b0815700e405540ad807202b2059c039016504ee026813a8273013409c413d809a04f209bc04d026d049e01d81268187012c06140c78096031a064c04b019108160278204840f013c1034203809e080a094c03b0251101e01f84068413013c104412580760492211c05108451096028842488430144210442780a2109a408c7eb1021192e30d864a925725ac495485d92ea2172482c975126123ae49f88ea915f24fc45748a3927e228a433c93f10cd21c649f887091ef24fc48248f5927e23da425c957109523a64ab88e8915b255c456488792ae221a43dc95710f5238e4ab88f49173238c45c46bf92921afa49cc949128d24b64af895c918b257c462492192be24b2470c8e1124123be47088ee9233238448c490991c2242247dc8e111f52496492893891bf249446f48dd924a2372461c925118522c649288b0914b2494452484992ca2122473c96511cd22464b28890908f258c42348a992c622a23aac9550ea9217e4a9875490bb25343aa406990be01a242bc85d00d1215642b8068909f21540344019909e0062426c84d0031212e42580189093212400c436b8fde0daa1b9c7ef06e50db63f7836c86e31fbc1b848158fd620522ccc7ed0b3118b630c862c8c5f1864317540780b2501aa02c05328094e9602a93a4a78b1e2c9e2536980a64da29e3c61f278d4f6637793d8a6f701649bd537f84a24dfa9bcc5d926f14bc611792f0a5e7015c97940bd81ea02f292bc7f124ad4c9630e9324a5db0164976531784aa4c5a99cc05526714c463879310a5cb1fdc97244b580b212d296cc22f25b14aee02192baa5bb08d496e52c380864b0a955c16925554a76120929ca833025c952420f80ae083a108c0570421084e02b8212842f015c10b443780b210da21dc059087510d602c84348867016421948218fe6208210ac057042907de02281f6a4b7015c92d45a38fea168a2d0c7f50b410e1e3fb83868b4f1fd42d3459f8fea167a2d2c7f50b49077631181dc87ff18841ff4133808604ca067c053019d034e02980d28ccb187c332414380aa050a0a3c055028d051602a814481a3014c06840cb80a6032a066c0530199050602a81408c7b187431e46418c3a1902331c61f0cc5198630f86608cbf187c32f465d8c3e19720fac04503e907f602281fc83f301140fc41fb808a07ea1bfc7f706fd0e063fb838087071fdc1c143858fee0e12935c7e924d518fe30e863e8c871874321540980a65022013c045004d18ee376863aa7a31bc49e853678fea4d9a991c0572645211e4238018a82f032c04f941581421b72a09c6d504c2097c3ba94118a12142c01b540f8daa1b4c0539312a81b47e490683332289502e384864aa81303c42539404a80f128c1fd8434a80b0284066540380a6015c15b54019922171c65053ff8dd2078413753fd997216e465653fb80b2155a9fcc6230daa07e414853f78e221c246bb53a3805e11d49d1486b89fe14922c6c78910d5162e2c5858c8aff15fc2ad53f588d2130a9f9c789236314043ba5191a32243bc18191b0804f01bc01381f8a7e340ec0d990e6a7df008c0128186a7db0d5c19048538fd2214a9f5d25912514fa61de83b915314f9e50d8a15077228729f2c61b0e1a1eac9f253e1877a4f829f2c2010c954f8e16f8296a7c31c443a8c7e90ea14f6e021804727b54f7e3bf86e70fff1fa43ff53dd85be095414848b7929222da9edc5830a414f66020804709de124a97ac1991e59499e1259266a09b010c020804520991d463ff92f50ea123fe4a488fea7af170c40653d591a640e40cc915c91a706440d2902e90a7214c46953d38bde2db22a0c5410ee94f160218045278943e63f7824b07720daa826d0f9231a069482653d180820114168825105214f3e0d289ce92a3257c27b8950a79b07847b553cb84363e4a725ce4b00d14f260348e4b01654f1e389865e8c7718743c3869d0c754f161ab8326a78715d42aa492f929224ba435c5830a490316025896310d603129e0c04b01894efe3848648a77b241449f889a90b3255c42c8068a77724240df88e111394ee63bf86e70c320c9c19281df0712)) (q (ReplayFast.packedGroup 6 0x357c5208d610b06147c290850502624c6c35255f388da4d0424884892be303dc94d55ef8b5a0e741cd8d31187a1bd43ca84152bde52ec67155ef8f2a105437a94bb2bd63382698cd2f1a6234b4af6c7932bd751dc94655e98c6e1492af3c1f30dee0a3aaf2c3570645578e4958942aa5354a44bc55e189fe163aaefc67b0c55256e495895aa9e324bca7855dd83e61bdc938494b9172252a352c6f50912124494180f70d4a1a8c04355db852e0a4c0f58257006d5766334862aabaf24e439655cb870a0954ae555d58eca1f9aae9d259101957463c0838f0ffd573e2d78b5eab9b11cc94555cba4fe3382ae4c4150a4d532637b94c8a8271fdca0955c7a61a1caaae2c115022e570e3ed87cf0ee957060d0953caa3300c4015813f2a31078e18181e2a5a710dc21992d32a0d56fe0a195bd822e04543ba55bb812a03ac94d8753019656e623487232afd56de47d8874ab6b0374056886511c6126421055b38e3a0ad2ad8d5a3109d5336081812689271aaca6686b08917124c363848aa777039c9dd84d4ab5f0bd412f8384ab5b048c1a588d110fd55f621f83f5024a55f420155ab8c8e0812ad4c6f70c79569e073890309aa569624a87529167191c102842711f622caad1c8a904060a6406555a18072038c427559f894e120436e44bb8ca212ec21a559d8ca6152421b559b81be00e4026810310aa21e4aca55998d921b6c2475597834a02caacac1a50249564e0828191024956463ca8642ab1f23ec44644c587ea100a25fc4bf0989563638c8820ab171abcac4c0810b1d561e03d858eab0b03dc27a53f58e3e4fd2ac1c7570eca148aac0c6c10d9e123aabfc6fd29bd55f64778880aaf705bc2c74e538cd2394aabcc08500fa13d2abbc08f018955d608993a4aae7111442c55718d8e1b6c147556f86a60fc2ab6c47d090a1b72ab5c225007a01340a7935aaad3055c08185330275559e2c787890f5e1dd2ab2c5110a2e1dd2ab1c4ad019d02de05b8036aac30bcc1b0555f8c1a163aaaec1190ee9556e0818124aab3075c0fc5557862a04ca18fc23b00624b9c18f95558c6a07e2aa9c22f041d554631b86b0aa9f194c356554d8fca0d82aa5c10503320492491c871124555261d89256aa8f12a42a98432aa8b10d434784f4aa87164c0bd55418146061aa9fc2071152227aa9ec08b278202b49c9886caa77048ca848138a7174e2c056553985e600daa9bc74109e9224e04580c682f704240bd8139110e224a3a9c09501d603323a7c74f0ea654d69839533a4de0daaa98c23703f154be0a6951f021221bc4438138aa5b07440f382070c4a1914356531d808e4c7200ad35b00d2222447d813b002a1082a95c5070ab154a649687c2aa4f1e5c2ae8524aa4b1dec3cd87c312c2256449792590c561acc983485d90ba2562a91d3b70c55548606d80d92345547e04793c0a1f7039c06e909a89b300ec01f803d21f5134e269806109b154762268ff6aa373fac7c686471ff93a06740866b1ce95466a088558a6cb114c9b2551784a61b72a8ac92d12f1544e0e881e2aa2309fc0fb550f808e0104246550d80fe0732a85c0ed01a1542643c8884aa0f1c6c36e5505812e061aa81c09d030d54063888814a9870ba4a6154ff844e4d6aa7ec86710f953ee12d8386a9ef4d6ca7b54f98f362042a7bc9170ad553d60898142a9e71e5c3ba54f183be18b2a77c71b0f6e10c432e54ed88ca1ac2a75c1e10f0618b2a74c38f12b9539e1d2948aa9cb0e541c78bb0a9c7094415c54e18f2a1dd2a6fc2510db953760f083069a2f1b9c3758d16a9b74ac4260541385de504c97254d98c4a1012a6bc3770ee950be3ca942ea9ab1edc3ba54d389be11a4a3fc71b28fd53463ca9282a99f025401b54978e42525aa66c7af0cc935d63888d74a9730f0ca5c54cb82be0502a64c1f30c79531e98a93e4a98b1edc32f54c38c361eac9ce54c184c20e0aa5fc6670cbd52f605f82b8a97707cc32154b984b651f2a5bc251059e0a4a9aed35d037952d642c886ea4f71e2c93d54b38db60a4aa58c2ed06d952be0b28144a95b03cc2464d939b2637041c68e0c9b270e6c1ca8d92a95711a42ef54a984660852a53c07d01020732a52d4a507360e5c69054a59b820e7467954a382da073403e8360a6db060c0c0837d26d9528627f8522a93f102428f549d85de0c92a4dc3d910410a1e14386dca93305840a05497878e2082a4ac87910a9524e0f994918dee190aa47c3c52911523639186dca6c7140493f818326c5522e12a837e9bcb0bbc3ba4ddf9bca16a46ef548984aa51f2a43c25f04c21572a42c0992535520e0f5828ea90311b42cf547f886212f2a3ec3a325c94fce34893f2a8f70f0ca1f547991c6240aa3bc46d0dea1054a158601091151d633394738ac21f02a38c5010a3d4bfe97f87fea8df1c7432e546d83ae07d2a35c3f9086551a6280942b27e61054232858f02d6149aa33c7190f66115c232865ca8cb1c643d986650cba08d4358546389fe147aa30c235041d517e20b84bca8bb100c4778068a8b74a3c26054598f82515e4828958a8ab1404207851e88231bd42089282a8a70cfc19154258de65092a28c09d0195513e428895aa89b058c0a0544b806610d2a24c2410d55511e3bd866b0f85511615c82bb04b2084aa21c8c310ad51060b48132a87f096c1bf543d85d6) (q (ReplayFast.packedGroup 6 0x5bce0d496f1837e4bac09256ef88a612e4a35529381fa4a4ab76c2a9042200b406756eb88c6536435556e9807e11249ad56e7811e030a469c8d32022065480d56e58a663caab6cc62d125724ac499559781be565a013c6d51caa1874b6c802701724c4ab71cffd0be63ffab70c09d26255996b328bf6adbf0364a9756d98daa5b62b6ed6cb1ed23eac1828efaadb7036477056d9852a394c14956d78e523d626ccc6471b315b1e1808155024536ce0a58db1820604da6d7c61d0c3e36bc6d986711b614f2eb6393cb1ef55b561829512ada71d0c35356d1a6b621f409256cf81d65b3604a80ca9cab011402082949c9f1b543b8861d0c461d6c149828f2caa393a729c61d0c4654c2727c32503f136fe30e861f1caa394c7274dbb9b7e36eab65d6cb1dfa0bfc77a56cb86020c0c7b556c99f020c0477b56c7844e08847b256c5807e00f47b756c3ad86069c0ca8eecad873bf40c88f36ad83037c0738ebe97fb5a745fe56bfacf23d1ab5ec6fb0eb60ec440256bb86325972b5cc095019d5ade49d872cad6b5ad47d4821d1f255ad611582211ef9266e22b899aad671d14a2456b1812a3b3ab57c29d1dd15ab60cb8f42946f1b8451b56798c3a187cb3c4f07829a054c79296451e0d4ed609c93b50ad151e62979478acf359e4b4496ab8ce219ec6014dbf8cd236fab54c9170add5a9e961806d2ca959160af9644ad4b4e6406156a382fe06fab50c8952d3f220c09b565d8c3a188cb2e569d8c3a187c5fc866b17ed5a6eb4d8e6f0cf639dab4dc66b0ce239c2b4ccf351e5e0c0c7765697895a10d2b4ac6271ea95a4e0a68138ad2323ac444568f80a20134790568d805604cab45c7630ede187c310855b0ab212a421a56898c3a187c606866b18095a1e30f862304255a162fd85f91fe15a0e30e8623047607e2b40c4b10ea559fe49288569337187c3108543086d265e4cb899b010d59f61998f10acab010cb2a567b9ef63c341818fbcacf3187430f8c15980e30543348c0eacef1184ac384f4aceb01a44778406ace7187430f8bb1175e19a45d6567192ee49b41b6566f8c3a187c038806f0d5559b67b181970352595c7a38f0d00da4b0ab35c1a9035a3a9ab34cf690c4e3ec2b33d6671d5a065c0d48eab2c523a9ab33c1ad034206cc79696291de159965fc866917f5595e0cb9656a887510c163565f82e2021c11e965eacc708045dd566186560ad2b2fc2390521597611c81f8a753201c70c93a8acb73d3c7a483031de159667f68ff90a663c9ab2bcf47035206b47868ec72cab043404b9312aca7187430f808301021aaab28c4630e8a03f427a564f8e061e6c98354c98f2a53229aac45926a9593642d8568a8f311342f88497084251e426a564b8d821b2415c5649865658ecb23c6f7250559160858132ac8721e40935355846a4d52b20c473098558fe1198212ac7b042c0af8142ac77074c0fa563981ea4a6ab1bc2f504be0dfab1ac167026558ce33294610cb958c6321823b250558b6b16927ea2cf459c825819921ed58be37e8294a983060ca60562d80420bbc3b9875f26c61024b15c5272c5305ac96155df8ef6577ab13c0f501fa1232b12c3f10f9a1f643ba54ad81f652b2b11c6ef09e65886079848eac3f1d1c1f8561d81da5142b0dc46d0b4558663d39306a8ff11a4270947eaba7574c4ac5617806207e2a14c7932851585637396138cd630f2a79c61f0f6e53ca9a1c11f268553ce27f94f292d74bfc406461b8c3625aab08c7730b36494c1c3560f8062083ab06c5d71041582e0b18144ac130e141e88386ac0f25bc49c872aac0b141c2aa560388621edc2aa53d78f4a4f5ab00c8510ffd57fe2cd9254abfb216471a55fb8dee0a4aafcc4c90cce1caaafbc67b0f8157d617f862cabe70e9c93155ef8f1a2012964c61f25915796200862aabbb25e449687c0aa73094c12b9538abaf236c4be9306a4e31e4c93855cf92b618b2ae5c713173d571e2e59480917f038416380ab272622faa3bc95b0f8119263e094570c91514e17992e7065135a698386b906d5357e3e1893b925a251245ac93b1169352e35f885e9a6708ec0fe4d2d84920daa670c667057e1cb2522c4150c75290633393f8946f1c0c3cd867b2b8e4c1a392c4df26bd10e6ae78a4127be0e241ce839b072a16b461b8727100e338439282ef2b96357c3cb82ef0a024d040c08a37148629146718d6906ae4c4c23686fd0646257c2cf81eb0f5e1ec401b843919cf10241ff4a37946e21046734cdb84761aaa51bc25525ca0edc28082ef0efe1b8c381928d0b66204c4bd892f18821e5c2c1851f080218bc0ef95e48e4b1fdc6978a37146a336c6968d3324ea495412a846d0dfa160c0c0818326c64c4c36e895f0f5e1c92670c77f0dc61c0c33d8d4b0f3634b467082ef0f2e539c61e83b7260d352e61a85010f360bbc3cb8c3d260e20341db85b325ca1b6c2cf4c3d92f625e4497892d0c5a1f0c0ef94529483290461e839d07360e546948d4b19be35863cb95dc9a631d9c1914c3dab9e1b8c3ff85ad0eee1de43c08d311abe30f430e85010fea10549fc86f508da50ac32185270b3e0c54a3b95c31ad1357e6af88411ac152eeaeb897a9483573c3718a4107121ffc2d68781074634c2520d5cf0dc616b4af787ff0eee1de43c08d31187a0bbc20a86f50c8652ec02281ef2be6) (ReplayFast.packedGroup 6 0x42cc25880ccaad35c448b6555587ea119402680630202009400e813b2aaa2214444864511ce4d6c06a808702de468407392190e825baaab0d105063e18d490d555582764e5eac784248c6b0bcc232802b004a00740188f971f3215743cb95c3064a5a84a7986ac87e700c431b81f905e6558496a431f829604040189569110a21e418f92150c6e07e417d8126863f55a4442887902964e5ca66862505f607e2033c45f2e1e4852031c0310432019c31a914500c64834112822d23be487c1f9845908ca117c90b921b242a0c7c882977505f60d040fc8625272d0c7e031920d045a487c11291df043e47e410c80311f2e3e6418f43f380c64834116921f044a477c10f91f9043200c47cb8f9907e60c7ebbf831ea5034a0409b539787ea55a4b4884048cab05bc25943f380c60fcc17992d487e7009400e8031005615748828063241a08b490f822523be087c8fc821903f2555431b852504260fcc031920d044a477c116921f0c6e48543128025003a00c4015855d043e47e40338f971f32191432b86550d22485c3ba83f5023210148b688e511de23c444084252b2614acabd91a080c74e5c90f822723be00c410c806327f207e2031c21900624e5c90f822123f2084c11391df004a0074015855d00ce018c0808f971f320bec179812f061e53cc882865b024e485c43b887d11d657a490d817107e6559c22e84c5242957a64418635228a018c080970ca72f009400e80310056157410c80331f2e3e64bbe9105272e485c22c977923f2086c8ef97810f2e0c3c32987d12b3a57a43565781aa9a07e4aaa95e8aefb05a4097977d0f120d829cbc635228a0864bc082fb2a9a486c29982192a9a047c012801d006200ac2ae806700c6017c9cb97878f12148a9cbd54d24360d840b691a10bf24e5abc0c11f0c6a451403182190202049c43b88832f024854ab0970d24355e163cb8522aac3117c7cc81710fca5a8428b954d2ac20ca4a7997838c6e1ab2bc0c6352eea4512bbfc65504255dd603194cd10fa23acbba577d82d24b9c3e88360aef70f5c909554d82e25532bbcc65704254e5e9cb81c48be717f42f99219243a11542548432aeef083c8fc577580ce1312bb8c1992ec55dae22c8436ad4305c4232962587e6163a3c5d6a1037918d608a8117043218d490681630f160d841f69624aecf009400e845b271958967cb8f9907ae589231ac21900623e5c7cc821f044a08b48fc91df243e084c32a95bd0f2e18d2b21c7dd2b791e2e0b1878b022e3e5c7cc964323f2086c8ef830f0f6e0512b21c2fb02164414089916d00c6017c08096432ed64682babd7572165590e10c816302165d9c90f878b0cae485c01892f3041e191417d910500ce018c080802b07aa5dc407680cd028a125429584272c8623cabb8c29902164414089916d00c6017c080802b2166538cb73886f10f6048c0cc905b2edb03cc94d576785f6042c882811322da0404116976d24191e2e10c80310f16487c11089228f170bec085910500ce018c10c81011f2e3e64bb895bd0f2a1e2cbb386acaee70334859577185f6042c882811322da04540808757064a5db6bb6976f87da4682bb6c06300be5dae0c8812310f25da644b81bcaecf116422f9217242a049c43e88eb09895d9608b80312b7a0c3caaa4923842647e22e4c0dd093617b42c993c112461722bafc7bf2ebd5d8e04680acade7054cb7957618f6a176cb8a575f87da4832baec44108414ec60a693b102715d6e468888a9b63052ca848db0aeb311740435757855e484abaac17125895d4e22b843287e70fcc301921caea3225c0e3574dab7642cab79c1032de55d2e1fa853708410fce30891a107e6039cba643f3aea218448d0974b0bd20fcc0df57518b661844ba891a087e718448d085b307e65d460d681970352416c8b691052e9f043404b928d030d0fce1f9974d8c1a48621f9c89710f215c430891a12e9616042c285e907e6485428c9105024a0404081814322890fce44d88f7112e239c22393bb08065d0424a83f30866485aba5c611234215c42c28153029a44148a2810b02855d262c981a116d528465098a11010d5d1e0289572ae8b00740128086ae87075c17c431b8036008c043430f86360c3c3ba57418882125c26a573f80f601fcaf0573d809a4d72b83d5bd2e0d5cee23084a90a8610cab9cc1330f124b9ab9bc7b10f5e10dab9ac05107ea5172b99c30f03f1162e274858aae630fe49b284332e5f1c6c32f572d862e5102ac9c1532b255cae18b92ba8137026404d86dcae3b151cb8e40098076071c44b889910f221640048124ac7708bcb1d572989324f02b93c08102895b4601d96d0ae4b00ec0ab844d2da15c8e5e38bad071e3022b90c3f50c8e108ab8fc08b015d5c760b294f4ae372d9c5b585c516f15c66075929a896701040798086894f129c25986dcae2f10fc1fa84210806239c47957158e3e2082b66c4bf08d212f4ac087232d995c4e3bc87feae2304140ce957cae1f10f447284c4ae1b14cc09c570b820a0c0c091570984d202baaa8c45f2aa14e5e9cb85688c6b18d4195570782ca151c0a1570590ae5c0e468834aa9ff00f40a8804d08a253fab80c22506620d2ab7fc4b908655bf610d81d103cd5bee25c941aadf313fc2ba87890a495426a848124adef23d49ad800508415bd627a86ef0921)))) (q (q (ReplayFast.packedGroup 6 0x18cc90d87e5241a0c0c1a846338faa15840158025003a00c496d46318ca61f5488280670956416c32986312436055cab18101024a21f4031803325ae551431a96d12e4a5ba42219219242a485c319843309c21ac231ad7452436055c06f80e301ae468490c86352165558e0318101087a118caf496d0aa8b14ac82d80670202441432986312436055c092887711064b5cba2813f0272451296bc10102ae049443e84ab00c60354b9296e92432485431984f30d6118c625580630202009400e84650fb6145c90a92d7228a052c0928877110618c4043962501aa14acb68844724320d6cb4991a08c63052c031816f0c62468490b843f2b354b5e23284ab00c60404012801d02ca021c06a92d72da210fc90b94e18a96589296bc11322da023400e8465004a0594043806502a605548d0920d06b603b4b509219216614ac2a5921707ea56d2329d1051f2e3e64329814b02ae05548a2921b241a571496b95bc8ca7416c03391050202009400e81250ca6035406f80e301ae468490c90b308c60d6c043921b0c6b058431a94e1242d18d631a9144a9c300aca6cc4ad0199194e82d8067220a0c3c32991dea5b7157429146538956040403196d1087a049443e88a310ce00ac012801d00663e5c7cc80ad00220234045916d2166044c08d8119228a1dd4329921b2b86567490b8441243203c40438171241a0c0c0f386250d62138406646538202018cb68843d024a00ccb9286352432485c256865308691f4643f88d106a11956232865480cf441403381a92341019e8828067063e451418787d1052f06cc82d428d851a1b2414b47d18296477c03181010056009401884b301e64a6c0b692a104ca48341288303024e21f445195132eed0c7e012811322da06440cc91a120b605842594067887a1164231846508be485c90c921b242a055c033831f2289019e232921b08be485422c921707ea118c90c807f005614cc03388f12eba15ee24a84992ee50c7e01d80631f2e3e64089916d0332416cadd857b21650c3e882830f228a044c8b6819d063d15ee06e9734863f4414187914525b612ac2bd91a102c20c7c0318101003a1f44b68921501aa4ab4abe9216a5b73e5c7cc815702aa486c90695c52eca4b5e2a696a0895700c425547d1861e45142bd91a102c20c7c8828063020200947cb8f990fa24c7490b80d500a25b422bdd105061e4514089916d0322054c18f8063020200c47cb8f9909565b4406f80d909d35d3482d44ab80a2013c90b977923f1128e073819102a604042fe96f0863f0c3c8a28115022e00cc7cb8f99087a536490b87d1242a1124223921b243205942a59745086e10cc2749566861f44140318101005600740198f971f3204d40a5831f242e11643e89215061e1124223921b24325cec90e835b23424b6c95681710c62222c45884a3216612b421a80cf0c8a195c14c91f9281a0822251c14b0892486c00e81010066111c90c973b243a11641ad91a125b64ab4318888910e22214ace806100623e5c7cc92d720b612142bd8495094612aca8f86dd22da09e408d811903ea53840fb457b803a4ab422c8031006610cc21a857b0ca255140fb954f84f255b296bc08b25ad4b6e223921900c2052c07880f72166416c0d2808b25ae225c4368885037e4f042dd9692a5af069403084bba72602b21adc16f01f65d12187c31f242e1164882814b009a00ec0318025006200cc1ad959d097601ec06a884f10b2220c432830f0a16468425980ed20b642ccb8f826503ea07dc17992da861f00ac012801d00623e5c7cc87e52d4250441878360897711640a5804d0076018c00e803100664ab40b8920d0c62222c44488d126b6558425d81f905f60d2a318c16f234205c4285c101026a5a4c09b852b25ba503225dc16f2342116407380d9243242cc25684330af655121adcf991f2e0c7c90b87d1242a4414018921b06b6189428581f50976483496b86310c4a11640a5804d0076018c080802b00663e5c7cc840711ca239c47788831226215444094cd2a9e09e4969852b02760d142b5554fa0b60a4c07180d704a24864ab190b2a5af052c026803b00c60354b3a44bb806207d4312814b009a00ec031967508b200740198f971f320354956816d2342037c07380d920b648648598279097655b2285c35b0c4a44147cc8f97063e485c3e8921502960beca66887d11d6101a1adc31f242e1164882814b009a04d401d8063020200c40fc82fb05e6533443b887d11064d6c1ad92d70cae503409b435b803a0354956803103f211640198f971f3205b41ad91a10d5a039c06c8653243242cc18784ad0a1610caa93c02b004a007401895268fa311640158025003a00c431b855d03f20bcc3cb92d50eea1f44aa7431fa20a00ac012801d0062536418f921b2aaa485431b855d2f0a07e2af4c0e3243155560a5810100620fd431a94cd05f607e4312840507e6239231ac10110ee0fce441970c863f536418f9105006211941f992152ac2555431a81f8aac304d4012801d00620354043817102de4834a0691a10662083c06c9756aaab18941fa814b009a00ec031806911de1012a6cc443087e486c1f99214863f44140a5804d0076018c18f921b08ca0fcc90a83f52aaa14dc90e95e900d223bca6c80312ac207e2af4c02b004a007406a808702de468407380d92432) (q (ReplayFast.packedGroup 6 0xac251813f2e8a11542149219019a129a251c0c9022645b4187910502023e5c7cc84a3024a552c18f905b2b7611542fa44a381aa0324033921f092e486c228830f004a007401988811232128c90a8453010e058c0b0920d23421efc2f9856e89470324089916d092e486c88280331226468425180d9243242cc22a84ad0865244e440891910fa23ac47b80330192224c90e80d500ce487c24b921b08a20c3c0b0974508aa486407180dd0be2416c85993ab0ea6101c24a867b09a5224e2a986308193019c90f849724361144187910500c604040199145009a0324b6888930a5614c4299921d242e18c631884552432038c06e905b216612e43a94893824a21dc44189568cab04949d7856a852f19143238922819345140268067243e125c90d8451061e441401d80630062032490b85330352468432a9215052e035407980ed01f65d1c427905b2166486443788f10932224c21382990c8e5dda32ac497243614cc033921f08a20c3c88283f52aaa477c313840511ce244cbaf856a852f441432a921909060a5a32ac067243e125c90d830f220a4a540418654a52b114403192948c4b5d7c2b640c9a28a032422a84532432485496b8497243644140268067243e1144187803b00c600c49ad885510fa239ca66840705f6189431381f923bd4a56026803b252a4b6c8d0529581ce4a5296dc04d00764b5cb2685e903994b5e7cb8f9909d3038c27440c9a20a06a406491a0a52b17f4b2640c9819214ac8a28655809a019c90f84972436114418791050076018c080802b004a00c47cb8f990366416cadd84b301e642cc0b6929b241a1efc2b58911122e220c9ad813b01ba4b5c90c92f3041e11f4abf40c9a28a0324019804d00ce487c24b921b08a20c3c882803b00c6009400e8889111a4d6c48c80d5010e18c490e8531035246840b6920d0c6b1efc2b54631886612a4b7f85f5a432129e06e90b2819300cc2198495228a0134033921f092e486c228830f220a00ec0318101006204e409b8531243a12a4b7f921921660374427939901920a641078630892f0c3c033921f220a00ec0318101006200cc7cb8f99092e4684253921708ae18d490c80e7089e17d418f81a5228a416c026884f2732220c09c81370a5610cc21b84950e361954107829901925d3232ad40d0cbe05c43e996248beb019c90f86352432113c24b91a101ce129c90b8457061e441401d8063006617d421984950caa4514089916d252a42cc02592ada96a547a32ac0e700c6040402696d08beb039c2a58543228a48742fa8654a52b468407391050076018c25c921d0bea2624afe4655809a57f231ac497094e485c30691a100665cec90e910503524f4a253c49723420c3c033921f220a018c0808051088a18d490c84610352129c8a281652e8a0354b6844a7a20a125c8d08635243206a4230830f00ce487c0318101004a00740188f971f32195406a80df2ac20364043905b026e42cc0b8888b110a4834458887902460bec18191df090a07d413c84a72d720a64ab682b12529195624b91a1220a06a432a5295a3f2191c104465580a2018c033921f088a0c3c882803b092e4d748d04635a20a0c3c24b91a100ce487c073803b00c65d1c44c84972342039c18785fb038918c68fc940d098b0cd4bbd4497861e019c90f8063004a00740b7835b2432113c2629145009a18c490b8497243a181431a84b3010e416c06a80ed2b4242cc9cc849901164f0231ac16f2a19125e3189217098a45140268067243e0d6c90c844f02de0c3c882803b00c63e5c7cc8537092e18d422e921507ea10844788653909e5684274c0dd09d118d624b8537009a018c012801d0966021c82d80d501da568494a90b327325ca2318c4c5228a0134033921f06b64864227816f061e441401d8063004a00740198f971f32115c259808720b6035407695a110aa42cc9cc9393011618c48b6811b023218cc90e849b278118ce22b816f0a861814ab384368c63022c0cc80ac898b05bc01280331f2e3e640898117022a45b4262921708ae152c259843720b6559c30285a12e924872262c11322da019c90f816f061e441401d8063004a0074262921508ba0c7c259808720b60354046850bae8e219405644c5822655a21adc46106b512ae7cb8f9908ae152c20c96432c4910663e9854d2c490c3e8828155241a054cbb74067a20a0094318806702a6055c8d086552435019e31884ab00ce0c3c8ef91050076018c0808025003a18cc262921b08ca1064043962501aa03ac07b852b21664864a848957228a044c2a5916d242e023c22094b52e511066012865523421194255803b00c60404018816502e245149068303024621dc43e887f2732220c45488a311a2142cb809217242618d43299561041e4d6c14c82af2166032420c89568ca70404091969f10ed18d68fc940d2a59131631986310956019c882806302020074092887710fa22a447586530c6a485422496e9098a101c20192170c4a005c22c92ad26aa1ab48fc8645040a081c14c92d72342036407390b3243212b4b5c52d782c205b4a06465380c6040406a80f72e4a486231ac101024a220448c84ab00c6009424192192e4a113406e85f701aa039c8598569263a46842958161228a14c4299921d2dde485a319c7bb00ce0c3c8ef910500c60404092887f11a2) (ReplayFast.packedGroup 6 0x140428033276205ec90e8067242e10cc2a185f92435019e0478497243202b482d8483242a0fd421f8402800b018c0808067021a042c087811122da451400291a1029a0a5c90c843d21660364047847d06b6486c25180f720b6064c25d92170b164e2cb49458b81ee416c01c816b1f2e3e6429596252b86142c90f44bb800a4684033810d22da0a5c90c835b2436128c07b905b032605ac23e843d2166042c8a28111021e0404012801d00663e5c7cc973b243a05ec2959625086e10cc2c5956682f7023c06c814d2a5e05ec2db93b086b711f400291a1087a42cc033810b228a04348b6835b242e03640a681010066065c2fc81bf27622254295939908661254a8f435b800a468421e90b301b20a5c90c8067021645140a6804d00c60404b86844311124d6cb748039242a416c07b835a88fb00148d0843d2166036414b921900ce042c8a2814d009a018c080845508c2116c90b921b242a5c34b748888887b0a5c90c80671f2e3e64078835b242a128c90d843d20b612ec44288e708fa485c1fa8449080511f6078802b0066115425684352d7211f438e957f253512ee0338297243203c4251921b0216451400291a1029a040401981392e1a14ac2989217243a1154b7f443d80ce0a5c90c84a324360d6c90a810b228a00148d0814d021a45b40268063020200cc06f8193087a06fcb74888902725c3429585f3242d128e012801d02d61184043443d86b6485401f80670216451400291a1029a0134031889911362164b74843d243605acba2435b852e4864033810b228a00148d0814d021a45b41ad921b032e17e4241905b01be0234b5180ac86b7009400e816b2eb10a5e14b80052342019c086916d032e261a14bc03300ce043c088830f000a4684073810b228a0534086916d009a018c080884f26b64e64441889b027214ac14b921706b642cca8f84950866115c90d85fd03890d6e033810b228a00148d0814d009a00cc0878111061e039c031884f052e485c086916d06b6416c012801d01d6128c90d816b094f115c04344a380c6019c086916d0216451400291a10066043c088830f029a0134073935b113617f40cb81be87e71c7436e429780ce042c8a28101000a46840a6810d22da220c9cc88f107e6487c0318033021e0444187835b20b6039c012801d00625c3414b921b02d6125c85980eb010e117490a83f52b4a108a24bc08f2e510fce0198067021e044418780052342039c0859145029a013403181011f2e3e6424b884f11060fcc09c92170a565c3490d816b08ca570cb12449780ce00c401f803d242a477c31b812f03f10fce22c810100c6019c086916d0216451400291a10066043c088830f06b6416c073814d004a00c49cc8883026e04e429597790866503424a92df2a3e03ac859430f887a113c220921f061e485a1adc1930072039c18fc14d2e790c3e7cb8f99088e113490a835b243500160338111021e00940198f971f32059c1879219000a5d14259905b063e113c223844d0882487c90a921b242e0d6e28b959d0ee90c7e086916d01da42cc06a831f242e1264ae0431f821a45b4085914500720134031810100660c7c90d8151109e4e64441951f027212542958432863f04348b68111021e00cc7cb8f990c66487424d95c081931f4c3ee92e6800b001490d807f00ce059c30881cc800b10f403f830f2432019c0b3810b228a0134031803302a2001490b845908a6487c90a803f019214ac298921d0c624d6c48b975f039a17a42b740c9807e042c8a28151009a018c080813911124b5c9ad400580ce042c8a28151061e486408080c9000a0fcc085914502a210f418f40c980ce0c3c90c835b242a117c90f810b228a14cc0a8843d019224442fb862486b7042c8a28533087a01fc01583f506b623c42bd842086b700fc085914502a20c7e02680631f2e3e64329430f80ce059c0859145004a00741ad80fb2ece486c0439215087a118c22a921f242e14cc1fa80c9027f239420140c9806223c42fa40678192044c8b69105033a032409f8161063e019c90f849724361144187910500c60404012801d2da20494028804b001a21f490b90b311d603b404384530806485209fc31f0192044c8b68067243e125c90d8451061e441403191a1032204fc90c85fd001104fe88280c9022645b48d08191063e019c90f849724361144187803b00c6128c82d808d094e116c09f84bb10a904fe012801d006601440259217216612b40788433027e021a253c31f0192045c033921f092e486c228830f220a018c0808025003a00ccb6880510096485c859852508aa12b40788757010e551ca8c843289474414064811322da46840c8831f00ce487c24b921b08a20c3c0318101005603dcb6880510096485ca6c90b28853039c06c80df243242ccb40905a863f10a490b80d50192019c90f84972436114418791050202009400e84a3010e0c7c0b18161241a46843df80e701b2037c32a92192166416c29796812439128e25180830852485c033921f092e486c228803108b648541fa970f11e2129c2fac2970849129e0159105061e125c90d8067243e1144064811322da10a490b83f5094e416c06a852f243a5a0485980d9234213a630481cc894f035406b954b216621dc06688f1092a12c4210852f2439128e7cb8f9909d24862214c0d50192))) (q (ReplayFast.packedGroup 6 0x1404080851f2e3e6400b8443087e111490d9215243e570c28b96250a9a56f200bc0c9228a042c882811322da0674064914502164414002806723f208cc906822f23be0c0c11a921f021e044c8b681150102018c7cb8f992e1621dc43e888111e2228c48c82ad243a0d6c2138421002e0fd40f392150cd615ac0a2921b0a9a55921adc00500fa00ac24a849d2ee50ab606491450216441401d806300a2043c002806723f208bc8ef8233241a044c8b6970b10fa4d6c03e802b08524684156857b06b64862156c0c9228a042c8828063021e21f443f88d1114621dc478800500ce47e4119920d045e477c1818235243e109c210801703ce19ac1a8406780a2043c06491450216441401d8005010201f403181010056019c85980cd0196125414c8419241a0ab42589219087a12ac8ef823b243e191c21388f311f223c443c88b1124a2444427812304120d14346814509a2151c2b6921a8957019c8598051087a001403e802b019a0ab425892190832483424a810f01924514085910500c60404181812310fa4b5cb7b443d819245140859105022645b47cb8f9909550ab620c920d00ce42cc08780c9228a042c882811322da00147cb8f99087a08ec8ef82ad2e1612ae0cc95bb20b50ab6002843d0476477c0e88419241a019c859807d0056033406587230532125420b80631f2e3e6443b88f11152108410183f5065e485490982ad08d2567c25e443d80ce42cc002807d0056033424a921f0c8e109c4798879069a043c06491450216441408081248833019c859802b000a01f40658299019a125403182390482477c90f81d1116505ee2c98be080cf001403e802b02f615ec24e9219243a0d340649145022645b4028810f0216441401d806306b6468406c885900d2219443788ef00cd05ee0649145021e042c882810102f6005c21088f310f204941a6c0c9228a042c8828113033a45b20bdc051021e03248a2810b220a00ec089916d000a01f4031802b069a109c210864707ea487c90a823b0482477c906817b26b6215c43e88a52e1610f40cc905a82f7037406b817a869b03248a2811322da023c028810f0216441401d8063020223cc4788849109e0fd406e80d7242a05ee90c848320b5043e064914502164414089916d000a020403e808500c600ac7cb8f9900ca01740ab81552436483411984ab083208e412091f9242e56f48ef921f0c8e07443ee96250a56151c90e810f2166023c24e93c12b6e109a087c0cd0196125414c88b28193001404080851f2e3e64087852b02f6052c0a78151220a483490d80c92c4905ee0878005010a14ac040817b243658943e584c5241a043c2958005010a02040bd921b2c4a1eec09a806302023e5c7cc8625046a08ec3ed940d23be4b9c8828303069a5a7c4654625898a4834087852b000a0214040817b243658940158025003a00c40198f971f32189414b822f23be18c490e863322da1e2497394530aba16848828593033a0c0c5d44631800a00cc042810f0a56189414b822f23be00f42198495243e05ec90d804d00c65cec31896ff0c664864859916d089e4ab2312c4c5241a043c2958005010a02040bd921b2c4a1eec03181011f2e3e64312822f23be194c973910506061f440934653821e14ac0028085010205ec90d87892c4918ce0028085010258947cb8f990fae046a312c10f242e14ac0028085010205ec90d96251f2e3e6433186250f12046a312d21f23f2191c2628005026a5034087852b010a02040bd921b2c4a1e248b68f971f324b9c882819d17791316087852b000a0214040817b24361f8cb12429788665cbc21b411b823655720bdc10f0a560134002808500c6040401985330a62485c90e84330c6212a490c844d02f645b4086910500764d6c4448137052e08cc26291f88beb06cc09ec08b02790a5e906810f0a624874299921700660014042852b086612a490c844d00c60134318817b22da0434882803b26b6222408c811b086e04d40808f971f3204dca06822f046a196c8ef8321243e1dd418187bf0f1231620bdc10f0a624874299921700660014042852b086612a490c844d2dfe42cc24a8631009a04d403181012a3e21bc4438859026e00f48ef8239045e5032087c10f02f60a5c8d045f38c2607322c5c6a707bf1bd493842978c260a5a1adc005010201f42744297a94e001209ec0d70159043e0bd91a1000a040490c810f00ca052c0a78151220a483490d823323f20a5c1ef833502790a5e0028241243e08e48ef888511ce146490a8627080d044637a863c821f0134031810100660d6c882810f02220c3c96b81391112223414b8919242a146490d85f70ad111f613c86dc86b700ec026800500c604041ad92d712ae4d6c442844f10f2487c11d824123be48341818126887b0c0ca89826525350d6e444895682f705ec8b6810d220a053408081a92a125a4a0bdc14d02025a4c44488f502f642cc0cb835b243210f4030847d092a12c4256921d242e1084009954289770744101447d800a01f401580cc887b0d6c90c804d029a0404b498889032e05ec859888527260014042806300664ec42f4843d242a00fc9ad843f0896485c90f84ad086a1a64abc443d89065d8c82d435b8202065c07385fb27610a5e01f844726b505ee0cb80d92a5e12540809693111221c444288e72726) (q (ReplayFast.packedGroup 6 0x1b8433d952d2e4b578c39657218d824fc63678488a1a7434c0d493f0ae3f1c1c39657198d225c463d7865ea4f31bd494192790c794c660179318ae1f01a448484d482231e1c3488110a7e3434c0ce9158a03b4fc40d481ad2039434e869819721c110be02c842f006d5c3607b834cae1719a474e57098992122a482c90512815c0e15a82b30e46506aa2dc6d10daa1b6ca2d57018ce23a22b7fc0a5012e123a4b4c9690db6168a734ce3d1cd2170472c53a58ee60ddc2d252e3a5c64e942af56f785ea22d41c356f1ac621abc94156ed8f3a1c04338864b28ae1f0ab75c48b091e011c98d527983de49e2b74c6432c6207d2a78c67b0ef61b84a5d964f057e25eca78828e9193092c1768201066e0a8c45d88c89a631d5c698548384a6520ab6cc71d056a338432f56d58cce1cb2b5cc25b25c9027ea1c80d3013e0e12b52c46d0dde4db2b50c6e70efe18b2b4fc479006d5a4628684770b3d590e37e8490ac4b11b498544eb89e213aab0cc6f12bdf095414755e9916a56baaefc67b2bb354a4b2755d784821ac2a5dc7030dc2593c33d94baab8f19ac9f255c584a21bc436e55c388b210caae0c7830cf6568299ec6f108e64cf2adbc5072b8d54c637e962f2a620a4a45ac02d0062061a139c2c1048e22d41394d5f9abe1cb24adc6e90f0619ecad0895b29d556d633d93feab5b1b8433496d92b494ffe1df95a12a2a593a45cc399048e0b0493593ff117225c297fd2ff260d56aeae8936f29d1569633493e49a5b0bac1c58d2cab430d143d087c28013054c00446a58f0e1a92001c04d000550de3c99436a6db1fdc9b654cd8dc6533290ac23f2429567e1129702ab3b054cb78559b887e5cd2727c6c31c9d565602896f6ab1b0554ad654e18f4e53822f8c44d0be14a4e2289292a76304249d8558b829a5c022e4c08f0b910ab63cd82acab0f17bcb7940278dfa009aabfc14d2b3555f608594ca8e9f1194ac546b78d6e1d3aa34c79328d1499e3619266a9b30bb4a6c54d18e325342ab4c7032c3123a622888e8a427055490950c588ca4312491c0551245125e06e8496aacf0384b84556381ba5ca2ab0c44b2e4155762299730aab70544b8644ab88ee12aaaaac21b2da93c1e0ad8f06aaa703bcb76555182a65652a9ec0d72a79553611095aa83c708940f154478f3a511a28ec23b0a394f8e25893e2aa4f04bca93554784725ccaaa2c23b2aa1550e120954caa5f08d4bbc55138436544aa96c6e12bbd186e385861aaa2308dca88552181ba548287dc0e921f550b63d1942ca7e71e1c9f94d178dc6345aa15c7932855258e3d1896292af052c4ab49558f46255249fc7ef127d24c60218930917b036c16596a511794ebe07593aeaa330254b8c550d81d65ae2a84c7b32b19524e3ca9492a8d7114ca35540788aa501a978c1d325e14bb622992eca5b3011496c54e18776575c40754d984920eec1b554d18f6658ca6d8c2f31b61533697f9618a96b1acc35a9534a82b1e441d78804831708f40c5540d847e1ac2427c44d01d2213a9e9c7930c814f0637c88048a3b117cbc145158a2a14743ba53af812a1d4c39180ca802b1edc3314003802a5bdc001888902754eae026815110b14e360fa94d103ed4e2e110862703a2079296dc013018d0ac612e82b128294b5e07892ad8962506a94ac723098117c62f8849b09a94a4e116928182ba2162938c6f10e9123a60ae87bf0add003601f88e910b20034201524781ea0d3290ec0ef28a1486e92e84d4a42b1d141ef86b0a4270c0c09451f9a8ca1a9a8a2c6c10da20a3a862c7410fbe1ac27ccc23f2525389605280a30db9379607e823f0e8a0b926d8c2f1006d2ef60e99552930f1c5423486ef0db925967128927830200da491c1612719244e3fb8de491e70bc4179932c9167188430f876f0ec61554449c45508692236290851f0f2e4b0a438d51f02124a0215dc07f2b0d0ace15d86d105651f7637995ee8fb725f440947d38b46169428385e48cab1c841e3825b07de0ae2329c2ef074649ea242c7f5090a025c9b3809a8193032424446338a1e167a318c7bb108918960f681dc8bff0e4c5e2457b8dc257622b6c93d124e17fa2a6c0ed2835134628385d70b3d131616b937c895700bc019850d087b06142d24429871a0db220cc3ef0e910d6e079834d812e4a6a187c6ef047e1d1498e8488855b1de44b5411784ae029a08ac24b12c9043e862924b0932491a064c6fd2536122a033c41f0cd6243a031c1031b61005e0a5955a800b001400b852b01925c9c8a24017821e03248a2810b220a00ec0028063020200cc00b9217022a045c90f82350476090403391f923be483490d804f0606049c43e888126b6246444982ad0ad1045e1a681172436005c90b8115021e03248a2810b220a00ec0028063020200cc092865510fa22043df8919241a15a411991f9009e4d6c44982ad8bd648720f3c6ed0c79045e00b9217019245140028081010a00cc7cb8f990a965894b9b87892b7904560649145022a0014040808500663e5c7cc8117243e1144225921b242a152cb1297372ac9045e01980c9228a045c08a830f24320184087810b220a044c8b68005020208ec12091df241a0c0c033921b024e21f443397710892416c241921480cf03248a28115022e001404080851f2e3e64ae194e0802f03248a28115022e) (ReplayFast.packedGroup 6 0x924a70870f29b2236c4be933b19e616e42d9928d1c5d36a667783890f4236a4b388e3b1b560e2440383ad1a2a536446d897d26765f3c12494e10e1e33cc7194e3b871259c46d48cef30a20e24a6c88db12fa4cec2d9824929c21c243818e3b24ea59c467794b10b8660e427f85712c06210c74a58399086395aa58c38904ca59c46778843308938ee1c487a12ce236a467798551c760e241dd98570e1e4c1c4bb926d296260e4c274e3b871259c4677824929c21c0c38788431c75615e6ce83ad1a0961563d0838919de36a4b38985330a10b46128871705a20ad2c28d85118b5614e280824908da2042c1cc38929b20eb4c1c8b90b0a30eb4618584f9b4205dc5da56718f421de4a5a4da98efa613a6cdc6710c3533ce28084731021079645888a5040a511c0f24cef87120ec41d78cf30efa33bc2808d9a99e70ebc1d8838907760bb43d08755125a231435b84f730a61e3cc288cef87760bb441d883919de0924a6c94e111b61c0c4be8da91b3e16e499d4cef99de2df467981772ce2593ac29c3890f420eec17686b709ee1d5449688c50f1e366cc28c34506124d0e9a187c49b370ebc1c483bb0f4220e46cd86b9260e25dc93694b102ea49f26cdd4e110221c0c38784731b35613e1c487a107760bb435b8755125a231c46283452b420c243e283390206052c228852d2769613638a86ef09c20f943a458459a22399c124984cb0730eeca5894d902ee3442c1bc711308952d617683bb296a1ffcc1b9838b09b1c0ca70584b871a34d2c24c7b70e3a197ac23c07d00f60d82c22c70f1ab5610e3898660aa733444c068bf2a85f5764396833f057e50bca9c95e6b08333d41c68b90b07f0eecc068d2d176904563888114a1cf439c0d79112a9a71744a69579f8f821cac2b0979eafe3504498d97f1006d60ee37a931b307600daafdc2552bf560f63388954b077102c2445839a96a4bfac1bc9670d724a44407583585be579ac19c59d26d9537e39194dea9ab187ca6a4631900e18c2af1c67b2bc5533638194ccaeaf1c643d99756aa1f1bbc02380412f8a543ac18c6c1306125ce3908972b0635604248845b09e960be11e92deb05b01ec172582b874e1f72215c42b07fd05b60b681ccb053011c0208490b04f1fdca3d8771269d60961df97d6b0230b3cc085823868a5bb2bfcd7f92c9d535628394d4b04311b49e0875d0b3d607e1d787dcb01b0e44a6c47918f220ebc9e0481187760bb42cf85a50b6605d4c068810b03b0924a70581b8402235c4638336b01700c40c249358ce21e8449a892d2f120cbc3e141c38a0e1754c0592728383070402e81c2b0331c5cc09581787324bfac0ad2d7091d604e94b82b4b0230944af3580f8cd65a82a3bc67b28ee54b2c06d26f06e5602e3db84312c0655d42af580984025e22c03c79b12796016712818cb0070b047d4580185d61e6ca9ac3bd0e22092ca9a52fb9c4a06126a5c2c129750bf631682fd0f8516463f58d4b273a164497d57ff8db60ae2bfec37112534a4449457fbac1a1b3c26857f992ee49b4696427183be09c2bfbc6d105255fd63769282afe71bac15657f1885e102c1ff569fad225a7c2cf57ef8de20a4a9f0c39304921bac9f057ed8b86325a737c67b1cdd5fae23684d0aaa708c4aa957e981da0332bf3c75b0c3a4b6419157e58db611dc23c8e55006d5f8e3da8774afc301140218328ac1b1ed4b064e779ce219ac73b57df88621edc38d9632afbb0e1c3b38820afb71c54becc4e10e911ade3f586b6afaf1c449834259a6ce09642d24e819d0239eabeac4e12f525f1abe9c22f042121c606d8870afa31fd46b4c717256d1d5646b8d688d6f1adc3aa939d11b635a64bc8d688d6f1aec35b57cfa7fa3a0abe6ccbb194a1714644534f8e2e4d3aae2c7172b895f2e3f98721269d5f261bc86dc8a1b1a3c3a442598a1a143c12c86dcaa1f01e4023804100e65bd4a8757c78dde1384b9d57c589c25f0e234848caf8307fcbc452258bf648920c7ce25031d5efe0d89028af7b0eaca4557bb879250fabdcc7190cb9537e37d96bd29bd5ede26484beaf6b1bcc32157b3808e011432157b18cce53babd7c6ef2f5b11b424757ab8ed61dbc4c357a9aa321302bd3c74900fa1ab2bd2c6d30ee95e8e26f8614af431bd424745a388e6168abcfc4c90c295e7637a848c880b189c202579b8f0e5ba2aeac75d2ba95e662278858af2f346c3348d1eaf2b1ebc32e57938ebe1d9c3f3579180ae0164332578f8db60a42bc6c201128d5e2e0e98210af131c04338879d0c954e6e9cd81beaf0b041409157838ce21e743e1484d9162213212cc25d04b200dabc0c6e90c555dfe3899270aefb45143a4577b806a102cb7457798e4611cc36e57778e4612f2bbac0e727615dce04180810d615dbe370867b0e55578ea9695e30e555ade0bb8caea97f1b8433d96b72b810a8e45d893905461cb40ff94beaecf1c643d9865eaecb2164ad3575f8d8e1b6c14a527988d249e2baec04500820a32bacd5090d4d5d5e0ff865e806700bc0198184ae9b117430a573d89be5cee234848e831f046c0c752b58dde4ad29e3c7b7278d5cd612a82ef07520e12b99c4670b315bb610096eca4f3137c26147958f2a49e2745ce8b0cd63a5274cc67b1d315cc66658c6f0402310a23fc47f090e1b72a7dc3c929f55cbe0ef830aae53))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf43fa871704a2500c12c828f03e20b421b3c1e50bd2615c31843498b2214041a483672ce20e543bc8cef0f421bf4236927f251a358440885b3048a1ad4125933b1caa25ec497859905be0a3c14981df03e202ec1688b9d132618b427e866b2b950b4637e82df051e1c5ca0197d105a20f5c72745998dfa1fd46028ba1059e0a3c0ef862d2d1219ac95b871d198d1646b388395081a2daa296c7490912199caf244fd8f2e18b43178667080249c4214c52709da36a2206c5a903c90d261b3967103ca539416f85a92ce20e541c78ba908da1bf43bc8cef0f42140494688110b660914125933b051e2e544bd897903be5f44497892d0c3e0d24c078bae87ef1e4c9fc84150cce51cc28f43f389da021a1b3c7a1077607943bc83472c9e25e449685a92ce20e3c1ca83491ac21e843bc9671072a0e3c0f283bb0b52593c4bc892d068e0d243938cef0f762fbc4dc89bd0fea140423686fd102209141258b9d059e0a4c14780bb03e2093c2b087c10ce259e41f98c0286932ea45d6942b28ea4fe21a3d64f12f224b451b85f72bed0796c2b88070f7635a439381e510890cf60a893b48673013c026833c849b532467095e683cb0eec6b4964f12ee214438187a105da079412683390ef2533437195d1072a0d1c1b385950b222d846b0861916dd0d1e19c87791ad20eeca66839505da1e840f286e32c9e25dc42895d1049a49b44bd892f12f2615c67787ef022a0dcc12286bb273a13dc27c83470f2e25446b089b9173a26f45f282cf0dfa15c4147829303e202ec127434789f213dc1b1899513322e9c1a3857128525c8a19cc24d03ca35a4c2b833913a227341fb8bb50a5a0d1e1dd964f12f224b44bd892f0f420bb43f786190ef652ecaef8a372a5a57dc9ce80e906920d1c22484f92c990fde1dd964f12f224b43be95c12b42290460443398776593c4bb926d12f624bc4bc985719de1e8417687ef02ee10a408a8373048a316c3cb89510dfa358472a8d71164e0b3c147829303e207ac05c80bb0aba093c2c09320849f1e5c28f8523081e36a2126c3bb1ad2593c4bb885112f224b44bd8939125e1c0c3d082ed0fde09343bc94cd30b61b8cae88395131a263c5be879712a22e2437a841527f20f7c33381ef0e561f0426485610912549c98d424d83ca35a4c2b8b770776593c4bb926d123625ec49c892f12f2615c3d082ed0fde05dcc06842906e633d435a86bd0f2e28c4517870312a2346437a841527f20f7c392866703de341439585c50992166424484f7263604bc29341e5877635a4b27897710a225ec49c892f12f21c0c67787a105da1fbc0f28779299a1b8cae88395067209345d489ad13561e5c4a88bef2992524c333840d285d093671d8d6903ca0ce43bc83bb299a0e54371964f12ee2144ae8926d12f624bc4bc87a105da1fbc1b986bb049e09349ce83f70f2e2544adb8d610b622f944db89bb123e13f427d884a87ef26544cc85b1123a56dc5d384fd09f6211a19cc779077653341ca86e32c9e25dc42895d130b625ec49789790f420bb43f78b7d170a1e5c4a895eb171107961dd8d692c9e25e4496897b125e615c3d081e50f2e0ce41fb8bf30a02613c296cd6118110fde19c8d6903ca1e5c1dd964f12f225ec497985719de1e8417687ef07ee05d493f852d1ac660444a88e628a5b068ca9a43f7867235a40f283bb2c9e25dc9368979125a25ec497985719de1e8417687ef022a0dcc35d824f049a14b457e8af91ac66044731877b2976577c51b952d2bee4e740748349068e0fdc224964d109e13f4423452d8776593c08a879712f224b44bd892f30ae33bc3d08501309e14b4c0887a12c9e25ec4978979125a1e5c280984f198514b66b08d70867335a4c2b87a106722fccc298b90867307943cb83bb2c9e25dc9368979125a25ec49798570f4260346888501309e57ac68c41e58776593c4bb926d30ae60fcc3098650efa0eecb278979118e0bb43d08345066e0ce449695c1118a56843e286670d0e15840f28bf318120c2628087930dee148c31e811f2e5d07964bc892d0f8a23141c69535060e1adc18481e50a5a3a52c32d85718b561861dd964f12ee49b4c1f8c30885305dc214585daa6a068c08a4d699ad26184c2e5863888a57f2c30d671072a2dcabf2c28f052607ac01b97e5012e1692c2fc6ef09da103c3a484650a4135a6c2e88432ce20e545b642d18fea0b446b4861f252d6176c2e985719a1617642198571971616e1c9967092a324b44a858598d9e12424a8c6190ef62544c27585799de498ac22c77d2b4152c64bb926d301a25e449688c7118a0eec3d082ed068a1df41c6984506120cdc19c953529620c1ac2ac6fb24ad545ea8b97deb0a30eecb27897b125e25e43d082ed0fde18643bd94bb2bbe28dca96939d01d20d241a384cf07ee5172c27d52d2bee10042b0851ea07706dc0d7903aabef1decafb584587761e8417683450efa0e343e2892d0ea9537e3f894deb07357141e557cf88ba149ab01c2ed06e624fc1248ce89b5304c40434cf38802149a677ccf31b520e24b388cef30a136a61c483bb05da1e846d48755125a231c4629535068a1df4ad08309060e0ce419b87c5044252c62b181e51d2b222c4ab41e583a2079271dc17524fd33ce1c48da92ce217a467794d911b625f499d93fd19de36a41c487a12ce2) (q (ReplayFast.packedGroup 6 0x55a2af2c6e30ffd577e332865f07f6570aaa3c2512a8d572e11d81f6ab5f56bc1c083830ebe1d9c17b86c90da20984b74963307f200daad8c2f504be0e1aad0c09b017955260f08f6caa8f1c8497c553f8df62012a9dc097006d54e63cb804500860c9a033c70b00cd54a69678214a53f09541d4929eaa2f0744a9f95128d6b1e7435a536fa6de4f7a324c79f083e1c2c32453858f3e4e12a8ac7132c65543e0ea8262a9d71bbc277846d0911539636d84889bf30fac1904dd59baa07946fc46498cd61922a6ad259266138061de94ba9bc338040f28de0a9630efc5b1535982b2071c9ac834aa91b0794637547f90862dcaa3ac6fd091151ce3cd98072a2a57daa34cc832972310a6a6c3932969350e6a183bb1a9950be3348cc8a8531c0c40953f78b56306a216c42d2c654ed63348598a69f1e9ca5a53438e2e2742990c71705ae1d2295bc70f0b8a203295acc43058230c2956c79b2a52601a747c6710cd23a3a346d67f0d1943e638f84bc9d2b12f46e0c457086d36d623985d90b3d36a604e81849b4312bc36e4d7b8802147a6b4c2df2fdd358ea18822904561f0a6add4fd002d34d63c98415091658c42754d1d8b7a34663d2893c9a231e6c4064d058df65522677c4ff0aea1562670c02d00620632061c08b018530f61409246980705140a087b12b792fce22e804700a603bc0c54be9875661525f2c16725852ebe81b81b321c52eb62368998974f11a42708488972b4a3430e89cd25c250aa5c4c73901352df612d948c96f7100408f8526964f040cb684afd8ea60a4257cc7712fcd29e63fb934e880b112c2024a598fea4ada51bc6f52ef528c612f96f6945b1fd4bbc49d18fea4ad22f8c0dd0be100a6014962c939b57b4a34450d8dda14324dbc3ad302126669ec950e932b1fd4a6a498f8dde5f124c6c6e929d5075e0eb954692a3013cad8493b8ef630f2347c68f27f1247e3358e8c923b35746bb841f1ab52176176981b09f9213e3d997b890970ee462248118716349a407c61f0e261d2404d82df2c711fbe1e397fa8eab1bccbd946bb8d1e18fa35bc9390b311ad637086318cf657dc49d85998e0a132c3954595877234da296cccb0ce2334227ec2ed21f110a62e897a2881b186442e95f686e7040ca9d436d84960daa1a3c70509965dba185c253041d0b463c9964683cb615c0f285e9068e0c2c206985712ee49b4168834703ca0c2ca9c85ab16ed0d9e38a84c086170d1c0f2985707761e8418583672c9e4c1c99d9825306e4fdc2d985bd1af651fc6ae436787760d1cc2b82d1061625dc9368e3b2c050ce6265872e86171d54168834730ae0d9c1248a2d0d6a0914185877b05da1e841dd8979118e0ce44bb926d0fea0794677927f30a205d4214836d0e2e610495a87970c3e1dc4b098d1c86cf11b43f782ed12f20c2c30c87a10ef64e7427b8810861725dc93687f505a20d1cc2b83670e2e1bbc185846d0fea0b441a3985707760bb41b9880f02ea13f4c0689cf13a6096227ec1a3172110a6690980d182d0d26381872a8617091412492b50c3a3462168c2ed0f42615c0f2834705a210a431881152a6a068c17687a130ae07941a384290616212c168834912f218c43f7877b0c324e7408a859517e510a6168834703ca615c1dd87a10fea10a4b2793072676609437f983727ee16f46bd84730c3e3574378951688531fbc176897908521dec3d08619273a13dc23686fd12ee49b44bd892f05a20d1cc2b8cef077649fc0ba8811022a0db412286b51746295c52c838d29e21adc6bd82df05260a3c05d81df03e218b427e866b0e2635da214c2d106160d1cc2b87a105da3024c2e8d7085a30d1c0f285e930ae0b4420682ed0f420eecc2b81e5068e0c2c168884b0ef61864167825119de1fbc4bc86bb125a16649ce84f70dfa53c429682510e2e500c37e828f03e20a4c05d975d0f2e093c2b087c10cce49c424184289097398c2d58c088a5b399c2d58c1685a31d5467782cf2eba07942f49857100e1eec29682d1108914b617687a1077625e4463833912f624bc4258501059e0944185834703ca615c6778db514f21bf4236928d24fe1decc288293051e20446e080bb06561ad438b82b7255a14b2425c6bb0eab4cec35ec5b325191aee3be834506160d1c0f2985707761e841768979118e24b419b95a10f8a07fc11086670ac652c45f48c093092511c6084631974616462d58d6286170c2c3188591068e615c3d08d610d6f0bb469a985d176918c61a381e530ae0eec3d0964f260e4cecc128d7b306e4fdc2de868f29de35722c8c77d12f224b452095a086170d1c0f2985719de604418585910b3336842d58bb48b230c2c37b8cef04a20b3c14781df068e07942f498570f420bb41a2859112f210322c8c77d118a24b418387c5071a158c5f487930b210c2e6779811068e615c62d86f704a218743fa9779068e615c1dd87a105da16643c9830a8b3325e43aa9307071a1c3c5ef430b8a021df41a28cef04a20b3c14781df0f420bb4185459189fe0c2a206d3fd26750c2e462892d26860c2a1a4d33b304a16e46b1434783ca59c4c2d8395069210345c2846d0fea59c41c7839530b62df43bc8cef07761e84280928d0f2e20442d9824504964cec5bd8979125a0fdc5c48347171a1c5c95a861f0ee258545c5450d8e261432168c2df08da) (ReplayFast.packedGroup 6 0xe4c1c78d1f1b7a610414997c509ca5432c41d85d0c3a187c6f68df10cd619a46fa883f1be562061dc987eb0f7617436583eb0daa61a41eb82b50c3a187cc3e8d791ae620fc335987ab0ff31f41008d50b0bb1dc41f086d507ae0dfc36583eb30d20ad41f693610c3e3e4c7e88fa91ec63f7454e829b1aa2351c52e8365066a3d1c79581132626025cc2e8ba49d3f618474f587d8c3a187c6bc8d7d0cd235cac3dce9b1bea08046c053498ba259149a45879ac8a3caac3bcf5f1e123b0cabf8f26b0eb3ea47a68f331d66064cb80586db0da3fa2c35d86b1ead61ce24a92ec923f554430e861f199e247c74b5871847a1b4c3b786c30eb6123c29180f525bd5476a8e8451089e3fc2a8ed51d1ff961be22284431ff961b67fb86471f1561ae7a586471ec561a630f86232c7d619e30f8621086e175421a58659fbe189c7b84a9d953a2d0c1008a60ae035c0460c58618c3a187cb85585d83563b1ac2bd6951ec54d863f098569d1b3a349b08dc28b2b16546cb585b9bee362c1c78dd2ad67187430f84632d65615e1208aa9306e49dac2ad8531a4e2e4c1ca8d02b0a7614c70a839d179d614e1c98391183d24a64c689291a590c6e18d929aaf2f5e5c5db52f5a5ea06940c98eec9a4b08fc3a84d1b8c3a187c6928d1a9d03187430f8e80b0a318743119412b0933d341338f50b07f21449ef5791a75a5e446e453adb07e4eb2c20c6d50d860b7c147583f87320e4c6cb58378c3a187c120845f0d5960a67568f4d04d23d22c12c29d1e95607e7978f3304d23aaac0dcf491e9e0bfc7a852f5a5ea3bc2bf7c6c30daa0a3cbf78fa8b0233e547b482691d693d9e11282291ecd603e7b68faf06063bfabf7c75b0ee20c8c7de8f7b1fa20bfc1338cf6816b01143b8875b064a042c05a57e78ec61d6c3a087e6afa33dfc3238fb2af8b011436a86c3052607c407b8086af7317ec7f457b78c3e18842a58436abb73d943138f86a4ef1b4c3618488816b4c4c36186212bb602d493b57a587324f32692cd250cd6347ab4ad6951e915e8e25c92ecae175c2c74957979726078460557919d260784693572f8c3a187cb97558d86065632bbdc7a90c955de638387011af15cbe6db86691b795c0630e861f182619a46054d7b928a24843b7875b0efe35ec31556e181d6021ab6bc23526455abe30e861f00fe01f435555518c3e5542b01c61d0c3e5e5aaa8d5510cf619a474d55518c3a187cb808e90a8b31d8c3b7860b0c22155213ec61d0c4609f4a09c23703ed4e067b196d71e994d860f08d22983b003caa84abd9ee23fbc3138fde9573044cb704ab58f3a1dec33594590c952ac6b578f92955b118427a4aa988c61d42552d27f08da1bbc244849109e60d32550cdc71b6e19ac6de4a9f983a302c3358c1294831e5cbf09412936311849c049ab939e0e5c53d499787320e744cb49a19362273c2d489aa8d6b13fc99a443d83120614280802d2d3d019e03386b510762aa2033c6b5155215c40298059087a1ad455489a1153e2ae42b08aa12c062a942e08a4100ce2ad2520c6b50b062aa24d0c4df097d1ad62f4843d00d6016402b805300de01c4b978ab913422af4b9986b526c231f45588aa51a222a7c27a84cb0b6e491490488230c8e1abc92749a18bd201c403689a10b1e2a84b978ab9087a016402b805310661f2c3ef8ab127f2198c3818d1d155a31f44bd86690dc2290449c8a9f2f6e1caa4d0c43d2ede2684552576f8a0e5202b97c5a9154a580e21e928ca6c317a421e806b00b2014c03897330d6a31f45589361153e13d426593b5154216ec20f9244a76b1ed4283967ea6c311ccb014d118e3e11a426346b580da01c4414858f0f6a13fcb3f443d8d6a2a7c01280231a222a9423985010879344630189a11551299e38a805900a611a49b049a18b56268235aca670d6a2ae2533c83714cd1ad653386b5092a180c37a8aa900d601c42d48aa508da291420a84f50911299e55a86b51a221de43be8ab9303e299a688cab50d6a16cc2b093f90cce344455e879b2bba243a688c06f00e25ccc41786ae921f1c3c68846b58d6a2ae43018aa90b5e268235bc6e726d619a435b897a8d6b2ab43018aa90ac2243c55e973318fa20944118ab10d6a2ad2487caad0b66158441b890e94832aa4036805900ae01c4550858f26221f7c41987cb12f6198c558893918fa1b849da490f956a51cc41c8ab080cf13e4b978abd2e6631f420f870b00ce243c5208aacae671c643d99790ae5f1de43cf84f900b2015c38793d712f22434496853b0f82107c3338c7d30864fe4558947315595bde22b846109791a5e34b9794ad130e6caf2567f80aa01642af5379acfe4de4adb8cd3196a16fc9348c8cacff4de4669967f193a16f465a567fa6f2334c93a8c9d0b8e3232971c76725c559c637e8724a6f331fc1e29378a3634c4c3fa879723614de6bfd93792ce220c465a56718b7632729bcd3791919129e02c84a6ac8f1b6c3649828ac5b11a424183f9098110ae23484090855310663683bf18814b6e08c8186884701a442c88fb10de4b6c211561588d2137c26056138e221d2a46ac39511a9580e38f84c6aa6713e4b99485d88aa10da2d3c7f52f4a169a40ac7a31029214e3d5885c86e3214c1b847518c3e1874356474b8ea21d2c3a695328e974c1c3a58750abd70e4ca6c55e78776))) (q (ReplayFast.packedGroup 6 0xa9c0d3835f14c20dac7d78f9b06863db48f4803d07ce3d4c0ac80e5150252e41d682ae9503187430f8dbd1b6e2a0460f436b854e2d0453083c3079e2ca4157c6d50d962d04a01836b054e0d7c3b8875b076a5464193957d1a6e0abc6a88bcf26ce347a6a8cc33032e60a2594c2a706820eb462e4a618d961b5430f929707a20ad21a0c2a707a229840ba834116820d7c36a87710c3a187c7d78343070e0d1463e93611c15298617d86d50d962d04a0182a706be2984b228d27055f34dc79c82af165134de02186230c420274086803694c30d0417d86d50d962d04153835f0c3a187c3118d3714c2020410981f9056a3544b4c4d378d961b54693c3d1057129861a086d50d962d04a01836b054e0d7c3b787711a6e349c5308145023a35f46a8980e9afb1b2c36a861f252e0ad46a8c375190934de30f81411a6e011494b9313013a2ca269bd80f2d320dd46d44d278ea60bec36586d50c3a187c311801d0056033403e821303f2499c15a969906ea0ed2530cb410d961b5430f8d27252e298415a4d27854e0d7cc07969906ea49a40c4434196820a9c1a083d10685347eb5b8b7886871b2c36a82b509ca3f721a0c36306d60a9c17d83b504ca2d040d3835f0d961b5430f86230c420f441f38faf056a3e6c7a983410686084c94b80e5010a0204c078f6d058e5914099803d11823c7408088872e8e04e47e9852b086d33de4948d269683069c6224a7d86663c5a1b5c2a7075e0dac1af82a707a23eba1b5c1a714fa34dcb5e8cf714c20a9c1c483a71b2e0bb4124836b11b224dc30f8dbd0d961b541f28839106e0ad46e197c11b8d29f631196bd0c3a07ec5308f6d06be603cb228f1d06663e1427288391fba3a3441b955094c30f4415344e58c3e188c11a8212854f069c2728a611f7e0d7c3b8875b054e3c6c53e957d064929f65a08c5c854f2d041af8fab0ee2187430f86230eb60134199814f1f02084c10b82af054e4a5c10c82351db23e5c1918fd101b629f46db8c1fae5e19b4a184b4186be3eac30f862305f60d045a08f810426085c15782a7252e020411a8ed91f2e5b747e88c1f25863cda60fc61d011e22f43348cc496ab042c0a04b4186be3eac1a282fb0c3a188c1998f1b16820504040815f03f25b2a5a0c2fb06be3eac3b1861d0c461d6c08596cb2d0607e47e880850c8e3f14bdb87e719ad298653081a70ee22d045aa947b174a37246cb8395176d2e965d2839b071a38525d2cc1f071e2f3a5aacd831a6e0e6c5d24811a75a38544088dc896830d7c30e861f0c465af441c81fb106e1a9c48f8fdd07b25fba530c1a706be1dc43ad832314c22cf659e8b4116aa0e446194b5596aa33ac1ce92631b052d563b8947b19092d063b88b41179e51ec5d24b519e2a3cac3238f2096832cf45a086c30eb6201460f4b4187262e4a59ec61f0eb60d7c3b88323252e077c19295390d961b5436186230c425af40f886770526393c1c28ab5056e0254097803696533cc478783331e692ad66c18d51072a2e9233bd6bd0c3a187c15f82cf05be35cc6c18d7d30fa1b9cbbc867694c3187c94b86cb0daa1874311806f00a629840fb82cf056d2a86b3e8f4a8cef5c94b5044e58c3e33320d3c4e50c3e188c14c82170c3a19dc594870d04023e141ec83db07a23d2c0d38e0b1c2a2a843bf81df2b5a383c41f88431c2638242fc8ab4834f3e047be86d50ee20e140d38b3d1d6209ac0d58b92967b3e041af8f7f0ee21874311875b167a284c19281fb19ee099c7b24a13acaa01ac1a641a78ee21b541c28f8106be3dfc3618293167a2d040d38ef7142659525a0c7710daa0e141af875b176e52744eb9654967b0becb5396c8965319dc272861f0d961b4c36a87710d862d0c59f8c7d1d3a2ca430f861d1d121b543b8862328fa539c6de8d1f03f65522596c6d50ee20f641f2837e96530f441c2936d182616b473246778c3e188c14c82170c3a5af441c8837123e1a9c7c98fdd04020f6468f98031d2d13961af87710c3a187c3ad84e50cee2ca4b5e8839106e347c5968e970d4e0ebc19182c130a23ea233bc3630c3e188c14c8217040219da594c2ed0c3e18747448e9d16524dbc1b64b2d8c3a187c7448d1f125236f2594c61f072a304a550cf6506be1b543b8861d0d861d6c7c0828f06465e42272c2990c3e139441b8841107e3a7c55082011cf616bcb804aa186c6187c31182170cef0f2c7c244e58c3e188c14c821706be187448f9551108620e474084e51efe3e1411683d907b60f447be8f4b1f0203940ac8b3d0cee2d447488b551d4219b455046778cd619dc5948b2d15423a4a59ed5510c3a187c59e8b411d123a6c74e868115430e4c9c844e58c3a187c1008e9d0b5e2a7a1afc61d0c3e61a41eb83e130ba620ca86984107723efc7c284e506be0d540b4965d15423bfc1828f6cb083617436583eb0daa61a41eb82b50c3a187cc3e8d791ae65f1641f866b1b015436c2e877107c21b541eb837f0c3a187c7058c7d0cd64d863348e13107e383a272d8830ee20f8436a83d706fe1b2c1f59869056a187cc3d98811f7e61ecc4182010c3e1b2c1f586d530d20f5c15a877107c20dfcc3f985d09ca247c74b883706ae61841c7972e89cb0f5c30f86cb07d61b54c3482b50ee20f841bf987b310662047cd829d1db60804c3f8a9d26c21b0c3a488391d3a) (q (ReplayFast.packedGroup 6 0x2f4c2d78ccda82a38ba60fcb3d1e763f942c986d30ede167c3b1861f0c423c7c45f8ca5192a17b42ac855f1fc2118421a4b3d8da61dbc2cf8a5f1e022cf475d8bc1a7de59525a0c6d30d86124259ec6d30d862ca6054849095f3014c69b485d8c3e188442e4ab581da0732550d3952d252a7e36986c30c26122254ec6230c420104a9d42a984620aa49914a9b8c3a187c10c822d04523f9c7ce874508c61aaa54bc61d0c46572c1d69682950308acba34a7d8556514252fc11f14b71dbc3ad8526923f09043f28aa8917f14ac30f86210a6214dc7f18dc11fbd212e027822110a91c363b8875b04fa0c9472946b7812a02f233bc23f0e861aaa101c21f0666080a336c2bd06860ae2325c0d901ca3b521f9c66b0cd2333a1b5c61d0c3e01e4355883f0d590d7e2df86b6854f3c5c0858ef8834f0d7c0d382a706d60fccb4186670c96139430e866d198a0edc36586d518ba32140f0884b25f230ca1f9c61d034e0a9c3368cc506d60edc1af861f18ba3334642884b07e619dc61981e11ed2192c1a2866919ae20fc6694677834e0edc1b582a70cda321442583f30c3e333462e861d198a0d7c36586d50d860b3c147829129c61d4c53e984d0cd2334a336c62306d618743b881a7076e1b541bf83a503f60e1c153835f0ec61d6c62e8cc5186607847b4864b06620d143338f1319ae55d43f3454b80a6015c15e43f38d961b5430f92971ca60ad21b5c61f0c461c3410b835f06d60a9c0d383b70daa1874a3e83f30a960cbc33b8f7d117e35e452d8d7314be360c336870d0c3e188c10b86d5034e0edca3e82a70a960cbc1988f1500aa22fc59e8f808cdb08a43b8875b063a0f9c77b92f71e9605543368669286522fe15381a70772321233bc1df06d60a9c0d3861d0c3e614416f86770772385463e8e0b1c1e19363bf95ac8a971c3430e861f0daa069c1db947d054e188c10b835f1efe62046b98d790a961934be2987c8a97187c3868623042e0d7c7bf86d5034e0edca3e82a731020fcc1b5861d2b960eb455a8faa87e71b540d383b728fa187c311870d042e0d7c3b8953906d60a9c30e875b06460c9c1d683f30cce192c2a58f7f3102086c19a8a9d1ae633ac6c18f190dce042c0af81432626022448f8d81108215d46b68fb707ca0f9c6bd88bf1e9e5de42fe872a923f187c3868623042e0d7c2a58f7f153a1dc4a9c875b064e069c15383351e32042c989808906461b541db947d075a620467583f30cce192c10d861d0f761a9c39383e5117f3e54c0888bd2a323b5a2a5c35f034e0a9c3ad8771064e187c311870d042e0cc4197957d1e290fce3ad835f0ee20c9c36a81a7076e51f430f86230e1a085c15387630c9a152c198832f07e63c5448f810b02be2ca40a1454b86be069c153861f0c46085c32687630c3a1d6c7bf9881066a35e46b98f192fa219ac085815f0286152c3f38d8087e71d6c1af877106460eb4193861f0c461c3410b9539054e069c36586c306620cbc78a8f6500aa057c1f282430e9222fc75880f707e522fe1af81a7054e19347be8269107e346a386c2a7034e0edc1af86cb0daa1dc430f86230eb60a643869403056a0ae4109929709ca08641918327075a34dca8c83e7150220fc54b88bf1f512a5e30e861f153e2a5c68d4a81854e069c1af9875117e5c045408a97b052065cc0f4a81ac06348a45fc64b1e8e3b1c7b1808d04d2064c45f470d834e0edc1af82cf07ca1c3253ecfbd2cf60cc4c3c470d8d961b543b8875b15f20c8cc2882b486d75af415381a706be187430f836b107220dc1d786a7123e2be4326cfbd065e3e4a325cf691ef60cbc2728f6486d7188cb5e861d03f60a9c0d3835f0c3e20e441b86a7123e3dec7de832f1f26084c1a180772fde0f9cb369796854f0d7c3b8875b054e192cb5e8cfb30a20f94596832306d6374c1c58d8a8c9737dc15383e5165a374c3258df305be33ecc28839306d5192e1538b2d07ca187c6f8864b1a8e1c3430e8ded1bee1b9c15f835f0ee21d6c334872d128a250c49088512d424f7c0ef832330b5192e153835f0ee21d6c1678cfb30a20f94596832330b60dae30e8ded06be1dc43ad832315410a9e53e861f1be22a5c54d861d1bda0d7c31182a71bee1dfc3258df3107e37d4335879d1f7a3ea454081ff042e4a5c14c836b07120f9c9ef8f6312de25b40ac80e5126e24b46b1864d08861f02325c2a71bee29f430f8df10c3a37b41af87630eb619a4540864b0f3a1ea46fa8ddb165315d43f34a8194fa3ea40d383b70d961b5415a8f930536351a325c61f1be21c0430e8ded0cd207fc94b864b06d624cc1c4983e854f29f40d383b706be1b2c36a861f2d7a20e441b8cfb1be6247c7d482c11a8e0ad494b8f7b054e5fba53ec61d0c3e29f46fb8839106e1a9a53ecb2914c3187430f884110861a9a0d3c1a714fa21046f48a61150237da53ec61d034e29846fb861f1bea29f4353884316532a046f4436b8c3a37b41af86d50ee21b0c3ad836a95434f346c54a818b5e2f0253ec61f034e37c430e8ded0cd63f741e883db1fa23d8c0d78bc094c31874361861f0eb620e441b891f0d4e3f741e8880486d70a3c1918cfb2f4a362a153c61d1bda5af41d78cfb03c2362a0d3c2a707ca069a1a1c61f0c4608c4109434195423d3a157ca7d1ef9069e36a86cb16820a9c69383411682) (ReplayFast.packedGroup 6 0x3ab47ab80390116035c0db8f512e563d3c001815f2ca63c447b187e70a661efc6df4003ae563d3c0ae84430096187c31192c329ea0c747888f490a66089442c800310de0ccc0638f4b0532085a608c10d0ec61dbca65855a980f3d7c5e0c167039922ce2d986d30ede167c5e085b30da61dbc2cf831f0a321874361861f17e21324603973d09de4bb445986131eba3d5c24e852f1c2e386c70e8e1f0b5a1b843808e232bc620d47104c0788b616cc369876f0b3e146430f8c1125da22cc603849d1eae3fac07d85eb09ea4ea441781a69823116c2d98519009602fc02387630d961b4c3b786d50d86187c26384e300b24d94295855902be59140438219039a3d7475685eb0072035c0db8f512e560c747a7815d2c9a11447b18f9909ca3d341489829056e3d2c14e8ce2980f043464485eb180e58d47ae4c078b661b4c3b7859f0d8616bc2d58ccc97e31b4c361848e9773126c24e8fe894bf183493b431f8d861b4c2448b290c1a0c7a45fc533276120963b1876f00aa01642ad443b80a6533a18fc82508760c7c45f8a5f1e021b4c3b7861f0b4a2be476e804b17723d5406c8bf10bf23f8c4cd971d0fbe1f8c7ef8f1f1fce3ec40a68445045a301cb2a80571382191c7c34c079d7600e49ae4bf1904a2db25dcca5f1e021b4c3618167295a0732412c31f14be3c04369876f24ee16944128a5f1e0206bc0d68fc11d76284c457c3ad2d4d17f6a7f96a8887710ec4578f55063e17f45ba48bd853e22f22feca5f1e021b4c3b785a5035a3aec5039654887717f47ef831f14be3c0421d80531a6e4d9a2fec8af1eaa0c7c45f86cb0d86619c4cd845908aa3f8c7f38fe10bfa2bfc3df874907d63ec221dcedd063e22fc52f8f010d961b4c3b7875b082e10ec2ea84c10a3e2a860b589ad88c2163a21dc417087622fc52f8f010bca26b47f08aa12afa3c7a550c43b034e22bc7aa831f117e16cc52f8f010ec61b4c3b7861d0c3e04d42ad856102d616949618aa116de2dc433594731fce1d045b94aa194be3c040d781ad1f823aec4d9c3ad142526b64578f55093217ec64448af863e22fc52f8f010d961b4c30e86c30c3e059c0e6933f294e03e407d80ed30ce1ab47ce8fe11dba13047ef8fe70e921ca424c8cc707e638da21dc8bf063e175c30f86210bb210ec7ef861d115e26b465e8cb319361dec2b1879f28ee20bc66349ad8c3e22fc18f85d70bb2188421d8fdf115e18744d68c990cd62a847f349ad8c3e188421d8fdf115e297c780963d1e3e1874299841f1fc6322c0b5858f0cd611947f348af9992327c20f8c8e863f297c7809277063e20967aa841b82ce4f7218fc9b3135a0c7c65b882310522ca43ef8fe7115e2db218fc9ad063e187430f85ab0b5217e47f18825104620a43ef8c091822106c60b4825935a26cc18f861d0c3e2a6c6078c07104a0fcc3538fe696531dbc3ad851e936726b430e861f0f7626cc550c82f0d4d26ce7f3831f13661eecb3c85ab15fd26ce41789ad8c3a187c4d687bb15421a9c7f389b315ff187430f969a936726b43dd8aa10c3e18743538fe7136659e2577c10b26252a8655086d30d861d042444aa1935a0c7c30e861f1fce20e4550969d0b5230243358c109543187430f85ab0b5a39e43358e72953732dc2d493f6935b26b441f8cb7135a0c7c41c8a9b0b52306a54dccb7136716ac18f49ad863e187430f89ad196e1a9c7f385ab2cf126b654d81a7106e26ccb579653135a349a4d9c31f0c3a187c7f396650b5230246088669182d26be1b28335177126b645f85b30c3e1f7c3f08fe31f6205744d68fe1089a039c2fe89b3135e57f45fc942d262a4daa54dca9b1fce20dc457c31f0c3a187c2d585ad1cf239cc3348e7c8407053c1998203069e22bc4674a9b8fbe1f847f18fb124ee26b60ae96532d5e59bc45f8a5f1e02010c30e861f08c64abc7cc8a9b09ea1aac7ef8f9d096208d411d805108863b747c396c501b6215c97788d106660d4478f89a985f6591220ec7410d4d106e3348fe6863f0c7c5778bed14be3c04369876f0d861d6c28f816b0912124407b965508363cea18fc6d30d862ca452f8f010eb61dbc60f851f02d61b4c3618ebb063e16bc57f965509123cec07b841b832e349a18fcebb117e1d6c3b7851f13363f7c52f8f0102d61b4c361848901ee349c3ad876f0a3e1b0c369848908c226b452f8f01008605ac75d80f7010e086430f8bf11352188c310841b017200dc080810b1e3e053452f8f0100860b747ce80e5063e06f420e8aa08837086475d8a5f1e0226b4b2a8f3b0c3e2fc44d480512a32351c76e80d906a63ec40ac81bd26ba225420d9576983f297c78086c32d7a307c7aa8d631d76284c79d81971aa1358e60f8f550d865af40d68d51a82a351e5c2861d17de188c5d481fb03c23dba60fc6c30eb62cf61f38804917f1b4c36184911fca2cf479d85930da61dbc2cf8a5f1e02010c3b186c30c3e188c3108c1f00a60254a8c80372d7a12240858f1f117e348c2af84552d2d348e71f8be10b5e391260fcb3d1e76297c78087630d961b4c3b78edd183e125426184c701ee115442e852b1a463c7c2ac96df02d6349e0e68f549a471dbc3ad8d1baf6e147a60fcedd1fca297c780876f0eb6307cb22851f1a36126c24e8fe11fbe1184bdb4d1b9fca2cf479d85930da61dbc2cf86c31c4e)))) (q (q (ReplayFast.packedGroup 6 0x4a022cbc61d08be187c9dc83db1f35109e30e861f1eb2116c2418ead0072022c06b80ad10ca21849cc80c70532109cb6b8f4b053a3d3426bc7452771109e43d88e300963d8c22284d71eba146477880171e22109c7a78155045a2162213d8691ec6111420b986b084e14acb0544d7888a012c3b7875b0ac24a4c2918f4f2d763d2411393ab2afa3c42139c5d3039904ee42181cc818b105c2208003063e031409d86d309921b0c247831f0da6105c36580bf0992130422080dd00961dbc13985a517a6135c361875b0b522cf45ef44d78242269420784b30432268c30f8bd90c3a2f5c3b7875b17aa1354481885909ae3bb429181550b063cd45ee98370cd63d1a26bc5191e8203cc023840f09aa12cc4818219114221649d5815d1e1e3cd4b2296bb12924b1417d83171e5e3ccc7988f3704ce544a139c6d3082e1b2c05f84c1134a1dbc3ad835b2caa5af45ef85230da61dbc64d859f17a616a43088bd482771b4c36580bf0992130406e804b0c3a187c796813b18223c445eb8bd9134a595454e8ef10202052c603845d002e5b4443e82190cde23dc7b184d70e4e1aaa09dc4c917e1031636984170d9602fc26484c10ede05d42d280c5027616a45e9413b8ede1b4c0ba85a5082e1b2c05f84c909822f4c3f685970da6105c36580bf099213043618bdf091e103c09d883917b504ee30e8bd717be5af45c186e901521b0c3ad88050712187c5ec86cb0daa185c39386690e0209cc5cc813b0d564ee4459c235056d04ee361875b17be20141f38f62818b110406e8ce280070c7c00180c51e5a04ec2418f5901ba067477885191eba17dc22686051eae1264671460581ba187c9768495116504ee79681a11d59031600180c507ce04ec75581b71e6d04ee0d181a11d6d0486023876f010201b403d816f0241031605f831f0d961b4c30f80f3090603149769365098617444cd891d0399031600180c502760c7a294c70912d504ee36984830d9602fc260813b0ede1b0c3ad85a50a52181459e85f18be2389c2d68e32923b011c3b7808100da048612781208be316bc2d58e2e8a5303cc3b7875b0a46059c1e7c60b039904863b7875b081e148c0b397450265031618f8483027624740908519018a1dbc3b185550ee21d6c2d386d30d9602fc26085291fd23fac1e7925d0be114a62948ff10a5e164c70b452981ba125c43a89090bda5d02062cf411e7a3cfc06e94790be2004c062890082430c7c48e8483027603cc0258d371e7a3cfc77680dd0bda11040da84d51e6e240c480890911424e64ab1803b0112004494d80bd04ca0a147998f2f044614a409080689a6f06747828f0301ba17b42208ce3a436125a48ecf43123a0674784491d9e863fb42418ff30882037409d85191ff217dc459d21b079f0374a8f413b890604ec79f81a307ce3f1a09dc61f092a4bb424c8f3d03460f9c7e24003817e0c7c36586d30c3e000c459813b1a6e120c26192ed19c61d8c69b8c110ede187c18f86cb0da602fc24184c325da157c2cf835b2d7a351c1e78d51034e0f6c41043cf8ec630443b7855f06b65af47848fed036a3f3461e83cf1f4a02fc36586d50c3e3f6415c829f123a16b46a94d51900e187c18f92ed0a621dbc369859f0c22349a6a3c6cb0da602fc261876f0b3e385c2d68e229a6f34dc75381b707ce3bf269bc1b3036a0f9c75b4d27834e1d8c3b7861f25da157c70c93a72751338e5dc8ccd9fe612647f64531acb2333429785311e4133367f585371e49126e0b094f4827722cc00180bf063e1b2c3698f5f1de218d42618f5901ba126c30f92ed1eae3bc431a8f591ebe06cc0da85ed1d5a3d4461e8c8918223c4429b974d0c3e4bb43548f571de21dbc3ad85230ae2160c09d4c1180aa044c54e4635890618d2459c003063e1dbc3ad8c110a46120c4598cc98c0203ec663c16f039930460018c1119371dbc3ad852319331b4c361860502de123c60fc0f3039919de30e861f0ced3046001804b0da61874361861f1de23d6406e8c1113365c743548f571e22123cb7f81b50932052c0818f51017a3d3460f890309ae1c9c9c08c8b8fbe1a9a60fc03b0c3a188c43d8859024e086411182fb03f23d2209dc61f1c3a187470d81030296388460f866b10fa22247b18127027660dc1a28f4e983f3d6430e861f11ee565426b82190d5a4e02608c003180f1dbc3ad852291673bc431ac1b31d59000e18f80470d86146408688b3000618d460396ff2625301e7ac8f5d017e1b2c369805500b2209478884c127663d5a31ac10d0da61b0c0b392c3091e5bfc509818507b652221f1c10d0d865bfc0c340038a32012c30f845b0906000c97686351ff23b0c7af8fed0072022c06b81b702ce110c7e692c32e560c747dc8f7702ba089442c88652ace0f8c7d2463580961d8c3b78607083618d47ae8ead1eae14ac2ad80390116035c0db84432c8a3d4418e972b1e923d3c112815d10b201a443289192ace15ac7a687bf2ca23d8a31ac04b0c3a188c20d8f5d1d5a3d5c04580d7036e110c7a8972b1e9e0574603808100f6057c09881f909ea3c447a497e70a6655ac3a889170c6a3d8a603c41b2e563d3c0ae844300724b0ca7a831d1e223d2429982252ad6216448b88650ad6559c3dd87bf1e9a48547b140038906146424a84df09c6138460384a918222f043b1875b1eba) (q (ReplayFast.packedGroup 6 0x11c04a803702023bc47ac8f630d1a3d24113876f0eb6268c0748f4d05523d2c0e896cf05320aac50b8ab91e5a067458f812310ee22a4aa689491ead2c7e1f5965a942f3d4c7a482a91e960744080809501d63bc43b786d50ee21d6c788811d066a30f4ad18f5106520dfc43b889f060a555409183911b09268e7b1868d1e92089c01e8f59089e268c42c890310aa21e402986210c46011c04a803702023bc4365861d0d86187c60396d1024e596ca8c87e317e65af450b93810e923a2c2d784da93471dbc3ad8051009a3d5c788894988a65edc291468d9ec6014c02386cb0da61874361861f0c4618844a48f59089e268c7a7822d164e3bc4386803b02aa3d349c08749091e03a40758095006e04045c18f5d0d1a1eec5cc96d116660fcc58f4b99836a54641428f508d1b11747ac8f4d01d24e047b1844f008e187c50b85750b124d940438f57045e0144c35868c97073d3c7b187630eb615843df87e7142d2c9e4d18f4f1ec625243b186d30c3a1b0c311875b0a323d743f387bf142e54442474a178d961b0c9c08749199d268e7b1894904725aec6038053008e1b4c361845d02e25b84247494980a6011c3b7845b01e2252411c965d010e05c412749498c3e109c7ab844509063ab401c861d0c463d3c4a4826530a207ec96c8f4d05f63d2c070826b1ea20c74778863502aa04a443c884a92933d3c116861f084e3d5c222805109063ab405885191de21c3431a81551e9a15ae07092fc8163120c756876f0eb63d74291845102ba1efc57c8f2d24fe068404680b110ca2454474856b0bd217ac2958f5f0962177a008c5191de23ab4023894910fa219c45180b3016203840088f4d03c62fcc7a749499de2014c36a86c30c3e005c9098f111e9e5edc0b2965f258a61ac5c5491d84824b7a47bc31d2d0522ce241845b09ae21cc7568f4d01c2146448f8ef11e9e18d40aa80b310ca21ec09482fb2d06596a439c61d0c460994ae5982890db3d647b1844f0c3e03a426d890310f6049400b814902aa3c440438f4f2f6e08ccc358c0c8e8b1b4c36180fb2c41109e25692ec87ab187c6dd8dae818b2bfc65b4003863e000c06283d5084d182637095e287ab0c7c36986c307aa18240b3848f01e6073430f849525da2ee43058ccc8c131dbc3ad85230c3e12549768bb9193233322e9cff709323fba1eac31f07aa1dbc3ad852301f621b22e8c4950b7e5f321eac31f0906187c24a92ed017e011c0b383d500aa042c274940e87ab0c7c241861f092a4bb41ea8865027a3af424e85971d850f5618f85190c3e1254976845b0906011c2cb86130a621b4c3b7859f0ec6156c07d849509ea2f845f185b71fda3b0c1ea8ff88b2f182420d43d581ae00e40b380fb009602fc36586d50d86110c2cb93ab0ba63c64b5d92c51e263c540e883d509ae090415b8f170522021c134829d142d0f5678a88ad1e56553414e82a107a9165e0b380fb0c3a188c10c808700ae1d049e596b505be07da213c61f092a4bb43b1876f1eae126424e8f591ebe116c2418ead0072035c09e886510f6245421385191eba110cabe8f110ab614cc9d5815117ce08642b586790f761d447b144278ede1d6c7788523002e180478881650a8e5c742c78f2d2a9605543f18f4e818b000c18f80c5084e3d5c2cb861f25da016405f86cb0da61dbc3ad8f590986266c7ae844d17e2148cb2a85f70c0a3cb22cbc4832a7a3ab2213c31f123a02fc18f83e90da61b2c05f84c1063e109c2cb8121063e117c30e861f0d56269436996232639165e05f86cb0daa08fc11a8f9f1f120adc14e8b98884f02fc36586d30c3a187c1f484c11fde2f645eb86690cd62f6c41f8bdc87d31b2c369861f25da130c9b285d10d86588447140c580060c7c06284270b2e0fa436984170d9602fc26086d50c3e0f6c7ea8745068661b47c582bd0542355a3a2cfd51fee02fc36586d50c3a1b0c30f87491f420ae414f8d551aae19a46ac43e9aa7a1d121eac3e907aa3e6a436c60f11c513a624d80fb0ec61dbc2744745890603ec20b804b0ec61dbc763844507de3acc06d822b0e8a21b40b0849b10e63a9c274c51909d21552439c16101f61dbc3ad811f0a46183c0e6486d89063aa44368ea710df052c593486d89063aa422d85191d825a2c2998bd109be106a3a2c0db08b6120c0238eab10da3aa4a8f886f10f6221c3a2486d9d56023c11580db088a03ec02580bf00aa248c0b0940f0202042c75396d102aa3ad496282391d623abc14e81d1018e553445888728b2f105c22f859701ae036c436848309ae3aca2cbc4170b2e219409e891d10db117c05f86cb0da6130475f8121134a12cc11f823511663e8414e8f8a8e8b005c0848ea72ab623da2cbc417017e165c3a2886d011622cc48ec0fb0c26238a436c0bf082e1d142cb804b018e21b49c980ad1166120c3a0887b0c3a117c30f86ab2892086411d8eb51d5e00f490985d31d4e23de28c8ec091c704840e648b388be1b2c36986d509823afc4d28121173222cc259474588be19da2cbc45f05325b5c2cb8f8b053a19dc7d0459785325b5c22f848309ae165c01c8eb1053a3aca26bc61d0c3e135a2cbc59701f60a64b6b804b1efa0a7c7c283d51efe08a42e98f8d0c1e331a2cbc0fb00960a74150859709de1d147cd88e307aa3e52471c21f0ba6331c7d145d38886) (ReplayFast.packedGroup 6 0x15bc4888917122a4e649ad95a7092e00f4768430f8c3a0c7c22f8c070006120cb4286d30ede187c7f887e12caa16947a0819710da3fac0288441061e1aaca24821904760fa47ba8873807a57f2436c003032e06e418f861f25da4d94214852b17da4ec42c98f250aa63fe2187c727063e301c00184832d0a117c3f096551e823fc4369844109b6240448393991186125c77180eb2a324c74187826504320b347d147e19fe201bc02980592cde299c3a88ee31fd6126441e8ac68e8b25d479f8fe9117e3c8a354c00302b60c7c22f84d70d1a187c2138ebd00a2110cafe41279d4a3b047548ebd15f217e429981271d551a3607280df1d6518d62b595fd10aa4e4c05685f38bf23b022cbd86f1fd611447f7456b82b60534792452f87c65a3c7748ee31da23a947658edf08a2056c2fc822701be14ccb2644e98e523b5424c8f9e88a701440278f8887d3056c0ac8fb687c700f401c8eae87ab012c001831f0c3e0f3c0df8299112a226c9cc951f092a4bb41ea935b007a3dcc24b8f7087ab086499193ca879f4e6cb73433d81ce5b6a192cec91e063c14157c4992775054601d803d1de902d67a38ff71e565dd4008cffd2dca3fba001c31f002202d400140ef9e56111479040b581da02d430888e2816b0f9c09080ed00a61d8c36586d30ede1dc4361861f0eb60734309860b07de0fb407784bd08a64d942ac8523091e4d24a8c80b5064503be36986c30ea6123a058cf411e8e1efc79a40a98c3e36bc1ea83f30cf636e2001c0a90022000c058831e80c70cc403140b181623b243b886c30eb603bc0a883ed1dae0f9c76c8805064a06d41808bb5175616a45d441518ede1d6c308852281df1d14369876f055d02c6369876f0c3e14640b38ee30e8a03bc9b28edf02a202c4157c59f0c16238a0a8c52f079e3b92077c74502ce03bc2f983e881df51640e640b18d861d6c59e861f26ca3ba428c8ee308a20f6c0778ecd02a2184c0588ee082a33b8c77487630eb60fb469187e71dae1efc54d40ef82ce1d8c36586d307c613a42cb86131dca20842638d26816317dc093963d1d9502a60088003063e02a405883db01dd049e084833c81df117c3a281670cee3b540778ed70d961b54361875b1db60ae4b6b8ed305360cbc51d931d14c20f9c5cb823b1a7e3b6414788051da216bc1338ce881630c7c0088c070c221d1447140a9863e117c33b80110d961b4c36a86c300a603b405480b102de123c98e8095046a049c06540b1863e00440548c0701da014c22f86770da61b543618167263a123ca8c823b07ce0a3a054c01101da0c7c22f86770c3a03bc33387630d961b4c3b786d50d86187c3ad84830c261d0421384f50d561a9c258823504761f7c2cf85550522148cb1e8af90a6220dc05498110162395c6ec82af05823574093c3db056902c630e80b11c8216a472340b18daa1dc43ad877f2f0224844b693df24d60e241c983850646363a054cd091a0e16a4685401180060c7c3b7875b1d9e004422f80a90cee03bc05888b30a4503be3f0983681630c7c0018ecf0152004422f876f0eb602c43a887df0a4502c67a78f4d04523d640748ef102aa00ec310845f00a6011c36986c30c4608d411d8f4b1e92596c02780b11eba123c04a80370202049c43e887f26b6567c35483332f6e3c42058c561180d02a6310801100a6011c36986c30c4614647ae80a91eb2123c22680eb012a00dc085812d025e3c4498e968302a208641208235047e3d247a78f4b1e9a00f419981d101d22542054c61d00222be479685191eba117c30f84830e82109c94e84d71d5a1aac7ab8f4f1e9a21cc0d0821900a2110c0ae856a8023014c054845b01e20044058982f09063ab457c8f2d034214647ae861f084e0044154986b1ec61d8c3ad8f4f0fce1efc60740b18d1a02a400887471ec61dbc3b8875b1de2148c31a8bf32cb60c9cb39401188b603c4241868d1e921dbc3ad982901623bc42918635002102c62418ead1e9a038436a86c30d1a0a44c148f630c3e109c22d80f11e92089c02386d30ede146457c80b11e5a16947a781a1011a05a405692c510ca3d2cc3588ad03a2081468682990b264f8c7af40a99ec61a347a48227007a014c023861f0c463d64227886d0a323d740548f4d27022e0c07480ef11424eac788810b26260254c14963f1e9626a4a8940ef81d2240c28c8f5d0bee136a054c86d0a323d747ac8f6300a6011c3b1861f0c4618843ad82a91e9602a40718ead012a00dc2fb810b1e220fac7a787e70f7e0ccc65b8def0c2a5e8cc3540a98d1a3d241548f4b03a203bc43685191eba3d8c7ac844f044e00f402980470c4618840548ead012a00dc0858f1102a2254419a83331ea60f5c7a740a981522fc2436cf631eb2113c778886d1d5a038c454894902aa055c7a78bf31eb925263468f4905523d2c0e8804f1ec6089c01e804710aa4e4c4a497711e5925261548f4b01de014c04e8ab91e22254419a8a7d1ea522a67ac886d1d5a038c7788f63089e1a347a48227007a014c02386cb0daa1b0c7a693810e9260a41488a2911522ae4788814b272122a675692f5171921b67788f5900a6011c36586c30c4618840758095006e0404454814902aa052c0ab8f4f1e223d7455c845d17e61f8c7968f4d27021d240ce886d0bd217b42c785471ebd22a602986210c46))) (q (ReplayFast.packedGroup 6 0x215497e939304ca02b409e9851011a14bc57c8f470bf210a22b7c56f1f5119e630e861f01fa13cc2788fa90bf2599231ac76f0c3a188c10c93cb049e07e22fec0390c3a4bf442c826504d2219496c97631e5d174e763856f8bf259e42778bfc8ad71874361861f09c25cf4b3245698c3a187c028804b137626fc76f8ee90cd24bb427089c489d300e430e885925fa21941328269027a4b6476843e98daa1b2c15f82b70c3a187c7638ea51d6217e414e8b9d173e2e6c33484ef17410f3eb3784ef136904b618f80b708b61dbc3ad852300d2000c76080df09d221849cc812d09ae3e8c1e78ee301be13947c6829d01850f3e05b831f025a1dbc3ad852300d23b0400180df09d24e4c44b805301e20f3c0a483e904824c721e7d2e900050c5ebf386aa825b1dbc3ad80b70a4601a4760800301be13a49c9812d00723ff41e785972a363e3418b884a89d302b409e808d1dc62be47a043179d821b54361861f1e0e0fa418b96bb052a3f247ba826d17150f3e05b80691d8204b42cb8ffd1fd6014400180df00720c7c3b7875b0a46011c02b84e91dc603c457c82a91e823e8c046822b015a18d44329645079e093a274c0df0072187c311813d10ca084c1e7c21904660fa4ba3412d863e187c9768427092a54f477140b797e201a6001831f008e1dbc3ad848300d2035407380e5067a3e840298095262602f47e381af016e148c2418ff700a6011c04a931309061d8c3ad812d081e21b4c3887e72cf102de603823f025a4c72034c76f0eb601a429140b5832e06a477640b183523c12034c0b7063e120c00186cb0da602c457c8c112caa016441284c1016a01a477480110ba62b02034c059182215aca8e9685079e13a403489091232136c7f88fe91e4614cc2b44069809218742b7866b0cf22604034456f8092187430f8b1b13061a0c03444e98c3a187c33d867116350f3e02c8c110ad65474b4283cf121224642b78ff11dc63fac24c84d4879f1b4c36580590982015c0248c110ad65474361861f079e1d24b5a806912fe26144c184e930d90f3e608856b0c3a188ca888c3d279601a40d7803d1ed502d6412805900ae187430f89c1137a269ca8d986d002219ac334897481631f8418f8483016e5474001968501625aec1e78f072c8a04cc43685fd10e61eec05a84291e8d02d618f84832a3a000c05a8e35122a15bc7928f75009a00f411388588bfb000c783951d2d0a06e418f80472cda065c214c61f1e823cbc787803d044e0134b26852b0a664d9479e43cf8162000c18b83cf07ab065c45443cf8d8602c4b5d876f063e120c05b951d00065a1402386cb079e1d2411e80f50bfa0f542b58055049d0f5636586c3063e120c3a480f5047a5aec00183d50e8a4f2c2148053081e4b7a214ced108523b4a3a2c23d2d0d17f611e861f0c463d1c7a08f2f02b6089c21482131e6110a601e8428879f02c4b5d831f090602dca8e80032d0a187c31183cf1e8e3d04797967902b600f4113835904263cc4214c04f2bf90f3e05896bb063e120c05b80032d0a02d41ab9678861f015457740b5863e120ca8e8003008e188c3108ffd016a056c02a810b07aa00dc04a8ee881630c7c24180b72a3a000cb4280470ec6187430f86230c421d6c3f383e9061e02c421488732cf201540858f47006e025477483cf07aa0a64a888fa92fa62ac2214c00307d20c7c241951d0d961dc430e86c30c461d6c39387492a220c8c05e8095085217f43a240b1816e0c7c241800301621c9c0cb84288163000c0cb830f00060fa43b180b70eb61f9c18f84832a3a5a147a38f411e7e3cd405881af045a333c79b8729063a3ccc79780bd007a0254766804b10b623a2187c00307d21d8c05b875b0fce1f8418f84832a3a5a1430e86232c8a04cc4368873061e226c0fd8285115306bc79b487390e65afa436c483008e103c436489b832e000a439d679016921b601580250d961b0c3a4963901ea0b6c04340b580060c7c30f8f2b016a4ec429593648fc30c7c24180b72a3a000cb4280470ede187431186210eb60204036807b0292093c291812d2c8a5104b5381f9006e025418785fd1e8e1d161ea8ee88bfb1d8c3ad87e72a3a000cb3c872708520f547708ee31dae1efc4ba44299e823cfc0588974861f000c0dc831f008e59b418781971e823cbc2fe8f0e861f065c05840b7863e117c05b80812ca620fc3a840b7863e301c00184832d0a06e430f830f02b602dc02c92ed26ca595424a84290a5649cc3a28f3f032e4ec45f68f230b26154c7f94745889a13549c18568816f000c187815b063e117c60384832d0a02dc7f4844d0e8a01bc10c8235047659547c48f711e7a013c01e81972bf902de187861d063e117c603800309065a143b1876f0c3e02dc3f087510d561d1479f8c112caa156c7918533107a2b623f0c44300a2056c037821904765954797803d2c9a14ac299963d1e1d02de1878003063e301c2419685032e02da3a2c61d0c3e1d4435587bb0e4e25d205bc17508860144001815b0c3a188418f845f0906011c30f86230fc221b43a886ab0f761c9c3a28055021602dc98e486d843208ec4398f728fc3110c028800302b6187418f845f0c3e1f8439384db12ea240c3dd89150d5a14742b482190a5614cc42c963d007a3c4a3f0c44300a2056c30e861f0d561a9c10c823b0f76) (q (ReplayFast.packedGroup 6 0x3f40bf800301b20a44a9e84950e8e13d2148d68f1d8e3af4754844510de08841a18eb0837f17a4361831f002214643698065091e03f40bf845d00063a9c2f78f090e8e13d424a84b1028b54f47644065863e004428c8003090601940a285fb1e09051603280030bf6000c18f8483028a0cf40a98065052230f4311861d2a22004422e8f731dc23cfc2f7804b1fe6266c33b97b91fee089c222808c828b000c0a98065052230f407a831f090605fc008845d0a32011c3b7877100a602541549313020204740b297b7010e114cbdc8219047e0514b688441088a3fda0a2c00302a605fc18f801100a6011c04a93130202049443f88d117e6188c30e95110906039c1a88f7306063ed2032c291187a0c7c241817f0022146400180470ede1dc403280e7067a3c1479f8053012a564c9898881023a23840b285b10b2605147f94065852230f418f848302fe004428c8003055e3c1477683171d920c9443a9399121222540df806509aa181424c8f02864b0c7c00885190c3e125ca8f98731e050c5e311861d2a220c7c0088519055e3bd42418f05052230f40a8845d0006011c3b7877100a602541548bf326263bdc77d811d009e086c0ac97b71e061104bb242af852230f407a831f0906004422e8519008e1b2c369876f0ee20abc0298095262604740b297b7019a12f40a2c54702890abe1488c3d01ea188c30e9511063e120c0bf801108ba000c02382af03160fcc18b83251e1e188c30e9511063e004428c80f5008e11740c58291187a5a642418f3f0ee21d6c19386cb0da6187c0b297b7010e130411f82311e623cf47a384991b310c96082959c862f000c0a9831f0022117476b8ecd1dc23b4476582252f6e3b7c028844101190abe001815300aa01641f4831700063c847658441055d0a4607a86230c3a544418f848302fe004422e85190006011c36586d30ee21d6c1948291064a2fcc0c5833d00aa016426083e307d20fcc7908ecb1e263c6c24c830514d10fce001831782a60c5c00b43e980060cf4b798f2287c71b4c3658059098201540018153063e004428c875b0ee20ca430f97b907c63dcc7e38f23060a0dcc539841f14d10f8e2fd8002864b000c19285fb00060a440a986230c3a544418f80110a325b740bf812910fe2344192835110fa0544241845d1f6a3dcc2f782251fe6266c33b834308a63fa47fb83cf888a4d6a1a8c0f5063e120c1a8800286b30aac0654325863e0044148817f0006054c311861d2a221464b6e812910fe234407a8483064a0d4602f80e7067a3ed404a82a906963e2c19780cb05563f52192c31f00220a440bf800302a6188c30e95110a325b74094831790f25d42148c31f00221464311861d2a22054407a848302fe117400180471e0a17ec073829100aa0594bdb818b010e3c0c77d821900a211040ac95fc8523000c18f80110a32120c78280e70bf6188c30e95111dea05fc77582912dba3bec1a182251dee0ccc9ac42918006053418f80110a32120c78285fb01ea05fc22e804717e6062c02c8f0308820c920bfc31f00221464001966b016a30f409681af1df904b60d48002816b0c7c0088519016a000a063c61d0c465ad4a8893ca816f064cbb1408d83220414b684069811a00e42854011800601a400880b7035a17ca05bc011000606b4008876f0eb60c7c05b845b0a4618840348003008e187c3118ec102b6065c0d78eab1d6e2be4086972b1d4a3ad402580d902fe135c27288f7025a3acc75883e31ece01bc040829d006e4b0c04482fb05221eec9c383510886232c75e939925da125406342918c3a187c20e417f9d6a3b043b1861d0c3e1d6c76387e708a21efc1168cb7270e13bc59a83f3164104b630e861f062e1d42008c76f0eb60c7c05b845b0a46187403480030c3e04b400884e5024e05fc2fc83cf05221d4435592df2fcd0a4618f845b000617e4758804f09ae3acc10e868d02b608ec1f186a92bfa3a94221829d06b23af20bfc00300d202dc18f845b0022135c272812d0c3a187c3a086ab0d4e086411d85f90daa1b0c14887bb0072000c346815b063e187c214804f07d24e1c5fc844309be4bb40bf44299efa3d941348841170d0fa601c80030d1a056c18f86c30c3e013c9c3844302fe4bb41ac973d2cc50d6636586d50d86187c97684272e7a0adc5cd417f9f3e3dc413481c702fe02ca093c4f32d5d004609680b700d2000c30f8623002201f407e80f10cf2084c21483e88023000c096815b063e02dc22d876f0eb6148c03487630c3e188c008868d024e084cc3482190fce174c2b783592d164d942cb968f0bfa2be427443598eb6049c30f8623042602043b78b550a45049e008812d0ede1d6c18f80b708b6148c03480030ec6187c2148ec71d660fa42e9845100a602fc21387e7024e4b7c1ac964488535ad400180690d1a04b40ad861d063e02dc22d876f0eb6148c023861f0c4600e4abe968b26ca165c229885525fa4e4c13280ad027a02240468429262604bc08681fb303d10a630e862300de014c0fb852e802304b4034861d0c3e0d0c31a805500b220944e089bd134e2d4400885330cde10a475e4635868604b43b7875b063e02dc22d852300d2000c02387630c6a10a42e9982f0fcd10a61a18003025a056c18f80b708b61dbc3ad852300d2187c01c80df2afa5a2c9b2859708a6) (ReplayFast.packedGroup 6 0x3c0a9887900ca04a475a82fb06065a0c757406980060c7c00885190012120cb3580070d1a003c0a98068811b000c18f80110a320024241966b000e1a340078153123e01a6763975100cb4e4c43c8c1d0159002600386d30d86123c0448069016200247fb8fa9011a08a47de40098162001c0328009045a08ac7ca4065863e187c2278445016a3fa444c805900ca4bb2004c0b70112003c0048002816f000c0d4800e81631b0c03480890da6123c001800f0162030c04681a9016d02360078003017e06a402884410119030e003861f0c46086410996b4811b000c0078153011a21bc7a38c111e5502de05b86cb0d86001c03487492cf102fe007831f002211740018fef13365edc14840b1816e004436586c3000e01a43a4831f0a32000c05896791fed02de3f1801080d3004418f80690fca60da034c0110c3a187c64580890006003c0a9803b063e004422e85190c3a187c39387df0a3a1ab40378219046a01a49768453016e21ec42c80bf088202c47da92131ee502fe00780031ee23ecc0d49212816f0224001800f02a622640d481c6816b0224001800f02a60c7c00885190162071a044c0070006039c0728fa080d3000c0078153000e0c7c0088519092a01a444c890309a602c47d080e5038d01a6361831f0da6123c001800f02a6011c365887b00ca130404a9313020204b4092406590f61b0c18f80110da6123c001800f02a6011c365899b09860254989810103520492007c007063e004428c845d0006187430f8ef901ca003c976936513365edc24a85751e123bac2f7814d00ca1a9c39384e11e0a07149de84d280cb0c7c008861f001e4d942ba8571000614644cd8f090bde32dc97680070d961b0c78697d915fd003e001831f0022146436186d31e06003c2478069016a3044775814d000e3be40728f05088217ec03284db121222740e24069863e004428c8003000e3be40728f03001e3c1422085fb00ca136c484889d03810196003831f0022146477c861d0c3e1c9c3948c8b1e19003e0018007063e004428c8ef901ca187431184832cd63a9c0078f0d123e3bec0ac8065038e225c9c980b304ca09a4ae58ef480cb0c7c00885190006120cb358ea7123e3bec0ac80651d92049c22e85e90bde3c24258953680cb000c003831f0022146477c80e5027a4e4cbb4400f863e004428c84831d4e000cb3580071df203940328efb30d2003c77b80f11d9204f414e88612732030a032c445000e0c7c00885191df208ac2418ea70072000cb35805101ca0564ba395fd10ca17bc09e80b71e123b2496b8eec801f001c18f80110a323be42418ea7000659ac22e80470daa1b0c30f8171258a3bdc323800f1d92014c4d8965f04723bd41348b8a801f0c7c008851908ba05c402392c51dee191c75380032cd6001c77c86cb0daa187c05f813d053a0adc4328a4b115a021caa6823903a23bd2003c31f0022146422e80470da61b0c032848f01fa135c0038f0d00d23c0c007822d04423becbaa8ef680d3019418f80110a32001c75386c30da6123c0bf861f25da109c24a8144801f000c003831f002214640078efb02b2019475380df0072117436186d3091e135c786806902fe0144c31400f8006019418f80110a32001c75380df0072117436186d3091e135c78680fd02fe011c5f9818b1d9201540248059027a3bac7818865029a55ca003c069063e004422e86c30a321b4c032848f09ae000c3b8861f0eb6001c06f80d91d8e3a9421382a917e63af4758870d064e3ad43238eaf0606369c27785830151001e0bf80070006054c03496a2800f01a4361831f0da60194247817f0c3e0abc0df80071d7a15ac9764007855e06fc0dc800302a60c7c008845d0d861b4c032848f09ae05fc0238325027a02b40448007001e5b4418b958701de0154bdb931302263cf2077c61f01de109c765431780220c7c30f8351084e0c5c79e43519dbe266c77243178c3e109c96b8fec855f0c7c008845d0d861b4c032848f09ae05fc00180471d8e0c9409e8f471dd2014c96b8ab905233ffcac38f2a837f0144001815300761b0c18f80110da6019424780fd02fe11740238445037221bc42a96d110f2003c09480ad05f63aa472980551d5e062c9098eb483731b0c18f80110da6019424780fd08ba011c1168227044206e475a97551d6106e618f801108ba1b0c3698065091e135c0bf8003027a565c132985127960aa47684069863e004422e86c30a321b4c032848f09ae000c0dc80470c3e17bc1488053084e0aa45f9870d279601a496b8ab91ffe3fb4222987680d30c7c008845d0d8614643698065091e135c14882a917e61c349e5861f084e000c2f781bf02a617a407e817f0e8e13d42588fff1e863b0c7f680df00d10a4600181bf00ca004418b899b055e0a447528ecd064b037cac994fd016d0a4618f86c300221b4c032848f02fe117426b80030ad206fc0a980fd008e0364148805502ca503c043810104320494b68887d10ce04f476384451d790c5e00185ef037e17a4361831f00221b4c032848f01fa05fc22e86cb1dca3b0c3a3813d09ea2194263887b2f6e005c79342af837e0c7c008845d0d861b4c032848f09ae03f4001804713365c741488ea51dd23b7c76584452afe08b41108ed72eaa3b4a148c1bf0bd20c7c008845d0d861b4c032848f09ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24754808d1d56042404884252b1e5a4a048c00f1d7a000c20086d30a6e14cc7618ec10962180423096f4811b000c0078ebd07ea2be496b8ea71d8614dc9cb89568013037c00080072d8201a476380d91d4a0aa4758800f1d7a191c046805315720022046c0030c3a187c02280931631002600080df000e036475282a91d625b040348ec7001e3af4323805300061d8c3b786d50ee2187430f8eab0012010c0af808d1d6e0e1463e83651d720aacb1e93e30aaa26c411b80908127189c757408d8002037c00380d91d4a0aa475896c100d23b1c0078ebd0c8e000c13e8eaf0c4e0232004c0df0002001c06c8ea505523ac4b6080691d8e003c75e864701aa000c30e861f001209f4048ceaf0c4e32f2046c61d0c3e32f2004ceab1d4e064436a87710eb63adc1c280090056513438683232dba2d82004c3591d720d945b24001800e039c06a86d50ee21874311875b00825444000833d0d6e3dcc029809505523f1c7c5800901223cfc1c2808d061e0d641948f051faa0c141b28c488123188c30e95111ee65954782955504ca491a046c0e700023c8c003833d05523e2c35b8fc701aa1b543b88f3f070a065404489af1fa9022604a83588013039c0008623000e1874a888f73067a0aa47c581d100a6010404a931302021adc02e805f01aa227c451887d01123c8cad1800906663f541e98fb481133f1c0208c11061e5b0c78283050245002602f80d5066a568a000c00706860364000808900123b7c001800700d23ba4311861d2a223b443138ed30c8e0fac7718ee90ec6187430f875b0fce3b5c3df8e848113036400080091dbe000c00380691dd2188c30e95111da2189c02080d50c3e11840448ecb06863b4c3238b1b03163b5c1998dea8113118400180d90002002476f83f5000e01a477486230c3a544476886270082035402a81650316021c76b82311da6191c04488ed080902260e8806100be22c44528925040e5bf41a2868a8013000c003806901b2000477486230c3a5444768862701aa217422a800909523b9402c800308021dbc3ad85ef1a3601043b186cb0ede1874765855903163b5c1a18ed3066649e46f140018002003e25680088003001c0008c3d0006014cb2a876f25ae30440ba8041012a4c4c08082a900d2188c30e951101b201743b1861f0abe022424a800f011a3bac7848ef51dee3c0c31386470a6e3932046c05d00c2000c0d4812510ee21f447888eb080e000c20098652ac2576a007cf2b1ef6003c7868fd12cae3fbc29b830506e50226003809501aa033c16792468013187c3108892800302540009369000d00060048053008202549898101000e0aa403486230c3a544402d805d00c2017c06a8003007e1d8c3658617092a12c42568089011a3fbc7958f931e8e3dec75183f5061e0d640e88f0d10423f740c881a71012202c056812310ee21f4478888f108e228c210809301220004b7e85350b861afc314817d06d2217a056cf0d0c461874a888f7b060a59ec1ee8fd0811b188c003861d2a2201a404a8495096212b404487710eb61d8c3b785a70552017c06a800308021b2c36a861f06b220841c381a701960a6404695db0c4e6194ab08f6d0c8e23e463e88b107760822046c61d194e16e426f8cb08113001c15480030c3a187c7c78f771fda3ffc3138647197901a623184d68013001c04a805300824c4c08082a900ba018406a800300d2033c24a84b1095a02247c78f8907ea14dc004813881131dbc3b88135023a0404003805d01aa0224b4981370a620ccc251823d1f7214dc7d94089800e0184444888311ea22540448197011a3fb42f781c0811b04d400183f50842558429b85311ffe118426b408980063d0cba58f3c80d3188c003861d2a220254029804126261dbc3b88135023a0aa402f829905560234445806911623cc479780890975023608080070552014c02e80d52d2604dc295885d011a0cd41998fd31f5e556c11e816913623f5a046c1011f0a3e24198955b1efe3e3411e84a280d3065c00382ab0532025405e805300824c4c08082a90c461874a88806100be000c445888511622244473806901123e147c0836502f2004c20140898c461874a88804100be035419a83331eda3ebc0e8823d2d6605a410280871fba11543238fd280d3237c458808900d23db425d8f8481133e0425d8f6a80d30d941e04009911223d4210400781ca1a34325805300ca039c7d080070082025498981012d0200247d240658352065c77c96551e6500262f781c1112a220cb49852b0a6e21747cf400780a6010404a9313054e3c5c6088f330322001cac98879112e0702003d6810bde3e92001c31f0006001c004868d09060222008c61d0c3e02c2007cf471dd24b5c7ff40098012000c0078153035206f2004c003001e225c0d4831f001e000c43c95930012019400b8011090601a460885fb1e4501a600480030bf63cfa008c0090022000c7558ea90bde5c7476140098006003c0a9803b000e0c7c00885190012120c346966b00d202340568897113201947598a811d7902b6001831f0022146400484832cd6001c346800f02a6071a046c06900120c7c008861f25da4d9427084df0aea0312034c003063e004428c8009090659ac003868d001e054c0468069015a5d42058c741191502b6001831f00221464b3580070d1a) (ReplayFast.packedGroup 6 0xaba1e9c34505d20c1a18fc5bf121d0abe148880700e60104022804700f20f7c1b9884505ae1c5c9e8898f0dde0d0c15786670e920c7c5838b250b522bc423696f4863f199c3778041008e263c9e8804507be0a4433583d302f20c7c5658b0b144a16fc38785a9055a2bcc1c4839308da609c63e431fa7a201141ef86670cd60f4c0bc87170082011c4c782910c3e0c7c1ee81e5151616a454443dd852204e41ee8ac3143e2a8c38794b9055a0e6453543dd8b5a26821e9c6ef05ae1c5c3a484c90082011c4c7829116262b3459c85bf0e1e243c30f897b063e2a5447f8afb03ca119c55b84a104b60f0ca5e43518ce22c621a1c373169e32dc0398041008e01e42d48af708da5bd424542af8082011c4c78373008a0f7c157817906a22b14510870f0686591c3ad879713a229b409c839905590d4602283df06e60104023898f055e1de43cd804306a21f042b0852086a30104023898f12b249642d483432c8e1d6c4e88139121e2b0a157c79b0086011c5898b25145e2b343bd85bf121e25ec4bc892f125a26343e0938514f61584573879710d504fe2d9928d027d0a4614882af06a20f4a1e0c0430082011c1e043d386e6010c0208047108a0f06290860d09150d0603a8043008e01e41a0437380ea010c020804700f21e3c2908527091613fcaaf436980ea01cc022804700ee01e4333867b27a62cba1a8c2910e2e0d443c78b59034e0c7c9ec8b0106b316a458a4351855e0d0e03a8043008e01e4290852727b257821a0c5212bc2149a19ec045008e1e4c3768642863f591c4e842af8086011c3c482a7055d0c5e0398041008e01e418b42af85220abc58043178df2122c41981b983721242157c29127b62c5441b85a916b10aae1d793ec855318649cf42a78a02149a148c8310522209c50589f30b5227da148c82d0086011c290807500f21fbc2c74281a8ca511213ec75f038d08261d28124840f462418291aa840b010c02387972a72071e3b98526838b010c02381c18eae1d9429341bf8f0e52420dcc46909e9065680d90e50326435a0c5c159221d05fe1368a1882fb2aac0778ab682f72a340778a9482f31b9c3758a2282bf2a5453d8345169d051656d85c315e104e609c8aed0b7e2b0a09fca7f14da16e453541398b721714562412d965e171c564412795d20104023898f024e2afc56a85bf29d62b5a093c1270b861704568412795d2171455f4125859e5d7208ec043008e15c429040ef8f1a1d52057c05700a61b6c36782bc80270384134938b114e22844778865080a004c05740c3853a0b1a060c729089e50c205fc07d01025a3494d40bda5e6538c10740b7829a1e2a05ac5130a361dd2056c303223101a62ec928c80c319ec38186e70f3624f44bd82ad255a24bcafa400f80d2000400780611e2101a6000800f1e22000c2008a9e801f003c00c861300d10226012813280d3003c030c0d5198e017600184011651016e1bf818880331b0c369800308021222007c00308021b4c361848900020174796810901121fe400480d50da61dbc3b88019004a00ac08e929b0b4a016c7a680db1d9e02b40348463123a0004004808900ba3cb408480190ede1dc408e80d500564a6c36985a50ff2016c7a680db1d9e02b47a4806909ca3d2c0e88003001e3d5c1fa806100be0d04ad1813e80d30004001840130ae01a2056c00f050a3d440d196811eae1d8c3b78f5f0abe14dc0bd40698006000400487f90ede1dc408e805b1e9a036c76786d30b4a3cb4200861d0d8601a42d785ad1cb61c943a94069800610043b7861d0eb62fbc28f85930b523d7c3008bf680b700ac796800308021b543b8861d0c46544403480bd30ae3d441c281a3025e5c8a00cc0011e5a002402080d50006100430e862301263b3c06d808f1e9a54440348f4930ae0d0c00c805910ba1154046818b068231a200cc00300023d5c1fa8f6300b6017c01f8f4b30d6074400c884911f622acab080c10409017600480010006100430e861f0c4601747ac80ad153a024c02b80591d9e036c7a6951100d2615cc358b1a815b000c08680ac8163000c056c40114b50176004800100ba017c06a861d0c4602c2044c0090002017402f80d50c3a188c04480ad1eb202c606e80e91d9e3d340498af92a2229f450b40ad80120354044834d2d7a000c200876f0eb602b40868526815b000430f8a9d012601c402b805916763b3cc3580db09ae3d32044c0090002000c200861d0d86188c3ad8089015a024c76780db1e9a5444034985701620f9440240b18c3a330a056c76f0da60024044802b0ee204742d2800101aa4a6cb5e80251e5a000c200861d0eb6147c09784a3016202b414296bb06563d441a081a3177d02b606a800925360004030805f000610047a480ad05023d3406d8ecf001e3d5c1fa840311ca615c48f823506823d2c0e895a2816318746048e630b56164c73986011ebd02b623080d52536010400086d525423d44034818b05b6068c7b1981b2ce502260008f2d0012035436a87711eb203740748ecf1e9a0aa4a8c86b71e965af47a8838501123d4c19a83651ba1024e02086230c4210ea046c7630ede02342ad40918006100431395db2cd20ccc789408d88aa5a2a004c003000f10045a0400180c2035400180df01b2001c00096c11d4a01a41548ec71d62003c75e83f50c8e)) (q (ReplayFast.packedGroup 6 0x50e41b8372815b0bfc056413fae121cba09cc041008a09541d2962e824f0ef41a14021874a0a3200ec3c100421c9c3fc88070086011c00e85b3251a110cb7c8844803b008439383c10ff2201c00e8789108900760238041091613241e080210dc6010c1a085272df2140409383490cce0072093c0211282496468c8ad70b522b5200ec0470086149c280877307820d04b7c807300421c9c00d8077008201e424584f508d2124437e82e50d8201141ef81c50a4201d400e8139024e19f4334867f027e197495784ad20aa478c87f90ab03660384025886f028644ea09cc139024e008439380730082011c3348627027e41c4957865c8273008439380730086011c09386690c4e04fc32e92af0272448209fcb0b0b522bca09cc073003601dc172804724461f8c13493c524660c0c50c4127960e16a45784021824e04fc24b802127b22eb4161402180424f645d68209077a04e415342098036082209cc041008a2532010c0210d661b9c2298041008e263c00d807500e6011403b8079067a4f645238ac9271216fc409897724da10844a68aaa804300849ec8a6d0b522eb45354021808201143c08021087625dc42887ff07125d7c4cc40218082011c4c780430f361e943d181392df2008403c843315be1c4c34b4497827e049c0218045008e29d451383df0dfa2c7437384a1092e1e6c3d28ccf2df22b8a250c01b149e0efc54844978f02006c52787112b564bfc5578389055f095472a413f824e011402382af0dde564409f42c3943e16a4510413f80360c5c09f8389075a0b0c0bc8a1527ce0d0e1259612827f010c020804512a60c8409f8a1a855f049c0218045144e0eb45488321027f0d5c157412780360114093813f149e0f7c58e877f27c20c5c5574209932216bc521413f867a006c18b813f148e28f451c877f041104fe3758265100e1c4412393d9027e0a9c9f483930e950a9e55385a9154504fe0238aa4824f1bac00d81270f4e04fc5278a75077e1c443c09816827f20fc00d8045008e125c09c813f24d60ba41a2839912da259c462892d24b20c1cc22933103c2199c9e98a4682730104023898f27b20d0a093c2a7152204fc9ec926b12ce49644038041008e263c1a18a852622243c09385b32ede04e209fc6eb100e006c03a807300ee01e451a8a770e224f6409f89970559125e3bc878114ed114e19e8a6e858b1bb4162443b8036010402397d7260e1c3c4c78a3e88430ef4a7443dd87124fb218bc043008a1e5c1d19284858b011402386ba855f1e5c0218041008a0abc0f282c3250a28744a98aae85870eb41d18a1c855f01040228ccf14560eb44a942ab85d20aa2153c83f15210a464bd89390691099e51780ef144508263d38d4c837f011402386f50c850516381872c825b011402381be824b010c02282aa80370abc1538125003620d418b4125808a0f7c546401b80ea007402382af00865be40a18789054e0a440398021008a01dc03c801b15ce2c949e9863b0c86199c3488b450d821b2436f86f7253210dc3818a2f024a2adc1e182b5057e1cb44a0925927ae0f7457d41258e06579cc0e897b072224e4133872c80370a443d382a7003604b45118209024a0eb4555838914de1e04a5a412d808a0f7a00dc2a7003627ec02382af0c76280a00dc6eb00ea007402382af00865be40a18789054e0a44010804500f21c0c096814507120e741c9842127a61a44333843704ce1cb44a09259092e16341ee87730036267a133c0430082011402382c3058a099c135904f204e4054828843f06d70134437414585221c0c022981d07be1082096c2910e061bac13287a7008e0abc02196f9008a0bec93583990f0225bc4b594b5299a24e41db8145025a4f4c4fd412d85221c0c03b866706d61cac39684c9057e04b20a2c2af003e011c364825b2f362aaa096c2af0522201c03a8073003e011c03b807908765e6c56d8145145a04b221dc5b3055e0a44403807500e6007c03b80790d821b1c15a82132a5e1a4425e812d15b50a9e229843b055e010c0238789054e2a2c293850115120c5c2d48a94854f011c15780432df20a9c56b82910f4e1e2429085270ac213dc28084430942242c4bb853b092e203420b871d0d2e1c0c58744a1808e010c15787890a4e1dcc27b82910f4e18643f584a116261dfc9ef894f07120ba4bf08a6c89430c5c15742a785221e9c15787890fd6128c4bb84d309420abc3c48043008e13541538afa89ab16ac4e744d38c32010c023877f27be16a41c4852709ee1dcc280894f2fc20ba453544a38522011c15780432df2128c2de89ee89470a443d382af267624f425184a1107e2abc5a294b924d629d2251c9e904122762250c837055d114e42082ae88770abc9ed829108761e9c157804700865be44b39259092e114c50187030942203224bc291092e12864f785bd13ed110e2218ad70b722b5224bc29126d627fa229c041008e01e401082af00865be438b8697131e10ca221c5bd0b862bb221dc2af0f12011c02196f912ce49641488041150e4c44542843b131e2a4221dc70327ae0f7454444298f2e0f84bf04427808a011c9e9442194de52e4555441d872e2722202c39113910fce0208045008e47ac8318269241d006e12d801d0036061c1c243e9956e079454a43e3964a19ec5a243dd8086011c15342af8782) (q (ReplayFast.packedGroup 6 0x1b8c00d8a5d0e0e49ac45c896f165624e42134021803627740bf81c502fa0afc16089d90082011401041c58286282c0bf89e10036277437189e513d20ee4ad5417f8272280a0bec139140620b40bd86e302fa278400d817f13ba1b8c1db87812b561c1c00d801f00ee0f141078a83068a1e84b768d5f18fa199cbb3417f876e006c52995ab078a2aca0bec8312ec201d403c882d0b1e010c023852082f7050c505413f8f56232209cc13f02720e94417801d008e2a940bd8b00827304e400e807500e601dc03c833d105e2cba0bdc143003a2d649ec83588273007400d8139105e29720afc01d00362974333866b2ece292209cc139028600744178b5915761b9c9f495aa827f20fc00e813f105e2d4a09fc041008a254c00e8139105e28cc0a1801d16b20e6400d8a5d00ea01cc00f804500ee01e41078a9906c20d148f391fd03c2080459782c5167d04e600e882f14fd03be0778350825b1e0ca6e4125928a248431680ad815a48bc182911081df19ec3358b30803b04b409c8837003a049453b83b10df6395412a8ab301de0e344e440ef841204b409c8837003a0ec437d8e5504aa2acc1de80ef1646057c66786e10da20914bae82bf024a29dc388842112ba1e643d188d905462cda09cc01d025a04fc104815f027204b400e82c1106e333a09cc12d024a007409c883714ed04e600e812d027204fe41b8a2a8273057c096801d027201cc00d807705ca01140f08837027e10748ef413f825a011441b8041208e010c8798389074e0f9c22181a5230d04e6077883716450076092812d01de057c104801b00ea01cc020804500ee1eec09f8361003a0b9409c83a702f62c745118a6f05820d1490691dd04da41620bdc15f04121dec0bd817d058256d450c417d80ee01d43dd83610082011453a8a2703c20d148f3826b209105ee039815f003601dc1728209266225e449680750f760d841df879b297629d4513834506e5007609f81e504120efc092812d003a1bec1d8975d1caa0afc12a824b297605f209fc12d027e0e9c0bd86fb055d05ee09f812d003a082438881250f3601dc0af807901de1eec35883a7038a01cc00d82e504ce05ec02080450ef61b8433d91e51abe417c90f82ff02fd099e0af8a90838b057c548812d057e071410482c1143504fe03b815f00f204b407787bb0d621e6c0928209003a010c022824b027e0afc16081c504ce287450c877b0cf60ef421095d905fe0c04880424b8f36057c1048aaf14ea10841c689c2827f04b4077879b024a082400e813f0762092c0be8a6f08420e344dc424b80ee057c03c812d01de1eec358879b04121c44021877b0dc219eca5d872d1abe0ef44a28a65124202b4316413f82be082400e801b00e601dc172813f04ce380450e413f80ee057c03c812d01de1eec3588209003a04fc0be8a6f077a5fe209fc0450cf652ec8f283bd03c22992092c12d02be0824388801d008601141d782a7062e0c8419f81250f3604e4548817b14361dec370867b0582357a09cc15f041200741df81e5155e28746a5817c824b04b418b82a7024a08243888a2b15262acc202981c825b082400e8043008a04b418b8a95156e092c0f283c107ba2d3a096c01d14f60b0c09f815f003601cc0228077025a28bc17284971356477a096c01d025a2d3c3be815f168a0824022804707c62c9437b843b0c7d04b6161815f003601cc020804500ee1284172812d003a01cc0af801b00ee12841728209152a1e9c2108139156d04b61c4975f02591286161813f04120074021804521e6125c8ef830123ba0f5c54a83bf23c1125e0208045208e010c879801d07ce4f3c8c342c3803a057c5a282090086011c15f82c1145e5d741c483a5156e0b0c2108b4f0f4a5be457343c18782082221dc66727fe2a5209fc01d02be2d14104801b00e6010c0208045008e01dc09f82bf05ca0f941f5975f064229ec0968b4f0f361df41f18b250dee18fc72a866704aa2adc1de842105fe57621f1c77d003a56d454a412d803a057c5a282090e220104023812d164a10ec37089410e5e13241a1c6fd091904fe00e815f168a08240218041027e0b04517975d07a20f9c1d289cf156e0ef480e413f803a082409f8b4f07c60d0c4a043e3892e00740af8b4504121c44396842707c5125e00e815f168a1b94517975d02720b0c55b44278e5a199c213413f803a210409f8b1288a7011402397b30c821b7cb6a443b803a0d0c104413f803a057c5a282090e22010c02080472df21e245738d1d12f624e421d8b250dc204fa21dc045008e4f4cbd986670dbe05121f9c305060641821f4c79725090d0ea6a8a9482bf00741a1883907d20fcc53d843b107200740af8209139e0f441f3904d077e2a520afc83f107200741f483f314f60d0c0af843b83c20cf4592415f803a20e41f483f300ea011403b836102be479a1f4c01d10720d0c0218045071220fc5a7843b14f61e5c94283e88877007421d44438412267cc0089c888770bec4d5442185d654d21f9c2090686091c1e0c711003a0c5c54a94e1156d0dce3bd804507e6477431387c286870d0c00e8041008a20e44a98a2e8687007441c8a2f068620fc5a74343803a010402282c3129a2ada161c79b0712082400e953505d60eb453d42a7808601141d98df92eb9082600d801d0286295a0e2c3b12eb9) (ReplayFast.packedGroup 6 0x4a8a170c01b05c1165e00d92548b1b006c996456f80364c7a2b5c01b2635157600d855c8ad3006c9624037803600da043c01b010d14ee3fb87f5031114d690c9217093242ca299c29304ae09540c2452f9a860efc1de8dce8a3b1dbc67980028a171fccbf14509803611849b84137829e04da0bfc16f02fd030e06d80c2816f042405b4203843e080a274c2ef148113963b992e289b71dec32444d78f262e521f1c71507c50f7636c83dc8413028c10444d58fee2df2269c8070ba112ee0b081cc89471b3caef44a18f025a2210dc21b2a2d125e1dc88528247052c0914205820a0812022c2ef0089115610d84ba885714242154453878e551a1aec3c706b9110e3cb949c88771e5c48943238f2e0c8a194c79706510b0e27f82c28853175c9da442785be0e94b0c44218f2e24ea20ece25257d1016367983087c711a4bea43dd8d92516a1e0c77b28ed0ea63be95b486e700fcacd43698f2e514a1aec25112e5048e0818122854f09fc92342a380361054282855d263602e4248426f80a6016415184bf04de0a9c1ae85e086bf2cec2d789c086bb0164029847309821c6c38a9295068201ac01189f913e2277c5028a010f4a34744bd892f0912123c200835d141e0d7c3bb874d27820e24a9a89eb07564a6a1afc47300a601641a084c10e2a281438d8a011a3a25ec2448401125e0d7c2bd89fc86bf11cc9a5435d8dc60b144fe86690efe18aa1acc78510090cf61d39256862f601c9f5952c854f27e41519269054e0a8c234805300b20d04247806b00461e3c18b880484df0a8c58b833d24d209ba19ecb1706b20cf45ad435986ba0d64367805300b20a8c1a084890e362d0c38a8b4b162e01b4035806f00e217dc2fd883716ae497c2c78671039a47621aec3590d9e014c02c82a30682122438a871b106e2bac5a18b4b162e01b4037807116ae497c2c786710ac649321acc05300b20a8c1a8c46909810d0636086c709810a8e151835106822d6a1a8c2a3162e0cf62d789d6862f0ec494d42a3862e27f419e89f905460d045078351140a0d7c50083590bca4a321acc05900ae01bc0388507002a0b0c3584351862e27f41a08a0f0dce1dfc151846d13f20cf42df805900ae1bbc24484010a024a342f282c3140e243c4bd892f0c56199c335984314010d0e036806b03990cf64fc833d159e0d06151806b004a008c23686f90fa65eb49318c3d2832061498b929a867b16bc4d2432783ca279a18bc2a3058b11b49a542c380b201542ba87b10ab5043e299810e85470a8c4fc42afa2a212648a942a793ea16a450742a393ea16ac4c542958bee474a137cb030b56275a136c45f082a1ab2133d4812c3611b4adb946b26f6115422b92cd0916185437e835a8497137ca0b84bf275e5602104c01b04be249a102c19b2d8d071e3cb8326838b006c1ae41bf892a1744be685b7195d05fe99f858e82fb0554181834a82f7120c290417989fe1ec49e1415f8fee0bbca79414380fe01f4357413f8f9a1f6408d4139807600e480941118dc21e7c2b1863081df1e7c2b195f680f324b446387a1068a611419b86672ead01de04e925080eb0b3ca7182b325e24512039c6e5048e0b04137404785d20d1409640458f2e0ea419140439976319c1dd8c7880830f5ca7340218e3a5c64b1d8110803f0cc46d9401b8042006c17384292a71007636086d10529006e01087970086011c03a801d00f2006c4188a98803701cc020817b27be259c948804512da24b40be833f00ee006c00f820f0efe13f43d0815f0f850116022801b14a613f45494079804201143cb834080e701040bd807327be00843cb8043008e01d61c481c72fc101ce01081431506011455987a1003628f400e8abb02fa0cfc03b801f041e05ec020877f0c321fa43cb8043008e25bc4b68937125a4e74ae384f718fa5d9c33387c70ac21492022c205004101060a180210f2e01040df8aaa8083008400e801b00ea01cc0218041003e0114023807700f205fc0779493165e0eb409c820f151a0c844a982bf07720cfc1ab95d7163a5d9c383813f163103be0bf817b0042007403a8073008a011c03b807902f203bcac88b2f14460e4c54684fd11b2236c49c897104122c8c4148b1d0e0e0b040e24209ae2605ea077c0210f2e03bc0df8a2281df05e401080ef040b0d5c0be41c580421e5c00e807500e601dc03c8453105a2cba0bec205004103be0bd839302fe006c00f8077041e07144a180ef04120ee427e88db12e21ffc3bc817d1645082654686ed152103be0108797003a01d4039807700f21c9c38382c10e5a114c3338b2f16465d9c07741c582f649b442884fd0ffe1de4549417f80421e5c00d81bf148d05e60bd8021008a011c36f959102f105f6022804700421e5c32086672b221bb40bd874d0ef20db466788d90d2224dc54893e51661050e18b8020827300841d6975c823b42e491082a123f500860398079004204e408e883102850476010813900e601e408e814389ea0104023848a823b007409c8b4913c205f44b6892d028600745ac8781003a010c02393db023a14845a98ae90ac20da43cf87c082fb007409c8b4902862d644f087812d122752010c01d0036008452e8139169205fc51982c102fa27820bfc01d0042050c5ac89d502fe16bc58a417f8082011c26f8469068505f60a1801d16b2)))) (q (q (ReplayFast.packedGroup 6 0x39ba485c7f1108924262fc9224920f103c043473381be0364804473188ca163a359c7330d661cc2217c6e30ef21ccc98787fe87ff10bc1ff4903a7be1dfca9142418f2e090495386ae9203443483290bd01564522441c14f110523f606d90a091f71abcb99808691f3110492448f782a606f247ac5fb0bf24932479c0e5219e44048919125029a088c1b948658096422a412c0db01c240123e8c44506d50ff6a35843307fa149a055c08b01551d661ab8844879f01441e746cd85360a7c83c468d8bde449a2bec553028d12ce084868c88b343c41b5913488331bbc5d343658f0e4a0a033c06706ca3d6c2f68f60873f16f42da8bf486cb17bc2fd8ff4840b0e7c432406780ce23cc1b28204820b00fca2e4067820a23cc2f4836507de1064abd87df200205bc36686c51f4e1d2439483db07ce3f6c03394a708b1019e3f986d90d9a1fdc0339403104a294222ccfcf1fb63e9c36c86cd0d8a12cc0438ec5052603b41358ee705720a7c67244198fe61b3436287f10b0e119420c884486cb17b447942058bee3fea082c8fb0a7623cc3f987f10bd215f41f783ed020a21143dd85ed1f4e3eec7a28f0b060208a410281550fa104163b6857d071217a43b587612cfe23e41f7845907da4b541ed88f70fe61b6436686c50fee1fc441f874906ca03cc259821904760a3c40887591f763d147858fdb1ef223d40cd81048eb31fd43fb875886cb1db41c492d50fea1fcc36c86c50fee1fc4149881106ca1d662dc85bf1baa38b21b2cec51f4e3eec7a28f0b1fb609ac180815506c915f6abe88fc88b31fcc3b086cd0d8a1d643f884590e9221141f6857d0fcd11663b5876108ca11642aa48fd8ec21dac2ac88f70bd223f428c86d70d8a122247ec76b0ec215641f7855f08ae23e4b3f87f30dae1b3436287590fe223f442287490a4e4bb434c9623010d23f63b08cee91f723cc1f385ed1f9d23de47b88f98ed61d840b0816f0ab123de36b86cd11ee130a47ac331065e3ca47c8816110d523ce7fa87f50fe61dac3b086d70d9a17a442688f50ab205bc47988f78bd22ad247ac5e902c22ad47fa87f50fe61b5c36685e911e7130c26981bf192523be3f987f50bc10c563cb83150ee923ae027804b2131234e46988eb0456087490048eb91a647dc110921091a7087c116822923f521fe94d86f501350e7e116979886cb066cbc2836510fe23741cf401f82960cc400f975b069506ae0ca81ab11a523a63db855a91cf0d1410083368b1b0f0ca3d84d52c6e1632471c67b125123860cd819f202506569ea81948027426c84b90a52132004c84f40ab9ab602aa46fc5b917c12346204803691971a9c22c92ed2de123269318844917f036485f48b996be0ee45b148b38b522daa458cb6f02222d9a456c2ef16c922ae2d48bc2915315ac98548a784a2229630e86f70db9228e124839329c1227ea639330913b13fc2b9852491370434a82489583aa07d20adc75f0ee6147a0abc15702b6057487148938da61b2c2604891813a028c15c488f98d60d146674813810260b217cc02d05f1202e40588129117076c109488998a231e46148929196122168509199053a468a441c15502b2431a440c17718fd21ee8fa8303246921de5f185c317d921d63d387a30f4a375a409c8131a0521ce41685e090bb213442e8cba90df11a4436c71b09810be601582f890d7015c11a808689a717a426948618e0e1c143808d5690bf03c4a2883c303112176bf68ca490b701fc04282e490a71ec4677484d909a32bc2da8ca2909b16f42dc8c948a971b24360854a9097311c1df8c349027337c1df8cf89017202c4094849909238246f483b91ad921264248d49077e372a424c3bd077634fa423c82518bd20d661b883387763112412c3bd077231c219bc7a7066d20568e38627237d134e26985b9190d204e67d83b919d5202e1de83bb19b920262ba86672f251fbe8f7922b0606444a3f4c2f103ed1f963ba851f0802000a3f0c66913191f663bd8921125a18b43e181df067e0c8a3e2c3450f421f123e7c3d70645090611d8241038d1f362de85b91c891f1ebe785228f571c243818d748c4b094c31245958b2a0eec1df8d28861709441854105820a56323cac7930a45040e08196c68f1703b4b7d47858f3616e44064777978e0e4c60447558c3a1e1c3ba44e9874613a2060c22b01811d363b387f509ae4fe43e7942a8e970ef4a8047458e12205222ac04f109a1152397d36509811c96160971e8e1711ac1ff46df826600c40fa46bf8aba0ffa05bc333016d1aee37a87f70dba4c2c1308a37006d1ade0f682a30a3d1a7634e94c88d57025c0c2458d85ee1632354c61b262a4c42352c7830c5d1a5e37393df276e00f401f877f0c5d1a360a78331026e5d6c960430f8f52107c38585c108ce13e447e849e8037006c187468b803656ba341c01b2361129e00d84a6887b006c21e4679803634d2127c01b049d19de00d97e48cdf006cbf8465d803660ea325c01b3065192600d969e84b3006c12c442f803610ba323c01b0f2913ae00d84ea8c83006cb52463f8036248a31dc01b11e518d600d8db08c63006c4b24629803659b230bc01b2cad185600d96108c27006ca43460580361a92300c01b2bfd17f600d94108be7006c9b145d38036502a16ec01b05b9174600d93728b63006c92945a78036) (q (ReplayFast.packedGroup 6 0x44624bfd1bd036a43c2480c6c729651ace36097f68603519421980ddad224c62055c2870d6603748db8901060202aa143c97f050e06d40db901292ff06bc0d481ad20350a1e81c81b321c904263f987270212180c40c82bb155a0a1c28d851902d60eb4099927725cd1f46393897e85170a2c0d4819721b90a2e47e819d22c90a1e0588109103a1fcc143827b0c060a2c36e846d0bbd052e3e8814a89b306a426c493b927616bc1b54325a0ce45cc19291109247471c491913493071fcc08d92fa930325cc8789045033245924bfd6ab18290a1e0848603050e253693f85de850f0e9415d8727155a06242ce897484ef09dc1434815aaca122a3cec97300c504261d881088b9311548b291d5214a17248ed475d82d650d2304c45512fd0f06a848721302504261c4872710620aec1d683e707c20f941e883a52a121d3c3ae828b050a2534b0d8aad0782146c28c816b0266591431e858f0062021422b875306ba1154108842f0212189c29cccb916da11062d68ca487831c9c15d8aad0fe602c44c195bb2a121c9c1ae88612c361d3c2b089810802145c31e8455085e11043ce860907821b8448186272322205429c8ca0930705942c7830508ba26060e093f11041253694681888ebb20c43ae85191542122a3aec8310e4e0f4415d875d0eca26023aec8310e4e0eb41f283d10eba586c4c180b12a121d3c15d83890ac21f1c293858f010225349fc84012a121fccaac8775130b1e6422a83c0929b1c9c27a894d12e9260e39382bb0eae260620288208ebb20c41d283d10eba260c3e389810b1e0464036843c930714040c4498190621c9c1d683e507a20e943ae80b12a121d3c15d87f30f8e1dd42c784f5102e02049fc89750d8e2534236961730091d763ab875d10421b3c2cf818892ff41148ed974922c925d637e848e92e706a40d6902280c7471c8229135236643c40d9806292e306cc81a420791fa081c4b2c1b320892566370877b2b9e57da4abc8972eb125464a8884e92a71e4cad440cd81a20334229802d042525462a1950888fb0bdc01b4335a28e48ac19a91fc85130a2423e494f9a56132c697494d8d8e5e3a4a4cc25071e30c235fc6bf006d250e3ef873092831f7c46b4205840a437c87182ff21c923de47b92eb2b2524a649490ea8d0b0554b684609885e1b84304868492773a3c74c8e868f3b115462a8c590f3a0f02494d1ad0606463a48ac051009e012c85748f3829a0dca46bc46526ad1cce3c995090382149c41084ff0d821d3c9414471a84a1194238420781be081a009c0132009037e06f873290cb014443248998a860aec957414b8296431c0a790e2912f119435891f901020742071c219042a234a06ec0e301b9116648f845881bf039406f473381be03a4070903e8d67037487541b988c2149cb9f81b88d0f00ec01e803920290f0621786e107821a164818cd48c4f17ec2f7924e886f12fc22b843680f301e446b44d991e6442222ac733198219c465e41d188ae4f22084d165233a42943439193226a47248e78109011e0a840e88335007a0fd422a44cf8cfa1a143398e84824b10bc37081390e660494359442f922a32c209ccc591842316c624867b027106f63138c5882730e4c217412989b206f444b889910f2233409481391252133c866910d222a446c87e82ff2b15133e2678447088124a60de889926ba0034025907c8c4f308462d8c53189219ec1c991bc81b3039406c90a72172189c85a4927924e48c48a783332409249e4939149065e4502493c331066a47fa491c331066a465a48accc30b52329a45fccb718a2319ca5f8cb08e6719eca17430588c203dc49184f482471b24a72405f8e4e1a9c39981232365007e02f80e701b222fc85e90c12152423483f8305003d216e42d88130b1d005e47b889710f2005cac9912a902b44bc39491348253005c09444c3809a2052238c6af0d4e08ecbda44378e3e130c25f8471086d219e02688669227039448948bf81ce22fa488d5090e42511247ec91121d517d647e8912888332dc64b879f196e0f046584207888217d2094c20702511f460a98914888311048e5913321d61f448ea44418e52110247ec0e911f9248ebb0858e923f08ac1118229123a47b222cc91d122d110622c8441239d247610c964911a5245e112822d23c92446870872921e121f601e8627089659d2433c051009e44fa40ac04f00964212399c225045a464a343c815231919d602b8231010d081e33a9137060a451a102c20706020c0c8c541398272444411390f482730894116910081bb037409c9077218e404c871891721e104f6056910081bb0374073907681c7132448c8205002e21f4433868701c640dc09e909c8d0f429409e9044840b132448c8205210119d618083032271062e0ab818a8beb43848ca91a9044217d21b5c911196d052e0aa8153029644c2091c6870cfe19d474240aba1d640fc09180ab2265038e227822d06d5037e07180df01ce4172071d03501c6468a06bc7332136035c81a49199232247407180dd2009247681f80d72141246606f80e701b240322fad1a3235244bc227836a840b012c01d9025226a44c42fa81550409245e09e844f009a053c1168e4a824700ec84e90a1210242940aa804d024608b42279494922b05640a690c88a6f14dcb8b4913aa4243ec85b49118ce2) (ReplayFast.packedGroup 6 0x207c40c881d0bbe0aec0c989cd24fe2ab42459599112e5c74a0d851908ba51ac28e89710b1e0bc4445814902e207dc15e885b040e2642055c1af015518ee0d181b72051133e4c8845506150b4628c88e0840f234c43380df0b92081c4b98687099e1ca442b82d10c76249cacf4923835e06b483545c98b9206b40d4901686030c0428c882d11c3122c192c60d15410c064168017106223844918325060220c44cbc19308ad0c063938997251a26141808999831206524cbc2bb155a064c232874f0d6225c43d986f507be1234251d63b09450c060c9856127f226443d99497060126161e2934510b60fc2192c923105a20c4413872707120f44a8483250e4e0aec556848b27f2542494687270ac2100420289851041248e4708727106220b415d8aad104e005c3f985611032177c4e6846d0162122c22e956512e2248c143899092474e941da413d827a248c86e4971a8d61054a324923834a40ca470c727106220b415d8aad2af6117424548d186424b52438d0d30e520a2a3f4c56b11a21afa28ec51d10290c863f483208cdb1b543364865833a45823e8c63525a91cce1e888208d8f0134432467385e2071a31dd10d034a419229bc20f052d0c06a338301109d12ae33e86731add116622c891f23ba089c908445782e20d820c7d2cb031d06ae37e8532832b06ac0ca88e12f7e4342229c38d07363742192c7df0e9d064e04295888323473c8e491350a6e476a09ec1910326408a009c013235244d4491887122c9036631d875c815706b40cb902e80c702d4189875c802f20c4055871f00c620b400b816b0e66163a00bc45300c602ac00b87b30382120c9b2846921f1005e393882d0fe602ac38f845301620c9403187012e2a525c1e883d7078a0f64a5795bb08d21bf494693f52dee1b740c484832a9e163c12983df06420204358820f2ece115c3e884ab0d8e036400b813d16c11b1e190820516c1115e22a897e88a7018c055871f0fe625c40b5882d05762a842c784572dee12fc36386d308a62404167928e88a702ac38f806312e205ac416858f2dee1b4c3638aa108ae12fca33808505761fcc1d681330062084c229928e92e3018c055871f0fe61c9c058882d057611a437e95b92dee124436e858f082a102412b8253010201b435880372c1e5d9c9b2928f1a2122665d58bff071e2f12402cc1b17960e3c5d9420791fa081c2e487290a2306cc81f406381561c9c41680630a221d6c36186d3000614742008aa10911144640f87010e3e1fccadd84690dfa1b7413d827507e205c40e8830509810c963c786fb100a09ec9634063905a02ac2ec8819103e1c0438f87f30e4e11a437e89750922118444c8aa10a22145c20a84090b1e51940589707112e01b40b893270eea1b740c4825708aa18d44c0806316ea2d845b183450649250e7a881a31e59224e4cd8892927711a4b2148bf96d62db442cc5a916ed0b1e42c88c1058e0a6c14f9098902f06b4810473388d25bda380c611105a05fa055c82d015517264b890e089b702e405d80c8846308c444543fd924e311a168d0fd231e069482941098f26187428c83fd0c8502ae05581090c0627342ef41098e4e02ac301810902d60aec556881f0bbe49fc2ef92c3021a1674a4486ab12e90426055860302fe0b4405586030212207c1f881710b1e02142ef85010f8e1e5c1b044ab97ee30242d48bee85a302ac301872702120fbc44b881d103e0b4494484db28ce519421984ab0bbd136e2b0843d88aa25fc4c84301aece10cc01a820e85a302c439382bb155a1fcc2ef859d12ea0a0e13a82830db9033649d87d081571fcc39380ab0a361464066861d0dee0b44b18864308ca1abc3d983fc819b0424055851b2a7e05ac2b0883105762a844a1858f00e20214a33817f019a201c180961b0b9211542178627196e32cc64b84db19110c06961810d06020f1421e43fd82d64b9caab80b487f711542e48627196632c464b8c8909b632da185c30b035a06bc837430ba08a06dc8de4301a91210f2055c109106202ac3c986f706020feca3387b30e32163c1fe9497010219941858bbd051d0fee418872701561d3c9fc430190621c9c05583d9082a1cca055c72710620aec55680ab28ce5194a358433005e0fec06440ab81561c9c41882bb155a04243a7830102e205bc3808753102d1c06430928d0e020fc240bc90112e90c06418872705762ab42c7845d117e20c42c7845d0e4e02ac15d8aad060205fc39382bb0b1e11740e088170e9e218640385c908aa0a2c3138b6c902f025c064928d0d9e2084380c3c503110c063938aad091502ae05583d92a1102ae18083ef0e4e20c415d8aad02121d3c40b858f02e2059405587530dfa123c23782cf019d02ae15f8265100e1724055827f06420b3c22a88610e0102ae24584010155205e418872705762ab422e8817117f1d4c2454817821220c415d872707d6117413e92d503821d3c18083ef057e2ab4403949710c211542e487018c4e22fa180c7270e02519c180470187de0afc393883105762ab4058810904ca1d3c4cb840108ba145c2c7817102ca1c04055809d2aa6114c06747018fe6025c13a928d08fe205c08d818681570a1c48c87d10156189c65b8bf717f21c04b9449978382122c04b80c90d9e526a4c8cb7116de2da45b384db16e925fe4bf81af0352))) (q (ReplayFast.packedGroup 6 0x147616e9638899f025c0c486330309131e0f68642896b381c1c68daa896325cc4b290f08407476c852849d239d035e10180d6895b06a483a405baa82016a251c8950db9126637e841c80bf47248e7805f06e511be04b86ab2c4a061a22ec2f5006d10de04b8377030910be8c19095093245fa1fdc1b5040a06748ae43c183b2083a192c46d29550b4637e827b0db90a8662d8c2107263122145d8251d9d01960328f4c848306a40cb81ad2021080e0728824837b06cc0da902e82cb42540b2917c837343740d8903282ff1bf41494165854245aa09ec6c130b104e648985f4824b0d5c19140b5a07e06dc8db4077832e06b481940358a36018a017c07100da163a00bc01710ca43aa00fc2f912bd005e0d4819721b1004e393801702fe1c7c41688310576064c380801f08c2163c2348171005e4a340098189116a4c641e289852a120f941bc8dc1042601dcb8180cb098d004e017882d1062007c230858f02e21c9c15d83250e02064c0bf871f002e004c4c28035076e0f1c40d80b5095a54640658195005a58cc3a793f911a211ba05ac727002e20b44188701005e007c00982bb251a0c940c9882702fe1fcc05a90c50e9e1bd4964948508b902d601a83c7076e1c9c00b882d10621c04017801f08c2163c0b88013130a0aec192819327f2234405a9767041e00b494d819508dd02d600b882d003e0c9441884610b1e05c400981930e4e0aec9fc88d1006a0edc380802f130a05fc38f925125360a1c23740358e4e005c41688310e0200bc00f84610b1e05c40098985251a0c94264882702fe1c7ca84882107e21d3c3b382bf27f24b5405a842e802700bc4168831003e11842c781710e4e0aec1928193104e05fc38f801707ca0f44a8488210e9e1d9c9fc801307f60ed40e381f7005a07541e080ca80271c9c418801f08c220b415d802f07a254243a793f902fe1c7c1f2928d0b1e05c40b28149064a1c040c98827092a005c4888d1124a2115410a8dc126ca4a6c01a81f7117e04f4009402f905a20c400f84610b1e05c40bf8727057611a419287010326209c38f80170bb2207c40c84a9096200bc0c4812507e20b9459697cb28f6120413e4125916a062415d834d08c20c940c983e507464c0c0fa963307be1c9c3a7858f02e2059422a879d117d02d609c8783024900be0bf801f0e4e20c441682bb08d20c940c9871f002e1fcc017889715521e4c20a86f50dba52140dc402f8e0220b4418801f02fe12a42ec82bb064a209c38f80170fe6213c9fc8455117e02c41908980803f20c44168193057605fc00f816b094e5b344168831003e05ac2c7807102fe0aec0c984a70a361c7c00b87f3103202d4a8c82d0803f05fc38f801f005e06f40c49319078a11a4a848e94837b20c4416819305761c7cb20847328a212f4b7b9497078e1ecc6e092b300664d1412d83e52e0500be418801f02fe168c380801704821c9c0178195104e22fa017c831105a064c15d88270e3e0f841e89509104210dc3a78767005e0ed40e3846927f212f40fb80351b81007e3808831105a0aec413817f002e176400f834d037a0a1c45f41bd82fe176400f8189106220b415d8017069a20643f98377025302c440a401f903e05fc2ec8701106220b415d88270e3e005c3f987270406020c0b8828b07e2007c44b8d2510fe117200fc28b0e4e005c418882d0576064c380820302e2207c1f882e526a205940a4817f0bb2209c38f87f30ac202c4234941f11a24efc25184b908ba521423f81bd003e04a4102c1a9035e065c86b41bd840a06f2251c71f0982546422ec195117d0a2e0bf8831105a0a2c393941f112d0a2e1f2820300da020c40c881f02fe20c4416819305761c7c00b87f3051612d44cd84b908ba521494d82b909451176245848f2b3255941fc955d2c96029c0ed960f006d0a2e1f2817f0bb21c04418882d104e213c234934b117e11541454203905a20c42c7845d0576064c253817f0e3e005c101429790b22daa101c4692f52122a06cc1332e7200ac94d8b40816b224c26080d901690286897919f04064652017d34d0e3e0fec065881b005e00b4050820f2dee0a5c25e44a3805e00b429b43fb90421d8c3f9934d07f65f72237cb6516ea2d745b088e316dd0fee364928e86435214ab64301860206bc0db9034860346840d6905a848354649fa42078cd22e2a0bfc20706420c04ba7832102d620b40bf94671062163a0bfc301002e081ca8c882d02fe1c9c1208561080a4fe4418880707f505fe308817e864320c4190443d87be128c9a544059282162a190c727105a081c00b82bb04820c0494d802f2ea60c8423781930ac24d2ca76884f0e0210f2190c01705764a6c237834d2a32064c393934b29da213c393819329da0f9c1f288608603180c4168207002e0aec1a6894c840f1c9c416820704831834b3b42078e4e20b416883210ece1d9418087970f8e09040e084150f661c042b084cf10625664393882d05a20c843b3876506021e5c3e38241038210543d9881b040e4a3438080170576064c2c78171038e0f940fb83c1116a03444304321840e1c04180882d002e1c9c2b08733050e0c843068581091625c420a899086431e5c3f982bb032610145568821091614741eb841506411cce41882bb080a1cca103c70106021e5c17d882d002e1fcc39385610c06) (q (ReplayFast.packedGroup 6 0x19ac6bb4911a38a17e49214903954a261c204820891571e24a3845edaf260c8a14ac5ed052921fe455887e89e713cc27680869117222c2fc85fb247523f612980368b43140442c85a091ef553c48048e3821a4bea46fc789293d0a5646f829523ad23863fa93528bdb17ac2f785ed23a1237e2fc85fb249523463bf896a917f1cdcab648ab8bd617bc8dc488ba37217dc8db487fa37617e491f487d9cbe16b4600447188e2381a43dcb6f16ea19ac5b845378e6e14da435d48d1905216e001887d06e63dc2336c6d50d86187c3118217252e2bf433644bd8b5616bc25e482181721fa240bce751c0a07946f147db91562f323c2c5af0b56399a238c4711d051d3e3db95148e4b079463346d798022eec0f28bc48d8b1b14366c6cd05360a7c80346cd90b6402a362c68d03321b1414d829f21211b16849829d22d11a363669103053a41ea319cde71cf2227c6b546279bce0d146d541238dde1b6c1308123092213cc94d4611891e1cdc36e460992f223144bd892f03c249945bd830c8beb34b493794f88a6f1cf436e44d18dd61342296ce071066381228bce83106639d226cc46508c21d22269ccb918a231e461487790dd60bac268c24906e108ae1158229246d12f67358de11cd910fe001844b087e3fba238c1e51bcd101646d87da860b014c02c84be857b31fc1de8c3e846356043a442138dde5f6a101d26f0e9506fe016980a8323222c15e41658e42096c11882bc80570f9401540eb8e4a0efc61b40e78d8a1b5c24640e58a5a3352031c003080256145a0402b8056000c20086d30ede1d6c2ba872700c64d9c2688845075e58aa031c3e700561d8c36585750ac20f841e8857700c620842a3861f0e4e187435384550e9e3f747de8f2b0c220cc44f3406381620f9c3938845075e0e9c09980250c3e1c9c30e86a708aa184411a402b8aea00ac39383d12ff6211431983af074e017c3fa976f0a8a4b8408d943a80bf141c93e402b8aea1c9c02f802b0fe61ed427f83d112ae1e4c031860c8057017c232866707ce00ac2ba87270ac2211431987f110060ebc1d383e1031213fc2bb80e70a4e03940b280eb080a10c4437416596ea2dac5b68b7916c21c0c3cd87850efa5772073c51900c61edc29b40e5837e178c39385270fae55142f18b6d0b722d9c5b084cb125221ec346405f87ce00ac2ba85610ae613fc07287f30f6a0f841e889512ec21d3c01a87f30bea005c43f8753012e22d498c85170f2604e40c380e7086a1154089814b09b2017a072c3e7005615d439388450c661fc440183b1075e0e9c1e8818901ca059428c80630a8a152425e41658ac2005c3a740e5831215dc2f180e50a3255f40318133284e15243db803108aa08d424597210ea602fca22821302ca080c0c84165832e189c0b28c3a846b2dd45bc8b6503ca2d8a072c0170b720392015c02b0aea1c9c27f84050f6e0f4418287f32ec2255c11a86f502110c1639384050f6e15dc27f8461108a18cc3f88063046a4ca4271886a846b55e43068234805715d42bb83e70e4e15841e8874f005621143f987b512a20c149fc8455006a12c2015c5610e9e15dc27f83e708c21c9c3f88801104e0ec41d783a70312134ca7788170a321d7409984710a8a00ac22a95f100ee182240bc52709060902269d5850bc6205c0dfc1bf2f9a134c649474f96ea2dac5b685a927f22ddc5b7882716f216e4a39418ba9521d3a0a9c153031520ce37389028e4b0ee441942258dca1c920bec22502f9030e10e80c289af1fd426b4437823210da336c6cb0cd9225e11489169127059c60f440d8ef61032060c0e9018101863be806084b31fd412c487f8bea21fc00b45b996d62de42dc8b6c90ff1dd408d843690ef2e3c5c081e516fd21c607d84f490cf03c45564459923a1162432c7f729ad218680281b320ed09a681282692259216e14e9056897b11a4b9084bc8f9b16bc2d587cd1cd921662f085e510af11cc93048158e465ffc94a460d8f26572211ac7df29d9033e35886a700fa08d4ad980ce8a5f14bc3068e13077237d2306c52f1b010fee0d4860c81cf0a14952807d03ed039607280e7102a23dc8b783fb230120963a996cf2a3211a4a6f419da6124c340a240eb8802000c28c87270482081400b951901d656ec1e89545080a099443586450339206eb38951884371b0436482b481cf476c8d3872923a5039610d80e701ca489a10dd1a701d2474a0cec19d0352065c777419d9de606748ad915522be455c181832f043516462d78590902f205c0cb81ad2061205e8b181a120850fee3949184873f0fec600839f17d50fee43b839f11bd068e1fd81a3035e458a1fdd1bb032e45e2102c81707f608140d190d0902f0fec10290e4902b441c8948729224d1f5e3eb9163033a43ba3ebc1970352436a3ced6ad1ebd0c0605a83010e520c2a3a7cbbd042e0bc419140b5924602d2399c10d2c520bbc0c6472f90de162a380d247050d190e5d485a9176918ce40087d71089081e16082068c23185c7b1460d835a407a120c2410c1a40a40d990d08c1b06840ce90128a23183428890ea8beb172425887290bea18360d488168beb172425887290a2223f200bc871002d11f631a83b52b6211f2103c207185506f60ce81bc83b300b40ec92a08b474a24a4283828b1711a4ac0872f091514de23296f10d4d) (ReplayFast.packedGroup 6 0x211c4bb885104d64f7c6d284a11ce109ae73e8e790c6619a4739423f847e3a0c1cd8dac847f211c4bd892f19721fec1cd87fd0c5e369211bcbff17562e6c5fd8bf917762fdc3c095ac845701ec961895683571fd4add859b0b3a00742f286ab022604340bd8521129a148c65b8793081e02ecadc884508021c5416f84c104264d9433386992e8a05cc1eb86d708e2205c4248833036a439a0c7c1ab031e0e6467e41ab9b5636441c98cf0831f34541c58e0681fb1e04175837081d706d4876405b81ee0c8200ed2630c86016c00e884d03460a5a059c45f110a17ec2fb90a3053a466a02dd3390c860a5400e80fd113602cc0d5961f108a0fc4075887f021a21340c7818900b6056cbc982d509021634b2841aba57621dc3ac40b3852a21fc08680b30f9a063e0db859e8167217c1ec80d7073e167c2fc826b016621a446e818906c60e842d481ab170904fe257930b2e1903f63218295003a14842418287073e063c09f80fd0e8e08fa09fc0eb052a1484241859f0bd60a1c43f83f10bf209ac07080b310d2230c11588452f0e04fc3b9805a84571c9c11b82c8831f0a542908483050e0e7c2cf85eb090211ecac184c910fe0edc1eb83d910be17e406b826b016621a4461822b108a5e1c3c487732baa49ec333818f090a0d8c148418f8d66063a115c7270e8208ac166470b8e4e2112321c01d0bc108fe1f5884502e608fa242c7db0c860e3c24245f9a45217e48d34291816621a446e83a10b521ff468982911a1d17ae7fd85f91ec108fe29095830f12103c3f3823f010d0f7627083dd07e1167e82185f920e513763b2851e899f0ef49bb4485979a2ed41c58b9087c72f2460b839317190f761ee8844840f121494d401da4fe081c00e98210f22166c95d933487bb138c26e81c485a711b40e7930a840f007443a835725762532075c5eb1221007e37c97ac803b498c075820707c60fc414a859d07ba211400e801f03060604b1b85e5006e0b4c90e881305aa1c043c492c326ea4b9436884c085ab08dc5af42d38be650fa11bd4b116f1007e1ee801d01d60a544458845040e0fc41f1859b0bca08dc16a82d30e4600cc3fa97870f1204340c292fb013a0d04a2a824f2e6e007a11bc90330a6202a103d42b07ba00740758845052a16cc2cd83b7046e0f0c1bd87f50b3e23d41ec845f040e257c3d78965060225041a69519285201f44bb821510a21f5421c8c42840f2d7c4af87af040e2dca22fc9090f92468a11bc3dd01d60a541ec859b0fea0f2c14a85e5108a07ce39197870f120434355818525f6028c04e8341056e162c32d92dd0fcd03ae236928b01d60f7400e82370bca12a40e7859b108a07cc16e4369922e334a0f9c18303021634b1b81f285bb1fd4bc388ab021a120497d4237908a0fc407e8de505ca204cbc9823706464b0c4a641f3806e120438540eb88da4a2c1ee8845039e02862cd87f52f0e22ac08684810839007605083f1059e0b7444583e308be1fd400e8183030258dc32e401d8dee03ac2ca81f31a620da497d86ab003912ae1c68dfa88bf0f7405082dd052a167442283f10fea179425586fd12ea122413a845f25924ee2255c3e311160fc4167979329ce25d413f85ed0b2a03ae0758ba485bb4a3405083f108da1fd416e4499974a365c1ca8dc885bb1bf499c85e5039e137498592fb05ba04340b941cf895e1792050c7f5099e0a541ec859d0bca028437b81cf0796060c0c095ef03da19720e7c723114d02861ee84cf108a1eec14a85e50b3616741ec888b04ca1fd437e89752b725bfcadd813912ae0434b1e84990d56451438d84b706f61b1c978859f11ea234c4b887d516be12ac4b9810d02661fa40a481cf035e16bc0508a5528851f563ea8885910a24242fc9207053a430a4b9d4830fd125c65b989658b5e33424abc94d10891f5639485fb0f9317dc8d2459f8faa1f243ba450f9b262ec460b838f1791133ea1583d907ba211437e846d0b3e166c28795d50a66118c267958508de57bc38d8cda8b3f1fd437e846d0b3e1794257864b2b720f2a4a6c5012f0d0a46148942892835c2c4a085af1815250633485af182521d61ee8844908f21d440640eb91ee03ac1c78846922f31ac1dd8c7e920723dc40580eb0726211e4238d3887c70f8c2fb85f9238123d647a91d50bee4762425c21503b917ae2f585ef2385165642585951b15168692b884487bb0f7448b82950c0216842f285970fea240a494c1af036e17dc82044c584b60f0c26245a185be4cf42d0491d971258e243bc35506a613ca408c6dd0136543a1f1d2410bf6470a1eec7f50a020f74377927d251a50ac48b97ad2dfe222c94d807d107e58e4add85b302ea20e42f286ab130e0f8c1098031023204349aa866704c607dc19482b3076e2474408887711aa0e6c491c39d19d921de43b8b64923b21ac70a8e9319ee372248bd28d09c2179243bc811072621da47bd38f19050f761ee850105be16862f285a08f871e6cae987c2900b1dec3e145a18fea167c14a86cf11ee55c21eec2df0de2140441c87f508e6238438a85a10066571497d8113021a5e1c290852308021e4cbe384e10426617c05d83dd0cce5dac34c808702e60cfc402888a91732e8cc258d4e900b1e5c4028ba519b216bc5db48058f2e21ac2d78b652e46201445c952490d721ac66a49139afe))))) (q (q (q (ReplayFast.packedGroup 6 0x168e3fb85a32bdd05560ae8155222d036e06d80e9217d15260aa854883b351845de81d88b475a0c144448587a21212223c7f72f9105f60078003059a4e444608447119a249c7828fb502fa3dca2a4c14f219512ae2fd84ab0f91147628e83f0858f23ac163454189165c8440d9278831f35142d68d3c815702ac31d818e83af02c497041578a9215020a9c1d707e2611c2d1403d82a6055c40b403b807600f487b43978c4e0e5c3974817a35e05540ac90ec90171a441b247fd809a012c8444199a2ee41b40cc911683af0fc4c2381d706991fee65b8dad1b0e07946c841d783ae539a1b0c3f32af20d82073cbf101ce4b9a10ed443043a1f9614f90ac8fb745d488a819920d51f562658d3a83a7074c0ec41d783ae57ba3c2d1ab0352442a237c78508dd1f36b1b8ce08f9317ec6ce4303a22e0c0c8f8408fa2e248ac047922e8f8b140429147ab88b621c23ccc16728691e0e882905b033245b2251cd3304761bd4251469b88fe1482304c5630f8910163c18608877b077c213436d877a10141b64117822e1afa229c39b0a1e0e3445c84531c221a6c63e47598efa1f122e0c5c11b291d2e49c86f68e5f0e5449144398872353a391c3b130411bde9fc95f9283d1b5e20a83df050a24ea351c8b907360e546944627872e189c6ca4397872e0e341cd8d0088231e1c35184108d9b1b342e285c31c3d1b3671585c71c851ae601684968d431a840d6819720551a868ac81a12069190e35081ad0c851a86350915a8d6f2ebc0d481ad20311a860d090368d3f1d7cbde44fd8ce213f234dc77d30451a66333977a8c9b1e242c183df082a1ada321c197205918ce38e82b88c5f19ec4ac4627871a0e4467a46158eca1492105c20b0d365c42309c7790f8117ce1ef83f703da0a8a2e0cd8903ca371221ccd4503ca35fa106c71d041a199217ec5c10be5049e1ca86e32612049c4bb885108710a8e37e82a2855324b43be86e10cf60bf415445fb87360e546c644fdb012241411244978dea17ea1dcd47d0c2610ea03cce071b5635ac6f38627092e4e841dc807909f9123637e8289091917b62f68d90892f381c6b58e79092e379a302c71b2e2117fe281949e8bf710543c996e88bf319ec4c645f382ee54ca210c763084117b66c38d2f092e369a2f5c66712a9174e9ef87ff0dd630aa2cfc667113d13660b584d90b1d162e35c837089a7498c1d8834c83a305ac0e84035acce00d2101c3bd04062572267c4150c09131e3a5926f099d12d62e08e308347068c3eb879d0069069634681a50d9912ce1f388c8892748e4249917a811f42ec906922d0e52023a249d22f243e45348f980ad0965121e830910b033245c2242c387076911be72e85ad1cf9029e13080a6888318542d24039807600e480d44218eb61dc43b787e487e7020c03d84f487bb406c1f9904a874318743c9811a8643229c128966086031a8434f808685b30754a09408f811e22f2150c2d9054108c6377823085f34cd44ab421d85360874a2142dd8d921b443a44137866204da16cc94907160e6464142d380ba0076931801c847f4a3429c40a18aba527c01b401d8142007429c4237888232e2115c22b047e08da14ec2551ad10286050928c852f25e4496897b125e19ec2108773309d0a4633d84208143498c050423f84560e6c1ce8cf083e7226425a8899072a0e6c6c840a1814217820d5ccb70dae11c443e85ad1bfe07946ee418fa07206848ae40a1814249fa09fc6f7098d02860c7813f0bc217942cd818303025f1c0509637006e237c42240a1827e063c2d980a10bc217942ce859b2f8e007465c83c316da2114143837d06f606040c187f7285606ac3cb843b293e5154a388799006e073cac083572e6e1ebc191872f0316077c0f4921d09260c041488e7f0f560a720d5c5e10b3a1794961807b28a206ac4228515039e1ebc2c5418f803a05d409f85b3014217842f2859b2f8e32e42ce8043047e04340c2802d052e1e5c0989471080221141ab81f307960fc4a1594130bda199c0c7903b170e40ec2ff41f38bc251c40c280a30b3616742f2853b039e51542e981f2852f04340c2809d0066211496192bb05f2020c4af9737052e0f2c164c81307e10a5e39182dd252909ae39f83f0847f0a1c5b641cf89023682050c5e1027e167405082d312e906ae4558844814304fc05082df0b3616744ba81cf05ba2112050c6b30b3a1794be3897507ba0284422418f8a2e20cc296836f1ac904fe2f085b30b3604fc0c781ab0bca10ec3cc94b905de06043cb87f5012e0074a38949f2856121c1048037130e11fc96486ff031609ac0ee81df047e0a4414b829d9a2e211c4b5897b0efe22dc7388d6500e630aa148c39d185108fe6008bbb2cca2e6c44f8bf8831f04fc2cd823f030209540c787970dfa527c33b426b84d63a0a11fc13f03571e5c2cd80970a4604bc0c2418f81ea0b64127413f8b3604fc0c781ab0bc908de5d58399170d08ae68a8bff072e36aa0d5c181069a01ec03e87f5012e50ac2f9888d03fa51ec2048487041200dc964884a831f04fc00e834d00f64b0c0ba894d196e063c269413f8b3a06ac2f2813f04aa23840c087f5012e16cc00e822b08de0324a1585f30dfa4b24adc86ff096e10043f489572586020410a81dd03be08dc11f82911d060a5e73f8e751ada37a43268e7a8523) (q (ReplayFast.packedGroup 6 0xd40f182c5108a007c01a81d703b6078c14382c5108a0ec42cd800b0baa4b5c25784a9059a0f440048845050e1724400880301ae11cc24a87f525f6389436e811b0062044c13182b303321a1c14c814b203a014435b822905f218340c990c5096211141e794312886233c3dc864508460d0419884ad04d10d061a7832b8cf631a2166c3fb21d206cc81e42c583c65f1c00541e3806a075c2cd800b0baa076c355802503c60d3415d82d3266a0ed20f1c03503b6002c0eb81e30507341442241e38d5600942ea827903c60d3415d8839076a00720f1c2790e2a11cc3fa82d103c509e600184010831078e38a86ab004a025c2ea83f105a60aec05892b90795075e01a88570015017e0d4900e801717940ed800b108a017c14383d1203a0a1c35a802b06d1017e0058845006a017c2f281db0fea1aac08c878f03ae1ad2005c03500be16740ed87f51072078c14383d1076a1bc4132901d0b921adc114828707121c9c2d980b12b8a50e406b82cd118222844ba87410e6e12c497d827702261a1c0058953029614bc2ca93910d021ef41a28dcd1a82080c6f6424384f2229419542178b5e21aa0f1c1db00be1aac0898025012e00d42ce85e50fea02c414181e30e6e5c342768a5905a20f2c28e41e383b6179402f86ab02260a0c01a80b1004a00c43a988390b3a1fd40f183d1076a0a149bf82d1042e1cd412197210176241a0f1c1db006a017c05886ab0226046441c859d02ea179428387f50b660fc41db81e3072e2a9437782c506820d462a2956486831004ac1888b0ab632dc976880f0cce145c29688d508e1078e058983880bf00d4026c05f0bc9002e026804b001641d484181e3210d0ac6227844d11f10a0e2bb817284e71d04254984283b7076c01a87f504e620e437c97ad001249fc961810d07e612bc97d427383b600d43fa88450dde0974b14810d08425eb439b92fa84bb49fc01a41fd8c3e1fd4239950683b700d493f81d3821a1aaa0d8c02b002505b607c8bc082cf020c36f4161984a30cc61181e5185d05563ab8614828315743ca41178dfa138cb9d40eda59a10d2074c0b10d35039e079816c815b225498281fc811f23bc192828280ef25d41da4035806a17844138236806b062401a83e7294e4cfc1f783db07da01dc29f85450a86151c663816f00d603cc07d80ed011e209c41785db103a02b430f895128ca19943c9850b03b6125c1ae828d1202583caa28116815b02b40c49445042a066c1a88783065e1b140c740ad8266146c28c80e6811f00d403b8cc701da03ec079854307ce178c1a097c70b4101de01a83ed07b60fbc99f83e700ee1fcc3da8827105e176c40e81d3011e12ec2a980ed015a187ca32816102821e4cade40ad8312058499f8871294e1abcb228c07017e0504a22821500622454ade879303f20a3434383970f061f6c0aa91670d8a1d8406080ad129d023e0e9933f0bb621c43f994a70312023ca8580ed2fd25014139825d02ce0ad4b4382b1033203a437a86b083330c84b1d40e9833202fa047c1d3267e176c43887b50fe6023c07481b10c6503a699f94a7031203a41fe86b108a6195c2fd44538cca153c3ca43fd817e53145de8199851a06e41cb87830fb61ca43b040e98c3e059ca1a81330f2600c4358820f2989023e3da94a7267e1abc438852b0312511407182150986066c1a8832f011e03a40e680d508a600e43c181990fb605541fe445389fe04cca25855a81d3130c99f8871031205240b380390f0606643ed80e907fb1b1422687d52c99074e2ed80f309760ff42ed8753086203cca53845303a6083a229c8930f6a4cfca5386652ece153c3ca86b087fb1ed41fe443186ba0ae412e976c87fb224c27f855b25da14821a8c1f30956114c26583fc8337364c1978c6a817f066c2434077806a02fc03b41b98372124a15eca4d286102fe1f3926280ef178c01a83ef267e529c4228077017e12ec2a9863f01da11a41b340bfa94e13fc05f821304da263a05fc43111d101de2f18845006a0fbc27080f30976224c2f1933f294e0d4427f82130ab610c43568793294100d60c48237017e090441388390fe20af44018801006a01da293c5ab18c900d62a2803480ef0624b2284ff0bc6147c29384a911d2212420a86a708aa01dc8b281a12089149eb9d85e2857b062405580bf846e209c2f18189017e34143c784ff104a209c41c85b3040a1ad429383d107ca150c0158483199e30b462b8cd318fe205415e85f4817f34143c788271072498c05f884b00562122425c4ff0a3e120c20a840f0d6253bc42588f500862222425c4551093333c6358cd303ca31fa423c82f131e178a3b0c88f18ad08de11b85518b5616bc65643518e2a1d843b185512b760d4219ac25529090cbe197833522960ccc90147ab87e604ca145c4cb095506c636d86c92b321eac248419f85163d320cdc19b033e06c486a419ba032066c81641b98372066c0cf9022844f08b411391e6865f0cd4198832f2279206e14392bb07e1205e27f85268fcb41a40d991128f93442c0d990608c770f841f68286835b06b40d49002842f5184bbf821688af550c22b82390c7508ce11980bc887310e46c144bdac8a214a0d5c4bd03551cbe9bf948526f918ee378977c8c4f0f4405545fb89fe156a14dc29b0fc907660ec82dd24e24a8496787132f15) (ReplayFast.packedGroup 6 0x1414d818e81c7539c14689012602556206dc00b17ca211432a83ed07b658dca53933f2e3a3324abd85430bae5d8410780db01c608ac0da81b70b221a3480b40e38fca0cbc0c785f1053614d206dc25529ce0a34149827d0c725562069c0b507de034c05a94a70152002c41780db04de038c38b84c504b650fc3c5854d056a1d9c2c6925b0e7651ba071cbe501c6002c9a3959906fd038e0059637294e4cfcabd85430e9e5ebc118826d108d036e05480b501a620bc5f293dd199201b400593470a420dfcbe384090412178a069c3db016b02a4931800b01520a1c06d80e31036039cb1b92c30102020c086884501d607d407e80b5283a1764a8140b586160a1cb1492c3102650fc0ad80812c6e07d405a814900da4aec0868165109e0fe401b94c1014a034c9a5811d1116529426585f0823b32dc237867b1cb616b473940d3923202d41439645092a507c069844f0ffa222c113970f16221a5c58240fd87be5032075c00b01520a1c06d8845103a038cb1b92c300da043445440e7ac6e4b0c03d806d0102020c08692d707e64abc25792630fd24c9c42282610d72204ca32819106fd038e05480db01c3207c46440db81520a1c961806d2576043400580db2c6e587c13596ea81b70a1c417810d0fee0df406589872f5e178a069c9290455033e39a873b0839032e39b873d083902a61f380a900160e9c11b40c1836230fa054c0a900160dd41bb8379074e1fdc2cd859d03060f941f08845103217642eb881d10ca111c06092c30a2a01ec1f980c88183002c3fb80cb0a22034ca0d943900fe01ec15d8299056a00f40cc86870b921e4c44680cf2dde12c416680510181034e06585c9203a00d4b2580d700960a7c28886b704521e4c2458129081e51ac01e91f9056212c439482bc81970fcc4d684810a4102a600583790fee02a441780bd930e178a054c00b06f21fdc2ce808f8a6e5eba03cc0cb01a6175415d40778b5e310a01ac1ad10c100c61b98fc4801709740189263001600d43fa8077021a58a4210808f00f24b0c041803303a605b40188845072e175c2ec843307e6222c65b942b2ee65194185836b1ced023e39c873f25f501e603b810d030a028c01a87f52c521084961807b0102020c2ce81bf0066074c00583eb07b205b40189645059e0b7c682808f108a02d42eb85d9103a01e421988a5111651948fc821106160dac0cd408f89ea073cb21407780160fbc03b407980f2364a03bc031040a002c01a8031050e1fd42ce924704fe09d416f83eb00ee175c40e808f114a187cb6e96d3015225fa03bc2df050500c61f2800b806a002c01880e700ee4aec93f4077801601dc1f0820480f30a2c0f940778062002c19f80350fea05d42ce81bf012e1aac1f083d7017a175c2ec8827105e206440e8753308e265c1b0834d01920d74119840128d61994001847f048a01dc0f980b30d4501de0028077111617b414d8cb700f2359c6a486e301f902f60058031308e02f42698844817b00c40059847069a0f5c1f0883901b6115c05e80771116010a06dd847069a1aac0df92d704661cbc05e800500ee010c14d85af087102f624c821703e501de88981a923690196200800306a20aea01dc1af01d500c600583ed07c218ec95d80aa801700c401a800b0bae0c949304031806a002c2ec85d70fea00cc2ce81bf00ca529c99f8be52af6126c2a684330d8e01dc070887107b6209c40c881d017a03cc04b835b0d56307c21880c904ca0524090820f29a20a240cd86af01c60e84066803100761a8c0da868d023900ee01d8005247a036c158821c817b4cfc438854d17ca529c05e884f02960e5cacc848f05721bd410a819b019a44640d9906e82974cfc4388974817b4cfca5397a10d6101de1f380658016019440f83f080cb00d42ce800b0bb21fd4070807703a61aac3a980250226052c05e83d1104e20741da8265050a09ec16888a50eb6187c001806502a219b43538401123e130c314845502f902f6ac2848308c2148203bc00b104e02f401a859d00ed02f607081bf006a167400585d90bae1fd4abc83f3258653d405e8827076902f62e486b70452052c00492d701ae09941ae86fd0922116ca3586c7059a0f4440e901d04ee1a1c05e94d10d5e12c42229443034a0b1a070c82f001500e6474886d0bc900c691c81b5223d002e01884b3001500c60058035006200e407981cd00da03820bdc39b072a3122070c46d0fa6169438a86ef2f56169ca424039907200c40ed819300720e5c0de901b0342435a01cc193006200d448086f10d6600e413785a68073002c0c986b30de22404018803527ba01b42d340319072002c0df80350b36529c0ed80310c1a07e2018c0350b3a1fd4005803106b61aac01294a703b60f9c72795c501e6331c25d809702ea16cc1ed803901c212640f981b50b5e23dc88d85f72239038637880f303b2078c19785af1a8a37441b78df68073002c01880f3198e076c0bd4031806a002ca5381d7037e07d4bd7800b27ba064c99f94a70c7e075c01a8839072e4b5c3fe81db0f921524664859d0e4e1fd439e874107b61cdc44b8521024214dc97d8e2500620014131829903c616bc01c85c11b9100e601c83dd060603840d9943108a244620f1c0430fde1fea0ebc00b006a529c37881930a660a34018811909ae07e20c9c3e70017))) (q (ReplayFast.packedGroup 6 0x134422881900ed01fe2ec823680ef00143cb87750a0208da026c82f130e0132032d2e10b1d017e3fa81aa807700d400283a306261e5c0c4853b0b361dd440c8035021a02f429d8005074606240e98017075e023c422403580761fcc01a8017000a1e5c40e847f102e00141d7805f064a038a02fc03b0fe600d400283a30f2e1aac40c811a807b31cc0f28c92807700141d78845002e00ec02689870fea08da01dc005075e2114377803b006a0e8c3cb834d2e1a1aac21b853b00ee046c0329582806b005c00283a3075e00ec3cb8241031214ec1e8901d07c20f942e4803d108a207440c811b030a02744488035053e03043e2403d84821adc01e81890b3a14ec01980050f2e0bec417853701be09bc02f809d030a18d408d81c700fe17544ca9819287101fe06d85e50f721b04376873b09724b64330405f8e4e172480e937d006a0a7c41a80be807b220cb8e803c80731b6497086d10d92136200bc6d10db200141d1803b0f2e017ca8c805b002e0c4c0e986db0db21b24244808b0072206428a40398db61b4436c804d29b6178200bc03b000a0ebc36c86d10d92017c04d94850072016c36d84890746568407380d7105e01ac03e807f2a320f8400b82f105e611f4131865d07f20a0200bc6d10db2016c36486db0912521403581c71022551412c801681af1b4436486d901361b6c1d183cd078e204406b40e78d921b4436c805b0db61224a42806b2a32026c0028797009a1304b168635256249842f040398076017ca42807d0da21b64364805b2a32568404d86db000a0e8c3cb81bf030a10dc0c4859b0912098c089811b00ca206436d86d107a20acca22865b0071017e00283a300be0ebc06986db01c7498411b40d38da21b6436488e280bf00141d180d300bd038666785631939035e339826281a71b4436480050f2e090440c8982817f08a416588630695017e00283a3075e017c0d5808b8db6498202fc6db0da21b64364800507460ebc01d8e25037e061413181010226043414c88450e4e0b5c1e883e10d6e60542e48229203a035c01a82cb117a23040458887026e017c812403b875a0012013c55d0a45002e3fa92bc800b002c002803b0c3e1b0c30e87710daa1b2c05f838506fe009c923834d2e1a01fc03e86ad0e920382013c03b0daa1dc400580bf06fe0e1436586d30d860014b5e881f07b22114af785a3004e084c0c085e2817f002c1d3803b0006100436a8771000a002c05f80d3078a0e1cb86927681a702fc01d86cb0daa1dc430e86c30c3e00140058b2d108a12141a6970d00fe5e9a05fc3a5001500ee05f9263007502fe01d83a70015005e00b846e807700ec93f8236809b01342f140a98fee5c3412a956c80770014005803b06b602a41d2953f07b61a7a054c00b000a00ec1ad83a50dfa03cc19a8c1f00da025c05483c5291604642e8881d25a102a6422800b000a00ec1ad83a501e60cd460f806d294e025c3fb8427105e261c2f1818107b622fcb1b865d03f100ee01d95f3001501de9af84890b3a178a01dc00500161fdc01d8845078a207403b9247069a01ecc2392c307e20de405485d701d206c423740a98fee0de41a6807b25860aec0744077874a522c08c80bd261500ee002800b0fee20bc069803b248e0d34b8686ef00f6611c96193a307e20dec1be80a9130e036c2cd859d13a202fc244403b80161fdc0028255117e1bc416f80d3105e025c137803b2c6e054ca4581190cb900ee00587f7000a095445f95bb098a109c5de82df04ca034c39383d700ee5c7408996450afa033c469897f01c6222c0d7845f122a00f409c91cd272216bc01d8b4c81c732dc01dc0e3007606bc0da87bf21c5038e3c287bf237206a488b407787ae002c1bd87f7000a095445f882f0de2036cadd84c5084e2ef416f80d3130e02a42cd859d13a2136c38992ed01ce151407180b300ed038e6338cb918a2038c61d8cb304020e6c8fe40e7aaca156a069c00b000a1fdc417837906ee0e941a6970d0dde261c03d80db0bc64b0c9d1859b13a25c8405fc71300ca4bb4ac1855a800b02fc3b8800500161b54b0440bf81a6001400587f701f24a24ad880fb267e529c0fa80fd26a20e041c194a3041e039c3af876705ee1b443cc9499017e1d84075884530561ac40dc865f08a903ae05f876107061b241c0875f2b62083c0fa80eb2ece06e431e845481fb0f9c07dc005001603e494480d30fee03ec9a8819507021d7c3b382f7286a510416440fb81f6034c00583a7108a0014a7d8773074e49f411b40fb81a6002c1d383e1000a03e494483e501f6190c07186a10b5e4ad207dccd10b5e32d207cc3db000a189a075c6b10d5e5ccc34540e781f20b92069c82f01a5038e6338cb7068a314206dc5e1265e1792069d7c70bca178c283800524f9033606687a10f4e335a066cc6d0f3631c205ec0a50b3a061a002c0cd000a1dc436a800b06fe1fdc1f380bc819b002c00287f707b602f6b338420816b0e7461540a98fee0f141be80bc800b02a405a80d307de002caf9800b07b62114002961d0a9a0274a1f85d925b50016a53800b07b6211440e80e307da195406d94a7001658dc5f28845267e4d1c1bf80a32552148c3c986b1041e5d9c00294a5036a06dc0669022800b028c42287e52b32529c107933f27ba03ec31f8871255e01b43f4832f0bb2) (q (ReplayFast.packedGroup 6 0x1004003804900ca2d04058965500ba49dc550846102d603dc0438219000217bc02580070c3a187c43d40018a56000400184011682001c3b186d30ede1b0c30f8621018a006420c803907aa065c02580ed1e7a157cb8b83730036042c24e8159012a5cb476b404b80725ab2024c0010006100493b8b4101ee01742308065000e02c40b58aa1010e086402485ef00223ffc4cd85471fde23cc79540118006100493b801100b9012600184011682019402e9277016259540038aa100224d9c29580010c2e3d1c5f693b10b263cac2a38ffe8073001c00b83d4805f001c01d805900ae01543b1876f0c3a187cb3f802f0a622b9456c8add15c219acb71986a8033001c5fe400d8daa1b0c1478003080218740254007800e002602e816f0032183c9ee4007800e000c01f87710c3a188c02e8039001a017c3ef800900aa012402b8059001e00d403b843f00c60c8ca88985104ca4bf4acd8ebc80c7001c01c800d00be01743ef800900ae01dc02c843f000600fc0248055001e00d442a887900c601b4044406380b2015c02a87710c3a187c38681c72dba298c5388a7301222d447de8fd102063c32004c00d00be1dc401c80630646187431195110011018e02e80b102d6003400c850904320034729805d0fbe017cb22803500c501de03b822d04423dfa03bcfbd043e3e4a006c03900ba001c00184010d961b543b886c30c3e18841ac92771682118407b805f00ee4b54191816b03be01e42ba812f1b82024c03f8087045e0adc006819f30d62e7a006c003080249dc5a080f700ba00e43b8805f00ee4b540b584610d860d6419181df000e01e403f8087043204bc04985750c3e18846e0800d087e00fc000935d2c7a00d203fc0070d961b5430e861f280626f44e9899d1382264c3bf883f2b5a271a03cc0030802004493b407780be000c2008b4100ba001c36586d30ed2187430f86230c421d6c3ef845901625a9c03b81fb048659142ba800f006a0dcc6e08fb31e7a3c847c480b71ead01de0018401168202c402e816b24ee03dc01c86c30ec61b543b4828f01b1018e00780030c3e18842ba83731b823fbcb47885a80730f9441f8038809b1ea4294403980ba1f8c058800308022d04028803900ca00642308063092a15d403f804c80a31874311828500ed0136003805d0fbe20b4045839f034e132430f86211b82158400184010c3a0144026807880a3000c200861d00a22af44dd404d80ba187c3108dc10fbe10fc3f180072c7a000401a804c81170e7c30e861f2cca17847ff407f800610045a084e30d964d9c457820680f33d5cc2b9717180a1e942b64077863a07ea032c05d0006100452f405f8fc60172026c003007e4d72025cf4930ae6124615403980723d9c1118f68801b01440258ede800f210402e800702de4f7400c40078006100436986c30922001c05880412caa0b0c058800700ba010457c96291822003c50982652caa015c00187710c3e18846e087e30fbe00d4191843f018e00341b982a711823b7c7c480c31f3d01061ea8942800f000c003805d016201044d996288083017442085750ec61da49b38041034621744148013104611ba020c05d108215d49b38872807b16f42df8ac080733d9c7ca400b905e002a00ecc8f007a3182005c01d0016005c002879700721fdc1779735070a56ec36886db24fe016c2f085e325620d9a01cc839003a216427f927d035500760028797003a1fdc177800b00824b8401c889b0b36518c241826f009a491c07a82db049d0136005801d0072043404b80050f2e01043fb82ef25c2518c241826f02be4ac444d80172972062c02692ab08121fa410481dc809b0014005801d0072226c3cb8041002e057ca5c818b107204343fb82ef25c2518c241826f0b3602f4add85b307e20df406786ef0c8210249a586ff0cee013447a85af0166244c6b8404d996e30a465c8cbb073a5fca020c039021a02f43fb95bb000a0bbc00b87970bca1c5453380a900ee0b4a01cc017000a0fa4153844304720bbc1eb804125ca58dcb8681f7024618dc16e401d8016025c00b80050f2e14ec0c481850066074c2cd802505e61f4429187c702e20192005c82f002e02ac00e83eb002e001441c801d05be0b5c01c805f009a043413587390e8601e419193f928260b64b1b800a80f3389417882ef04c6002a02fc7f700bd00e61ec801d802e02ac002801700f201fc97280a30f2e01341f88311007252e44178169126255bc0869541255251c421d808b04de0b7400e80ff2639022e00280172ade4b94a5c83c1105e1e5c41c87410616079c045815f09e60234047c5af141d023665b8b090cd62c32045c5e504e61ee203fc04d021a14ec05e818901a6023a03cc04d021a14ec06580cf0461007600282ef002e027c04e950300f2175400e4077a5c207441b385e4809b005c143403b80e201bc3a84035806a3d3c0a78f10806b05340ac8f18802f00141f08035002e00ec2a3957d180d00d600b8019002e013401a83f300fe01dc046407f935a177c9b3800308021dbc446407788c2018a026c035000a0ebc03f8844806b005c41780350bc600141d6800308022a9201dd63d075a000c20087710d86188c0e38a972e4e4e3201ac279002f0f9c00b400b8016601200bc0170fea1fcc00283a3075e06aa00bc03b000a00d41898017075e) (ReplayFast.packedGroup 6 0x9401185cb030e06820c7ca0f031e06820d4d6072e25069e4c5808f811e010a0d1c06d00d601bc0388be906350666421834303324fbc0d1928c807b00f402141a58f7202720d1c843105e262c0058a67058617920ccc1990343262c2d6819fa4fe27d20cdc98b0b5a27d20ccc839141d02be1e480ae832f173418240b38bb627b2057c0af0a9602ca0cac83b10862d1a0c9c05300b2064625f89ec821f043c922418fa51a4fba0c5c83f16e5062638283388233046422e818482fb1bd41b2416f8f365774b27416da56a33420b4cca9195619ec65341658dfa094c03c415b8dea5bc20acd5d1289e1d620a9c2ed0f4e131a0a8c0052519049e114822d0e59049641d8124806b0e2c5bc8b65006a2d7a092d263104e57cc41b80170469010e63381530b6605445b68043196e001400b812519760794c038c7912f61fdc17794b9126e30ecc0483bf196653cc2f085e508e61c6c03f81511852056c1608cb929761f74658412596da054c0218005196e319c0a889f9024a31e41e2948f297203e46148c3b0f6613f46594125808604945b68153000a1e5c6338cb70f4205443718779072a1ffc2d6896f12da3294497892d0bae14044e6984f196104964138cb8808720b441b8cb918ce054c2d9815116da32ec38187a7101a25dc9368851094231440928c7900860e54a6c812727be30a44db8cb0824b20dc6338cbb0f4e14e43fa8b6d1972054438181530b6620344bb8851094231444bd8939126e22ec37189f929720e8c32981251876180407683bf0f5e32ccbc695a5185232c412a824c82a7054c11f4157a51a28c424b4153abe620dc65b882702ae32ea0a8c151197620bc65a4151996a20fc0a98cb5196e05440abc72518f105465b681511ac2001441c815882a332c46338151196e2db43fc815718764cc44bd89372b8e32cc11b8713013d055e5b68157073605a20abccb70ef64f7c4b688c5297231441a282e9077a0c1a0a9ccb516da30a40a98c7902ca32dc41c8cb9073a1de408d896d118a055c658815b1876319c0238169a97231420adcc2916da0e743bc815b0235055e6148b6d107232e41ce8cb70ef2046c4b3925902d2055c61d416998522db441c8cb9073a32dc3bc811b12de24dc0a98c790dda02f438b825b0786131416b9409056a4c8428681ff0cce258c6594165907e32d2092c3a305de04920adc96724b2055e9988c6682a730a45b6839102ae054c658815b12ce4a44c068c6682b74f7c65c415382b616cc0a98b6d18520e441b1880718ce010ca6c88db12fa1d149f98cb282b7055c11f4159a51a08da0abc83702a71c9465b4151907232e20a7c75709b9053614686b312020c820a5c2af211d052610f94f6828f1c6c9948079264a0f0209cc1cb0392021a09bd153246a0ccc904412d872a0e4c5ae4129873204b2091c05527f5025604a814682434dac4aa85b328bd04763d8878909fe01da084d42b02121832085c2f10215046e37587fe822f095c47e4113a8260c8a085c1eb0645040e3d38b62820303c4a0d40ff8b8a3242056c1771905000600080ac8017000400540fd8002128a07dc00102ad03e600083b881e7000424640ed80020c52075c001268503a6000891c80b7000402d40e7800214da071c00125f5037e000861081b70004adf40d980020a2206bc00104ed034e0008982819f00043ae40cb800222a2063c0012a9d031600086ba8187000426a40c18002300a05fc001264d02f60008a78816f000471240b380025f2a058c0012b7102a60008a2c814700044e8409f8002589204ec0010875026e0009738812b0004ade4093800256ea048c00125a50236000928e811700044af408980024b9a03fc001261501e600086dc80ef00043ba4065999e243c646406398ea0794631405f88e65dda025c39d009501769888b6680a32da42e18b6a80970e54612404998ca0efc61c40418f361e9464f403b89be150201cc6fd0c9900d6388836c806311044b4402f84aa048a004c2e90011006e05d811680330e9414e40118e3a082a007d41f08790036177868280130efc47340078dea19e2001c7010409000600480070006100430e861f0c460194000806f00ae016401d800d30d63d8c5868b1b2d2a07dcb5e835e801b0004003861d0c3e003400789bd139619ac4e0400f8002015c003803b00061004032800d0c3e18740468b41018e0154007802f00b206bc0dd8017006100360008055001e001c01d805900ae000c2008f2b1fde05345a080c706e50006001840124ee2d0407b805d08c2019400386d30d86187c310800100223d8c22580b102d62a84b2a80870a5600640209679083203b47ab83f508062394478842530d608bc33a800c80330174001840124ee11845a080f7016205ac0438219000e019400096551e5a4d9c55080111ec6112c01f86d30c3a1b0c30f862100a200acb4a840711da249434480192cf22fbc4dd84190b2603b47af8f5730d6151c1fa8569001e00d4a2e40198006100400080111ec602c45a080512d2a001c02e927700ca2a84015965526ce0064369861d0d86187c31085ab1cc21064076801b1c51006600080111ec6000c2008b4124ee017403280070da61b0c30f8621018a0064058841915425954076852b00823d5cb8b801b9eae019400387630ede005c3ce855f093a5ac400d40018006)))) (q (q (ReplayFast.packedGroup 6 0x2de42dc85bd24d22da2022c04302322de42df8044807701fc08c803a80ff01fc5ae83ab04b60f0c1679287104a01d203fc02f16c220dcc158b7516de2d8c4ad806190722dca022c5b901522d9a01dc837046900be0178b5d07661bec08c8b79107220dc5b98b75046a60aca5c825516de0b54a78402f90761e5c08c8b79008620e441b8b7316ea1c0c372879b16c608d4a5c8b5f05aa4cc4160824712f652ec0ce88b7117624e45b78667054a0624379863d2a7a09c2015c2552e6a1e5c94f804507d258bc07a823d0056226c2c09454801300bc02180090b524a345b5402fa8fe00240178b6f27be0e24946807f16e204543bf811916f20184b8d803b0496100420b857b125660f203fc11916f221045ba80612e36534c028402f908204645bc8b75005e2dc4338942328422da43548b66805f2dd4004928d001200bca108b66805f2dac08c8b790f361de438186e3256e25ec4bc93f9127224b433386930d2a04e4bcf400980122dcc017807f2bda040a08ac84116e9040ea1181192842179a03fc11916f21c0c37185b300861e4c03f8b750ef21e6cc03897b12f216a449c892d082a1bdc1fb8b6b28e214fc2f2407f808604645bc87030dc601fc0818b690bca34743a5897a820715d4a15407f9166010a004c00916d6210c037c5a90085002601785b302322de43478b710f464dac0048979125a29145ba87790236066c5ae4009805e1a3c5b885b302322de49b58979118e01bc5b081a30e2e2d7c5b18009107e2dd2037c389005e1a3c5b8806f0da21c5c5af807f072660d45ae407f8da204645bc8b65115a4d041c28b630302227c333808e80df1e5c1c4802f08da1fd403f8b5d07262d94456806f0e9a01da03fc11900fe1a7411a402f8b6604645b7810316e6045402185a927be2dac93f883f03421c4c0518235026e102401741a3871e0e645b2809f16b906865ba8b6f0dce1dfc08c8b7916e21e8c9b5897b12f224bc496887b288e1f04b50862b0ac20bfc2008b610f2e51c208acb6f28fe040e2d9877f02322de49ef838900c22dd438186190fd61e240818b61071e2d945b187a705d220344bd8979126e4e7427b811500522dac2d4812d9082010a08ac7f728f601dc5af87af2b4a2dc2014d27f030600a400a41038b6604645bc8703022a25ec081880c822b16cc9ef838900c22dd41ab8841127224bc2d993df071201845ba87890dce010c2d48b6b0fea140493f817516c6068408a832300ee077c3d796a10cd22dc208ac11916f222b4096811501622d7a0d0c04302322d9c2f2859910120472030c11916f21b9c3cd8061300e2d840cfc797052d04664138b77105e20b44188b7316ea010c2d48b6b0a024a342eb8db516d227344584015802a04620cdc0150be504e600a8138833300542744117802a045a0a0c0150281009e00a80268073005401c40f9802a03e20cbc015099d065600a83008063005401840a1802a02820c9c0151041064600a82d2831f0054279418d802a1f420c2c0150d7d05de00a87e88197005406540c5802a03120a5c015054504de00a8208801b00540064007802a001a092c015049d048e00a8676821f005433740b3802a192a057c0150c91023e00a8646810f00542754071802a18c2037c0150c0101b600a85fc80d700542e84059802a16c202bc01505c1015600a859680a700542b7403d802a15aa01bc0150ab900ae00a92de804b005401b4023802a021a00fc0150389005e00a8469259205942168116802b008c413801513e2007c0298059033e005c0c8401f804620ec0cc802b1696010c00f8024805706644c5802b007a010c2d58af5002e4a3201ec0230ff20652015c5c7004620ec012c017002a067c036805900ae0154038804309960094922858f0fc61f7c3e5841f026e198c5474025802e067c02c805300aa132c087814a8047005c0c7401f8bd2014c02c819f002e12fc00a803d15d616ec5694017803e209c00b819f04dd007e4c5808f002f005c2d9819f00da01ac012802300de01c40c293ef032e173c4f68a11003e283c4c58199140a00544f88d1912ee214425089e30f2e1b8c3d287050746210450382ad073a276c6b0829713f9007e00b93ef004a008c0c2819f0346007a00bc06d00d601bc03880171422173c0cd8827141d005e2d98015033e066402c8053140a27c438187a5002e27b4406897b125e5854b90886f2842100450089fd0af61dfc41d8a0e802f0054403849524fe179a00ac05900aa005400b8557024a068200bc571002b0b0c0cf8199131601b40358059004a008c029806f00e20054b99842911f6005c0c68a05140e28044fa89eb0ce205dc21780b30325005e036806b00de0664038801511f610a4b9983430a5602bc0cf819900ae0094011805300aa28140218a071402061c4ef89e70ce20804905919d228642c48b584cb2dbd00560cc806d00d6016402b806f00e221140158a0714220c9c4f589e7002e0edc1e1964f13be25ec49b9809002a280200bc199002e2114503806d00de01ac0388a11064e27ac4f3802b131601640128123140219c444f89df2d7250fc00284e48247066402c805700de01c400ac01530561ac2015c1991409005e0cc898b002e048c0158a04833f067c41d81a6833f069c37c833d1316010c0128023030a16ac0cf41a7834e181c0c741a1941e) (q (ReplayFast.packedGroup 6 0xc8c07381e9014a014c0c340e9865631aa071c0b7107616b466a40b78b56010a057c043015716bc00440678b5a002202bc0050011002eb1b81be8007210c02183ef107e210c00582df07ca000c3a3873f0e720f641f582e300ce0a54074816b0a2602ac02b810d016e040c08980af2c6e038a089c16b25861f343998112829b053471585b51c3d05362dd85b71c8504e69fc84150dea4d2c24884632b0903263709807062e19eca39897b0802158449c888d0e5601ec26480c8826f0e24c2a81010eee04e43728136821314043fa874d0dea042209ccbcb0726306a09bc79b033e601a092c6e911a10346b1d80d0804f1e5c2ff86fd0f2e520c0928257022e04bc01341258dfa520c147829303e202e405d8037024904d69f98072825b1ebc045c029011504a623681970b1250aa07ec46927f20f7c36b80fd0e3601ca091c8310085034633295c30cbd02360688715011903a639f80e8820304041f140e38a76038a081c793020504863be83d2808b014c022411b88d6339a028c7f700a1046608b8122818f248415440c5807a031202dc0c700b504562c385890045041e6378c47071e317a081c413032a5fd200ad48b2512530400a410182020e541c88d20820333fc1ce8e0c81eb10549a586f52c62021a00bc6fd002d037e0bd8008818302142b98124815b220465440a9815a32b2049c03d2f3901fe3f9890a80f3118c271802280e71bd43c984152c624fe4234849126be106407b929b08c60c6c01686af0b125e6c098852080e301cc4a5822480df199c33d93f91815018638f80be80bf1b84148405d81be11ec11840518a0a0bdc03b404788d2030a022c18300e100ee62481e5188d00d61c6943c805f0014391402184ae11d403c4011873a046a004c02f16ee00244b3925902322de403080510cce01142b0804716e204645bc803b16e600bc5bb803516ba00244b3929112da24b446287eb13121c745b187a72bd62d94a5c8b610f020e64174875916ea0044bca802116de19f433f81e1055604a418681070d0a162406a84a680a301142b0804716e204645bc803b16e600bc5bb803516ba00244b3929112da24b44b78939125e08945af8b630f4e57ac3098b6516ea52e45b0898d00bd01160238b7102322de401d8b730e0600bc5bb803516ba00244b78939125e014402e86670d2208945b78b5f131a2d84a5c804480bb00bc5bb811916f200244b3925900c2011c5b88051006a2d740178b770012259c948896d118a04645bc8b632bd62d94a5c8b6105d2017419f812900bf00845b7405d808e2dc402887af0f121f9a028c02f16ee04645bc803b16e600244b3925916ea601c2d9805f16d20144ae6805c80bf04645bc803b16e600bc5bb800912ce49645ba964f076e601c2d9879b008e2dc4381803516ba1bac4b6892d118e25bc49c87b700be2d7c5b182350332096c5b096d905d261141a281ff0cce0ceca7781352a565c6a02fc04716e21edc2d9802f16ee04645bc803b16e600d45ae800912de24e4112866729de2d9cb8d85bf2c0a099c021404782322de401d8b73005e2ddc004896724b225b4995804716ea1de449a8b62808f017c0238579005e04645bc8b770012259c92c936b0b72010c2df926916cd011e02f87b102322de40178b7700762dcc004896724b24cac1db936b0b6600d45ae896f126e24bc4b687eb008e2d943fb819916c21e043f08b6f0f0e2d8ca6184f70aaa15643aa84170182058c2f59792808b01145b2405f82322de40178b770012259c92c936b16d216f4096404782322de40178b7700762dcc381803516ba01164518b62807704645bc804516be00bc5bb800912ce496401d4045806a2d740178b770012259c948811916f201145b88b632bd62d9402f896d118a0b5ca5c850d16c22dbc41f8399008e2dd202fc02f16ee017c5b584ef00dd017e5b1802f16ee04645bc805f006a01145b88b5d0012259c94892590f4e57ac4068b650e1e096c5b3873d03f9017e0228b71005e2ddc004896724b204645bc85b300be2d9c38785bf008620f45ba879b260e0edc11a84c5020225a202fc11916f2070c2738b690b7a010a022c11916f21c243d18717005e2ddc004896724b225bc49b82d71086010c9b585bf265616cc2dc8b67076e11cc022805f0242105c333864f264207fc10d404582322de40178b770012259c92c884300864dac2dc85bf16ce11cc3fa883f01ce096c11a4035805e2ddc004896724b204645bc8b63006a4cc45af4035805e2ddc5b1811916f200244b3925900fe2d941dd956916e61bc411a803504a220f4022407f8fee00bc5bb800912ce496408c8b79074a2d8c9988b5f00eb0f0ca5c82cf00ea024c0a64035806a010c0178b770012259c92c811916f22d8c3d3893d28fd01865af803ba6622d8a01ac03516ea00bc5bb811916f200244b3925916c64cdc0c54035805e2ddc08c8b790012259c92c87bb0f360c7c4068b670dfe02fc11a402f82322de441d8043006a2d9c2df803b16be00bc5b0883716ea1e6c03f8b5d015201845b240a98716080a03fc3b102322de441d8043006a2d9c41b8b75063e25ec49c93c110721e345b9834716dd00d601a8d0516b900d60178b6100c22d941758119007601fc01a406182322de401d8b5f005e2d8441b982b16ea2dbc5b183a900c101fe41d80430232) (ReplayFast.packedGroup 6 0x10c94680ab016d02be05780430156030a057c0af023504864208120815f210c64680090186201c05781218b5a0032057c0c3108202ba08dc8311925034e38c80d282230094097818c81f302ec01140e18f26105409f814b0a3d034e417882d00af20c407c87b32a12015c07c87b3008220c4021811118d6020463f877905da046cb0680e1139a49fc65f81750dce056462b87970012034c1ca86fd09a230b208dc0811062046602185a91951044641880af008220c402180c3016e583406481110227273402c40b7816e002207ec77d0f4257041fb8058816f02dc05040f99062044cb0680fd0011015e07c8056822720c402180ab00820204064808d0186132c088856300b20c3c4e680a08083010466740e59062010c07280ab01690396055882f0ece041c1e287b30f5a044c390825b2f7652e41f282b503fe020405980e5011a01f4bc494573089044e3d987ad010202cc046806309fa02f2083c3c529cd00be0a68e5d096a392200ec02f0039040e0179400815300bc0544101805e05b207fc02f0aa103f6017823681f700bc43540f1805e143a074c02f0201039e01792b481cb00bc07240e3805e51a206fc02f2949037601793fc81a300bc50640cd805e2822064c02f1941030e0178c90817b00bc62140b5805e31ba059c02f19a902860178cac813f00bc66c408f805e320a046c02f199502060178cd080fb00bc62d4063805e30c202cc02f198500c602c95b100620e1c23b847900b70bdc012404b805e1c2a024c02f2e6100ee23487f70f261bd403980c3028d009e3c98026805f20ec017402b81125d0c03b402787be28dc068401d995a03fc66c400d801a32bc6388041004e11b463880410ef21b8c00e8c8505da49fc0848175198a002401583950b15007600e94b9188900ae33d87790dc60bb41ca8371106602041248401099251d4619402798ba00242d784a1008625b4af6892d2b82331200ec707019a1b8c02082ef0746002402a85af0302010cadb95ed0a02331404e81a50cf61f644a282250e5a30cc15f86fd013e046432c811a801b0034066804118ca079463b87030ef21b8c013804925fe4c1c1c48979125a0074627819f0012329c1ce819b184d009e02087790e4e52e4627801d2bca25b4462892d024261140ef83df02d100761cd8008801b1c0c06680410ef21b8c3fc8727001a0edc00e928d021216cc013880d011a1f0c4bd8389067e24e40a288450c164cca00ec009076e1c0c3bc86e30a0249fc236928d021200a40c185b329ce25ac06480b4801b1c0c06680410ef21b8c97f9307071225dc428801d00aa00240c181810b5e0e6c02195b724ea00ac084800c80571404381819f189a312c23685c701910036280805b18a600ac04f800d034a07ac047401d80821de401d8027003a05ba013c7270cf603a40f28c7a803b15840668703260e25ec49c86e300821de497f8389069205142fb82bf008656dc93a8063003a171c025802701bd012e3fc872702c2012c09b82a080770334381930712f224b446286e300821de497f803b0cce05bc2b0942a8077010401d804b001100ee3bc87f9299200ec08383450eb20ba42b08308808b07b4312875f2b5101060208cb700fa02ac66a4041808220ec66a4041801201042d68caa808301043bf95ed19810106004883119ae1c0c050804507120e940718c2f008232aa022c0a1001220c466b8c6d008a52e462094cd073a16b46178cab2912028e94683d90c06009a022c8310142033463680090dc6335c3818c5901c60e6c65594cd12d601541db85b32c6e037402240a1801220c466b8c81072a4d3c6364041ab6e4a34af680410b660494660408f8cb205da046c96b10d501b6012806d07fd020637181a880e3027c45a80ca80df2114017d5f30f2220dc0218009000a0024017928d0b5631da017c009005e01f40f2928d0a4d00be413802f00fa1fc437c808124c6341441d883907a20f94a0a8389016e302c5c98c1927f20f7c07e806f0476077cb1d8895027201c436782b516bd020637c8837107650540048005251a32ba017c081104e20ecaf9802f1c062f3c2d58e08805f57cc41b8791107620e4707802f1bfa5dbc0028bce805f20ec03e879f2be61e446cb88371c12158c31781e11a0600bc5e74081904e20e466986f900fa20dc41d8d05282a0204042c0430b560022040c009000a4a346898da31a3e0bac2fc824907165ff203ec009106e01f43c88c5880fb20dc41d8cb7010216ac03e4081906e20ec17d815080fb20dc655405d827201e49a5405b98560e742e940538fee502407880bd01190066421801907da106c2214019908620bc00c80530321006641782ef00b60e14972801900a61fdca5c93a30e6e1d0439e884307ae039c1918bbd278e501c2ab84a50166178a02dc74704aa0bbc00c86c904be016c042818f00fa020402e4085810a118c22d938d0f9d020600c802306a604bc221405d8f2e097c13080530141016e00c818f003201f409d956e80330d5404082ef08860c8c095873d0e6e1fdc02d87410e8e006405181f7271a023c130805c8147075405195e880a70bbc02992d502e20ca411c818e80a705ac029818e814b1b6c130825f0309014e177816b107e1e5c3fb80530db6098412f80a5025e14640c240a588c203ecaaf405385de0e1408687f706a6))) (q (ReplayFast.packedGroup 6 0xbd402d40058fee0012007c0fb0055001e1d180188003000403380808003001c6548009003620c41b1937924ea02040078ccf0ef2334c0328977000200a44288cbf00224f7c61683890736539c0518c568037003c4188848801f2104003c04301560202002c3a500e90006002800107be07b40a5860c8003001401b803f07be4fe411d84150002070429085830b0a235c043800e80034fe401f80370002001c236802f07be08ec0fa802d000a1054290846500365db400488b50bbe1f5a00dc1f5091621c400488b50481001e09c8001800e5084234803707be4fe411d801b00e61c6c000401b807e001c4e6942108d200141ef93f904761bd43c981ed0036020c357871b017e002400f80d90042035c0a0957b1331007e3b5876d004d006e1ef81ed28424fe411d84150dea1cc403c814101725f0a003c005007e0f7c9fc823b082a1bd43c98411026a006c2c481550f2a1dac00f8095000d007e03d801e8037008c03c80bb2f85001e1ef81ed0b121e540a081730a0a140c05c83ef07ce015a002c3df27f208ec0028007026a006c08a80e0800f00149fc83df0476001c357871b284211a401b8039000301fc0004039800a4fe41ef823b000e006c011816b01c1009e953806e800f00149fc8463283d00169fc8027000a1194070400587be009c0f693f9047610543c980050296147c0b580f9000d00169fc83df047600e4357802703da00fc4e68037082a1e4c017804d00a200f402786510266032c1f980f10012024c0798005050a3f3a026d3f907be08ec35787b300dd009e01f8039006e0f7c9fc823b009a0174357806f0f661c64013405d87be4fe411d803702cd01361ef93f9047600dc01c803f02ce0f7c9fc823b082a1abc026814f02d61b7a026c3df27f208ec0fa802d082a009c007813d09e24a6a01cc03f025200e4366802f105639a201cc129009a00e408c808080a3043404480510fe600242ee80ad1e89013e1ef81ed082a064c3d58092809b00dc02680df001101360948081009a019c687404d806e04a4040804d00ce367a026c0810dd60f7c09481df009a047c040878124d625b4462830d05d2377a026c0810f024fcc01f93f90cce013c49989771056013472c936b1ca10136040805d1c7a013471c405d8c364c4474b404f8f02580201bc3df03de4fe411d84150dea013c30685210ed6141401b8465007a4d2c24880f70132045401188d70b0a4b241f9404f87be07bc9fc823b0f2604bc098803d01ea017201fc3df27f208ec20a86f50f2600fc3fb804f05de35840f7815f023a01cc35788d7119622742319527014a05dc18e8093012e0e12027c03f0fee508c27f84150f26013c3d896f90252047404d84bd00a2591417a857f018a12dc40e85e2809f00fc27f83df27f208ec20a8793009e149403087670f6e1abc04186df258609541d2838480c3105427f8793009e1494b2287f727f250dc02880770bf6020c17a815b0ca20312027c7f7284613fc1ef93f90476105437a87930ae615dc46b80230f6e014403b82f500d651b408780c52c4e02ec38d95812bf6219c1bb80a6807f013ca11806f009e4fe41ef8793082a00fca3188d70f6e1fcc030404f882a1e4c2ba9462807f13fc20a83df007e013c3d880ed2df1013e02784ff07be4fe411d86af02860302027c03f07be13fc3db80ed0c1900fe6b09423082a1bd43f980e9007e202c037403fa8461fcc1ef929700de14ac1ef93f9047610543dd85752df210440988319063a008c7d68fc31f963e0c06a803f02ba1124027814880c313fc20a87930c1a033ca3140038006002202bc11702fd00ae009809e802f07fc0248605015d004e0098831010a4a340504013816a20c40218069127220bc0408057017a1c1c40f809d01a620b42ec85db0166028406480130f42158c3f684f9002e0164370867b081a1cb417382ed0202041c0474017905e020423487190f6601a449c8057017a1fcc37a93f90cce08940318061002e059401085051ac21e4c0a0802b07bd027605a8069126e20bc0408057017a0234c0480c280d3048c2f48069011e039405480090117140404e928d01160012054c0ff001101a6034836311b2015c05e8009015224fc05a4069905a02cc4b0882f01025fac06480ef0225015e418808501421c84417882d078e01a402b40c3905a02ca020c0c3013e03243d281030fd6033406880af0e0a1c9c06382fb0f2e046c020890f12f625e44978939121a24b406d93f900b21864370877b0cf60c5ca39984f100a0d242b3856509ee049c26683732e0a4e74196853c81b7030c393811b00820324057809f0206243c4bd8977123625e44968939125e031c3cb82fb016e1e943f580cd01a21c14333812100b25dcc30c86e10ef60c5ca39984f100a0d242b3856509ee1dac3b285010a06049c26683732e0a4e7406d85e72b860cb48a84121801257b46b080a100c60bf411280e28237210405b40c7816e030c04f8103015e210406341058cce4fe402c40c780fa03243d287eb01a21c9c020877d121e25ec4bc892f126e24e44968d9b011a024402c86e10cf60c5ca3980c70692051431684490ace13ec26682230209024603e877d0f264fe41ef86f5082a58c40cd83f70cce1a4c44a80632dd228dc3b587650122089410680bc818702dc0908008801b210400640b78bca) (q (ReplayFast.packedGroup 5 0x2ac000c009000601f401580b50f4e00040078023011e0eec984897724da210402185ab006a38ec0504003805602d43d38001001e008c04783bb261225dc936884100860d5c004980d0b56018c05083ad02161bf4946927f0b6605d40198153022202f405c94b6800300140018363016a00ac005807d01c600040038059005a4fe42cf808c800f0014005807d00020d8c07180b5000e25e4496897b126e008c059801f00061decae3808d0042057c00c80c90036199c9c28042801702d4002800712f224b446380230166007c001802b05d21df41a298450cce4fe400d8059008619ac304808d01920084013801903fe00f419b8039077e02f2003c01f00561e9c99880bd04b6011c01780af256e0282002c7f7016a004c015800500162104059800700fa0044ab49331300e0edc05e85b3003a02c40ab806312b60162008c07d068a1df401587a712f625e449c892d2f06570407e808d00b213fc0484007801621040598363005602d43d382ef01c60e8c00383bf2fae017c02c400b816a0014005807d002a005c01580dd266e25e4496897b125e1fdc215802500b25704059811d05ea004401480630fc22634bd8808c805309841d280b92a61009605a802b0dea00ec20a879327f2011c09f8667017a5f7c44f808c802f00ac06e8043266e25e4496897b11fe02843818013015e178c23384cb093e105c0bc80b32b820414c22401580260324020802b016a001406e933712f2002c03e87eb0f4e028427c82ab00b21bd44bd89370e061fdc023801704aa4b2404680490d324fe2005c02b016a001406e933712f624dc3fb836300260bbca5c80e3002e095437e8d6100b2569404694f3259202da002c6bd00561c0c05a87a700262034002800b016a0e8c03e82e9074a018c1c480090a02042404580590eae1012002c02b0e0602d43d3880d12f6001400a8017005251ea00ac013001756dc01b40058fee1bf412a802b0e0602d43d3880d12f624dc01881810306001401f92c900e211b40098015001601b4020400b8dfa095401580b5000a02f41df818100e2002c1ec914503da0164a78812d0165005637e892f0802102400a802507b2520c8a2807d03be07b402c86e10d4900fe05e86fd016a00ac04695293012569444f80b300b2199c0be804508160092018c03100a9005e01580b5017a0efc02189391176004c03180e70dca08944a381890096199c00b403187a200c201bd2750081001e39380368003001c000403d80a60002001c003000100e62628000805f03ac000402d8a1a0002013d3c70001008e41f800080431c4c000401f8dde000200dc843000100663a480008023) (ReplayFast.packedGroup 0 0x31062001c0008003001a0012003c0670001001600d80038086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41662 : (runProg 6 (evenMask 217) (s41662,get4 s41662 0) p41662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h91 h96 h102 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3197 128),Z6704,(R u1 Z4 1)⟩,⟨Z935,(R (R Z4104 u15 15) u79 79),Z7586,Z935⟩,⟨Z1712,(R Z4888 u78 78),Z1712,Z1712⟩,⟨Z2485,Z5564,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z171 68),Z3420,Z6902,(R u68 Z171 68)⟩,⟨Z1116,Z4311,Z1116,Z1116⟩,⟨(R u102 Z1962 102),(R (R Z4976 u15 15) u79 79),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2680,Z5851,Z2680,Z2680⟩⟩,⟨⟨Z387,Z3689,Z7093,Z387⟩,⟨Z1300,Z4646,Z1300,Z1300⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5113,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2807 53),Z6138,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z644,Z3950,Z7385,Z644⟩,⟨Z1496,(R Z4754 u78 78),Z1496,Z1496⟩,⟨(R u106 Z2279 106),Z5311,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2953 57),Z6410,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3263,Z6742,(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z4162,Z7658,(R u4 Z980 4)⟩,⟨Z1787,(R (R Z4905 u15 15) u79 79),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5722,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3491,Z6940,(R u65 Z214 65)⟩,⟨Z1146,Z4388,Z1146,Z1146⟩,⟨Z2001,(R (R Z5027 u15 15) u79 79),Z2001,Z2001⟩,⟨Z2705,Z5872,Z2705,Z2705⟩⟩,⟨⟨Z452,Z3749,Z7149,Z452⟩,⟨Z1335,Z4681,Z1335,Z1335⟩,⟨(R (R u106 Z2184 106) u110 110),Z5188,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u117 Z2847 117),Z6206,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u46 Z661 46),(R Z3996 u78 78),Z7424,(R u46 Z661 46)⟩,⟨(R Z1524 u32 32),(R Z4780 u78 78),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R Z2344 u110 110),Z5395,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3003 57),Z6470,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 (R u96 Z3309 96) 128),Z6788,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z4224,Z7782,(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),(R (R Z4934 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,Z5790,Z2610,Z2610⟩⟩,⟨⟨Z291,Z3547,Z7003,Z291⟩,⟨Z1186,Z4520,Z1186,Z1186⟩,⟨Z2026,(R (R Z5044 u15 15) u79 79),Z2026,Z2026⟩,⟨(R u117 Z2737 117),Z6010,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3826,Z7221,(R (R Z540 u79 79) u91 91)⟩,⟨Z1396,Z4707,Z1396,Z1396⟩,⟨Z2217,(R Z5216 u91 91),Z2217,Z2217⟩,⟨(R u128 Z2902 128),Z6274,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4032 u78 78),Z7455,(R (R Z781 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z4812 u78 78) u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2412,Z5413,Z2412,Z2412⟩,⟨(R Z3073 u64 64),Z6538,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3372,Z6829,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z4252,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2662,Z5824,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z346 4),Z3613,Z7070,(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),Z4604,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u102 Z2059 102),Z5065,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u53 Z2754 53),Z6078,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3862,Z7301,(R u68 Z577 68)⟩,⟨(R Z1444 u91 91),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2242,Z5289,Z2242,Z2242⟩,⟨(R u121 Z2935 121),Z6340,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z882,(R (R Z4058 u15 15) u79 79),Z7503,Z882⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z4868 u78 78),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2450 u79 79),(R Z5486 u91 91),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 Z3096 128),Z6606,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3230,Z6719,(R u1 Z9 1)⟩,⟨Z942,(R (R Z4113 u15 15) u79 79),Z7620,Z942⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z4892 u78 78),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2489,Z5571,Z2489,Z2489⟩⟩,⟨⟨Z175,Z3427,Z6907,Z175⟩,⟨Z1121,(R Z4338 u91 91),Z1121,Z1121⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5005 u15 15) u79 79),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2689,Z5856,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z398 1),Z3696,Z7116,(R u1 Z398 1)⟩,⟨Z1311,Z4652,Z1311,Z1311⟩,⟨(R u121 Z2123 121),Z5158,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2817 53),Z6158,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z3975 u15 15) u78 78) u79 79),Z7400,(R (R Z648 u78 78) u79 79)⟩,⟨Z1500,(R Z4762 u78 78),Z1500,Z1500⟩,⟨(R u106 Z2284 106),(R Z5325 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6422,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3295 128),Z6764,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),Z4175,Z7679,(R u4 Z987 4)⟩,⟨Z1796,(R (R Z4914 u15 15) u79 79),Z1796,Z1796⟩,⟨Z2580,Z5726,Z2580,Z2580⟩⟩,⟨⟨Z228,Z3498,Z6953,Z228⟩,⟨Z1161,Z4396,Z1161,Z1161⟩,⟨Z2008,(R (R Z5032 u15 15) u79 79),Z2008,Z2008⟩,⟨Z2714,Z5962,Z2714,Z2714⟩⟩,⟨⟨(R Z466 u42 42),Z3775,Z7170,(R Z466 u42 42)⟩,⟨Z1339,Z4689,Z1339,Z1339⟩,⟨(R (R u106 Z2188 106) u110 110),Z5194,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2878,Z6224,Z2878,Z2878⟩⟩,⟨⟨(R u46 Z665 46),(R Z4017 u78 78),Z7432,(R u46 Z665 46)⟩,⟨Z1531,(R Z4791 u78 78),Z1531,Z1531⟩,⟨(R u46 Z2351 46),Z5399,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3013 57),Z6486,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z6795,Z88⟩,⟨(R u53 Z1032 53),Z4234,Z7825,(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R (R Z4938 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z5798,Z2634,Z2634⟩⟩,⟨⟨(R Z306 u15 15),Z3577,Z7042,(R Z306 u15 15)⟩,⟨(R Z1206 u32 32),Z4530,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2030,(R (R Z5048 u15 15) u79 79),Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z6030,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z546,Z3830,Z7242,Z546⟩,⟨Z1404,Z4718,Z1404,Z1404⟩,⟨Z2223,Z5228,Z2223,Z2223⟩,⟨Z2908,Z6294,Z2908,Z2908⟩⟩,⟨⟨(R u96 Z803 96),(R Z4038 u78 78),Z7466,(R u96 Z803 96)⟩,⟨Z1594,(R Z4822 u78 78),Z1594,Z1594⟩,⟨(R Z2425 u15 15),Z5417,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u128 Z3083 128),Z6550,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3378,Z6839,(R u4 Z158 4)⟩,⟨Z1088,Z4272,Z1088,Z1088⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2667,Z5834,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z353 4),Z3635,Z7075,(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z4618,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2065,Z5071,Z2065,Z2065⟩,⟨(R u53 Z2760 53),Z6094,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3874,Z7323,(R u68 Z586 68)⟩,⟨Z1459,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1459,Z1459⟩,⟨(R Z2264 u42 42),Z5295,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2939 121),Z6358,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z892,(R (R Z4066 u15 15) u79 79),Z7513,Z892⟩,⟨(R u96 Z1649 96),(R Z4874 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,(R Z5493 u91 91),Z2454,Z2454⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6630,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3234 u64 64),Z6732,(R u1 Z13 1)⟩,⟨Z966,(R (R Z4118 u15 15) u79 79),Z7641,Z966⟩,⟨(R u102 Z1750 102),(R Z4896 u78 78),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u128 Z2499 128),Z5584,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u1 Z192 1),Z3443,Z6919,(R u1 Z192 1)⟩,⟨Z1125,(R Z4354 u91 91),Z1125,Z1125⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5010 u15 15) u79 79),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2694,Z5861,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z422 65),Z3725,Z7126,(R u65 Z422 65)⟩,⟨Z1317,Z4665,Z1317,Z1317⟩,⟨(R u106 Z2164 106),Z5170,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2821 53),Z6174,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z653,(R Z3982 u78 78),Z7408,Z653⟩,⟨Z1508,(R Z4766 u78 78),Z1508,Z1508⟩,⟨(R u46 Z2297 46),Z5333,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z2979 121),Z6440,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u96 Z3300 96) 128),Z6776,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z4184,Z7699,(R u68 Z1002 68)⟩,⟨Z1808,(R (R Z4919 u15 15) u79 79),Z1808,Z1808⟩,⟨Z2599,Z5734,Z2599,Z2599⟩⟩,⟨⟨(R Z253 u38 38),Z3505,Z6969,(R Z253 u38 38)⟩,⟨Z1174,Z4408,Z1174,Z1174⟩,⟨Z2012,(R (R Z5036 u15 15) u79 79),Z2012,Z2012⟩,⟨Z2718,Z5978,Z2718,Z2718⟩⟩,⟨⟨(R u106 Z482 106),Z3784,Z7191,(R u106 Z482 106)⟩,⟨Z1347,Z4694,Z1347,Z1347⟩,⟨Z2196,Z5202,Z2196,Z2196⟩,⟨(R Z2884 u64 64),Z6242,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z669,(R Z4022 u78 78),Z7441,Z669⟩,⟨(R u96 Z1541 96),(R Z4795 u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5404,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨(R u121 Z3028 121),Z6502,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3331,Z6799,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z4240,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),(R (R Z4945 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2645,Z5807,Z2645,Z2645⟩⟩,⟨⟨(R Z332 u79 79),Z3586,Z7053,(R Z332 u79 79)⟩,⟨Z1212,Z4550,Z1212,Z1212⟩,⟨Z2050,(R (R Z5052 u15 15) u79 79),Z2050,Z2050⟩,⟨(R u117 Z2745 117),Z6046,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3837,Z7275,(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z4725,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2232,Z5234,Z2232,Z2232⟩,⟨(R u57 Z2922 57),Z6310,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4043 u78 78),Z7474,(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z4850 u78 78),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2432,(R Z5429 u91 91),Z2432,Z2432⟩,⟨Z3087,Z6562,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3386,Z6860,(R u68 Z163 68)⟩,⟨Z1099,Z4292,Z1099,Z1099⟩,⟨(R u117 Z1909 117),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,Z5839,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z367 68),Z3642,Z7080,(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z4626,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2071 102),Z5081,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2783 117),Z6110,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3879,Z7343,(R u68 Z592 68)⟩,⟨Z1472,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1472,Z1472⟩,⟨(R u106 Z2269 106),Z5301,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2943 121),Z6374,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z901,(R (R Z4088 u15 15) u79 79),Z7526,Z901⟩,⟨(R u96 Z1653 96),(R Z4878 u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2459,(R Z5502 u91 91),Z2459,Z2459⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6654,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3243 128),Z6737,(R u1 Z18 1)⟩,⟨Z970,Z4126,Z7646,Z970⟩,⟨Z1770,(R Z4900 u78 78),Z1770,Z1770⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5718,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3471,Z6933,(R u65 Z207 65)⟩,⟨Z1129,(R Z4366 u91 91),Z1129,Z1129⟩,⟨Z1984,(R (R Z5023 u15 15) u79 79),Z1984,Z1984⟩,⟨Z2699,Z5866,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z430 65),Z3732,Z7135,(R u65 Z430 65)⟩,⟨Z1328,Z4674,Z1328,Z1328⟩,⟨(R u106 Z2177 106),Z5181,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2843 117),Z6190,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z657,(R Z3987 u78 78),Z7417,Z657⟩,⟨Z1518,(R Z4773 u78 78),Z1518,Z1518⟩,⟨Z2321,Z5368,Z2321,Z2321⟩,⟨Z2999,Z6456,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u128 (R u96 Z3305 96) 128),Z6783,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4194 u91 91),Z7739,(R u68 Z1010 68)⟩,⟨Z1816,(R (R Z4929 u15 15) u79 79),Z1816,Z1816⟩,⟨Z2605,Z5743,Z2605,Z2605⟩⟩,⟨⟨(R u102 Z264 102),Z3534,Z6980,(R u102 Z264 102)⟩,⟨Z1179,Z4416,Z1179,Z1179⟩,⟨Z2021,(R (R Z5040 u15 15) u79 79),Z2021,Z2021⟩,⟨(R u53 Z2729 53),Z5994,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3799,Z7205,(R Z515 u15 15)⟩,⟨Z1364,Z4702,Z1364,Z1364⟩,⟨Z2208,(R Z5208 u91 91),Z2208,Z2208⟩,⟨(R u128 Z2894 128),Z6258,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z758,(R Z4026 u78 78),Z7448,Z758⟩,⟨Z1564,(R (R Z4799 u78 78) u91 91),Z1564,Z1564⟩,⟨Z2404,Z5408,Z2404,Z2404⟩,⟨(R Z3050 u91 91),Z6522,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3353,Z6818,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4248,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R (R Z4949 u15 15) u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2656,Z5813,Z2656,Z2656⟩⟩,⟨⟨(R u4 Z339 4),Z3594,Z7062,(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),Z4596,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2054 u38 38),(R (R Z5056 u15 15) u79 79),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u117 Z2750 117),Z6062,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3858,Z7295,(R u4 Z563 4)⟩,⟨Z1435,Z4730,Z1435,Z1435⟩,⟨Z2238,Z5264,Z2238,Z2238⟩,⟨(R u121 Z2931 121),Z6326,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4050 u15 15) u79 79),Z7481,(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z4854 u78 78),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2441,(R Z5479 u91 91),Z2441,Z2441⟩,⟨(R u128 Z3091 128),Z6590,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3413,Z6888,(R u68 Z167 68)⟩,⟨Z1108,Z4305,Z1108,Z1108⟩,⟨(R u117 Z1917 117),(R (R Z4972 u15 15) u79 79),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2675,Z5845,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z377 68),Z3649,Z7086,(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),Z4641,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),(R Z5088 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6122,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R Z620 u15 15),Z3883,Z7359,(R Z620 u15 15)⟩,⟨Z1481,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1481,Z1481⟩,⟨Z2274,Z5306,Z2274,Z2274⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z914,(R (R Z4096 u15 15) u79 79),Z7568,Z914⟩,⟨(R u65 Z1689 65),(R Z4884 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2467 46),Z5534,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3158,Z6678,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3199 128),Z6713,(R u1 Z5 1)⟩,⟨Z938,(R (R Z4106 u15 15) u79 79),Z7588,Z938⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z4889 u78 78),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u128 Z2486 128),Z5565,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3422,Z6903,(R u68 Z172 68)⟩,⟨Z1118,(R Z4314 u91 91),Z1118,Z1118⟩,⟨(R u102 Z1963 102),(R (R Z4977 u15 15) u79 79),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2681,Z5852,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z389 1),Z3691,Z7098,(R u1 Z389 1)⟩,⟨Z1302,Z4648,Z1302,Z1302⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5114,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2808 53),Z6142,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z645,Z3954,Z7386,Z645⟩,⟨Z1497,(R Z4757 u78 78),Z1497,Z1497⟩,⟨(R u106 Z2280 106),Z5312,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2955 57),Z6412,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u128 Z3291 128),Z6746,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z4166,Z7664,(R u4 Z982 4)⟩,⟨Z1788,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5723,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3493,Z6941,(R u65 Z218 65)⟩,⟨Z1151,Z4390,Z1151,Z1151⟩,⟨Z2004,(R (R Z5028 u15 15) u79 79),Z2004,Z2004⟩,⟨Z2706,Z5947,Z2706,Z2706⟩⟩,⟨⟨Z461,Z3754,Z7150,Z461⟩,⟨Z1336,Z4682,Z1336,Z1336⟩,⟨(R (R u106 Z2185 106) u110 110),Z5189,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u117 Z2848 117),Z6210,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4005 u78 78),Z7428,(R u46 Z662 46)⟩,⟨(R u96 Z1527 96),(R Z4782 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2345 u110 110),Z5396,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3010 57),Z6474,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 (R u96 Z3310 96) 128),Z6790,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,Z4226,Z7788,Z1018⟩,⟨(R u4 Z1827 4),(R (R Z4935 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z5792,Z2611,Z2611⟩⟩,⟨⟨(R Z302 u15 15),Z3550,Z7022,(R Z302 u15 15)⟩,⟨Z1195,Z4522,Z1195,Z1195⟩,⟨Z2027,(R (R Z5045 u15 15) u79 79),Z2027,Z2027⟩,⟨(R u117 Z2738 117),Z6018,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3827,Z7225,(R Z543 u91 91)⟩,⟨Z1397,Z4708,Z1397,Z1397⟩,⟨Z2220,(R Z5219 u91 91),Z2220,Z2220⟩,⟨(R u128 Z2903 128),Z6282,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4034 u78 78),Z7456,(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),(R Z4818 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2413,Z5414,Z2413,Z2413⟩,⟨(R Z3074 u64 64),Z6540,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3373,Z6831,(R u4 Z155 4)⟩,⟨Z1070,(R Z4256 u91 91),Z1070,Z1070⟩,⟨(R u68 Z1863 68),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,Z5826,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3620,Z7071,(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),Z4606,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u102 Z2060 102),Z5066,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u53 Z2755 53),Z6082,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3866,Z7304,(R u68 Z580 68)⟩,⟨Z1447,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),Z1447,Z1447⟩,⟨Z2248,Z5290,Z2248,Z2248⟩,⟨(R u121 Z2936 121),Z6342,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z885,(R (R Z4060 u15 15) u79 79),Z7509,Z885⟩,⟨(R u96 Z1646 96),(R Z4869 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2451 u79 79),(R Z5488 u91 91),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u128 Z3097 128),Z6610,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3231,Z6722,(R u1 Z10 1)⟩,⟨Z950,(R (R Z4114 u15 15) u79 79),Z7621,Z950⟩,⟨(R u102 Z1744 102),(R Z4893 u78 78),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u128 Z2490 128),Z5576,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3428,Z6910,(R u1 Z176 1)⟩,⟨Z1122,(R Z4342 u91 91),Z1122,Z1122⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5006 u15 15) u79 79),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2690,Z5858,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z415 65),Z3718,Z7118,(R u65 Z415 65)⟩,⟨Z1312,Z4654,Z1312,Z1312⟩,⟨(R u121 Z2125 121),Z5163,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2818 53),Z6160,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7401,(R (R Z649 u78 78) u79 79)⟩,⟨Z1505,(R Z4763 u78 78),Z1505,Z1505⟩,⟨Z2285,(R Z5326 u91 91),Z2285,Z2285⟩,⟨(R u121 Z2976 121),Z6426,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3296 128),Z6767,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z4178,Z7688,(R u4 Z989 4)⟩,⟨Z1802,(R (R Z4915 u15 15) u79 79),Z1802,Z1802⟩,⟨Z2581,Z5728,Z2581,Z2581⟩⟩,⟨⟨Z249,Z3500,Z6956,Z249⟩,⟨Z1163,Z4398,Z1163,Z1163⟩,⟨Z2009,(R (R Z5033 u15 15) u79 79),Z2009,Z2009⟩,⟨Z2715,Z5966,Z2715,Z2715⟩⟩,⟨⟨Z469,Z3776,Z7186,Z469⟩,⟨Z1340,Z4690,Z1340,Z1340⟩,⟨Z2189,Z5197,Z2189,Z2189⟩,⟨(R Z2880 u64 64),Z6226,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z666,(R Z4018 u78 78),Z7434,Z666⟩,⟨Z1535,(R Z4792 u78 78),Z1535,Z1535⟩,⟨(R u46 Z2352 46),Z5401,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 Z3014 57),Z6494,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3321,Z6796,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4236,Z7834,(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),(R (R Z4941 u15 15) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z5801,Z2635,Z2635⟩⟩,⟨⟨(R Z328 u79 79),Z3581,Z7043,(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),Z4534,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2038,(R (R Z5049 u15 15) u79 79),Z2038,Z2038⟩,⟨(R u117 Z2742 117),Z6034,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3832,Z7248,(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),Z4720,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2224,Z5229,Z2224,Z2224⟩,⟨(R u57 Z2914 57),Z6298,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4040 u78 78),Z7468,(R u96 Z804 96)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z4823 u78 78),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2428,(R Z5424 u91 91),Z2428,Z2428⟩,⟨(R u128 Z3084 128),Z6552,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3382,Z6842,(R u68 Z160 68)⟩,⟨Z1090,Z4282,Z1090,Z1090⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2668,Z5835,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z361 68),Z3637,Z7076,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z4620,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2067 102),Z5072,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2762 53),Z6102,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3875,Z7330,(R u68 Z587 68)⟩,⟨Z1469,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1469,Z1469⟩,⟨(R Z2266 u42 42),Z5296,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2940 121),Z6362,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z895,(R (R Z4068 u15 15) u79 79),Z7514,Z895⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z4875 u78 78),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u46 Z2455 46),(R Z5494 u91 91),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6634,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3235 u64 64),Z6733,(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R (R Z4120 u15 15) u79 79),Z7643,(R Z967 u91 91)⟩,⟨(R u106 Z1752 106),(R Z4897 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u128 Z2500 128),Z5585,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u1 Z193 1),Z3445,Z6923,(R u1 Z193 1)⟩,⟨Z1126,(R Z4358 u91 91),Z1126,Z1126⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5011 u15 15) u79 79),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2695,Z5862,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z424 65),Z3726,Z7128,(R u65 Z424 65)⟩,⟨Z1320,Z4666,Z1320,Z1320⟩,⟨(R u106 Z2166 106),Z5171,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2833 117),Z6178,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z654,(R Z3984 u78 78),Z7409,Z654⟩,⟨Z1509,(R Z4767 u78 78),Z1509,Z1509⟩,⟨(R u46 Z2299 46),Z5336,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6442,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3301 128),Z6777,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4186,Z7709,(R u68 Z1004 68)⟩,⟨Z1813,(R (R Z4920 u15 15) u79 79),Z1813,Z1813⟩,⟨Z2600,Z5736,Z2600,Z2600⟩⟩,⟨⟨(R Z254 u38 38),Z3506,Z6972,(R Z254 u38 38)⟩,⟨Z1176,Z4410,Z1176,Z1176⟩,⟨Z2013,(R (R Z5037 u15 15) u79 79),Z2013,Z2013⟩,⟨(R u53 Z2721 53),Z5982,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3786,Z7196,(R Z487 u78 78)⟩,⟨Z1349,Z4695,Z1349,Z1349⟩,⟨Z2198,Z5205,Z2198,Z2198⟩,⟨(R Z2885 u64 64),Z6246,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4023 u78 78),Z7442,(R u46 Z670 46)⟩,⟨Z1544,(R Z4796 u78 78),Z1544,Z1544⟩,⟨Z2401,Z5405,Z2401,Z2401⟩,⟨(R u121 Z3036 121),Z6506,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3341,Z6800,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4242,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),(R (R Z4946 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,Z5808,Z2647,Z2647⟩⟩,⟨⟨(R Z333 u79 79),Z3589,Z7056,(R Z333 u79 79)⟩,⟨(R u96 Z1213 96),Z4552,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2051 u38 38),(R (R Z5053 u15 15) u79 79),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u117 Z2747 117),Z6050,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3839,Z7280,(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),Z4726,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2233,Z5260,Z2233,Z2233⟩,⟨(R u57 Z2927 57),Z6314,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4044 u78 78),Z7476,(R u65 Z840 65)⟩,⟨(R u96 Z1637 96),(R Z4851 u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2433,(R Z5430 u91 91),Z2433,Z2433⟩,⟨Z3088,Z6574,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3388,Z6875,(R u68 Z164 68)⟩,⟨Z1100,Z4296,Z1100,Z1100⟩,⟨(R u117 Z1911 117),(R (R Z4968 u15 15) u79 79),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2672,Z5841,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z371 68),Z3644,Z7083,(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z4630,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2072 102),Z5084,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2784 117),Z6112,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z595,Z3880,Z7351,Z595⟩,⟨Z1473,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1473,Z1473⟩,⟨(R u106 Z2270 106),Z5302,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2944 121),Z6378,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z908,(R (R Z4090 u15 15) u79 79),Z7529,Z908⟩,⟨Z1659,(R Z4881 u78 78),Z1659,Z1659⟩,⟨Z2461,(R Z5505 u91 91),Z2461,Z2461⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6662,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3244 128),Z6738,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4130 u91 91),Z7647,(R u4 Z973 4)⟩,⟨Z1771,(R Z4901 u78 78),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5719,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3472,Z6934,(R u65 Z208 65)⟩,⟨Z1134,(R Z4367 u91 91),Z1134,Z1134⟩,⟨Z1986,(R (R Z5024 u15 15) u79 79),Z1986,Z1986⟩,⟨Z2701,Z5867,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z431 65),Z3735,Z7139,(R u65 Z431 65)⟩,⟨Z1329,Z4676,Z1329,Z1329⟩,⟨(R u106 Z2178 106),Z5182,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u117 Z2844 117),Z6194,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z658,(R Z3988 u78 78),Z7418,Z658⟩,⟨Z1519,(R Z4777 u78 78),Z1519,Z1519⟩,⟨Z2334,Z5369,Z2334,Z2334⟩,⟨(R u57 Z3000 57),Z6458,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u128 (R u96 Z3306 96) 128),Z6784,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4196 u91 91),Z7754,(R u68 Z1012 68)⟩,⟨Z1817,(R (R Z4930 u15 15) u79 79),Z1817,Z1817⟩,⟨Z2607,Z5748,Z2607,Z2607⟩⟩,⟨⟨(R u102 Z270 102),Z3540,Z6982,(R u102 Z270 102)⟩,⟨Z1180,Z4418,Z1180,Z1180⟩,⟨Z2022,(R (R Z5041 u15 15) u79 79),Z2022,Z2022⟩,⟨(R u53 Z2732 53),Z5998,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z517,Z3801,Z7212,Z517⟩,⟨Z1365,Z4704,Z1365,Z1365⟩,⟨Z2210,(R Z5211 u91 91),Z2210,Z2210⟩,⟨(R u128 Z2896 128),Z6262,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z771,(R Z4027 u78 78),Z7450,Z771⟩,⟨Z1566,(R (R Z4806 u78 78) u91 91),Z1566,Z1566⟩,⟨Z2406,Z5409,Z2406,Z2406⟩,⟨Z3052,Z6524,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3355,Z6819,(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z4249,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z5817,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z340 4),Z3596,Z7065,(R u4 Z340 4)⟩,⟨Z1221,Z4598,Z1221,Z1221⟩,⟨(R Z2056 u38 38),Z5057,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2751 117),Z6066,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3859,Z7296,(R u4 Z564 4)⟩,⟨Z1436,Z4732,Z1436,Z1436⟩,⟨Z2239,Z5266,Z2239,Z2239⟩,⟨(R u121 Z2932 121),Z6328,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4052 u15 15) u79 79),Z7486,(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z4855 u78 78),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2444,(R Z5480 u91 91),Z2444,Z2444⟩,⟨Z3092,Z6592,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3415,Z6892,(R u68 Z168 68)⟩,⟨Z1110,Z4306,Z1110,Z1110⟩,⟨(R u102 Z1951 102),(R (R Z4973 u15 15) u79 79),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2677,Z5846,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z378 68),Z3651,Z7087,(R u68 Z378 68)⟩,⟨Z1288,Z4642,Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R Z5101 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2788 117),Z6126,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z621 u15 15),Z3884,Z7360,(R Z621 u15 15)⟩,⟨Z1485,(R Z4751 u78 78),Z1485,Z1485⟩,⟨Z2275,Z5308,Z2275,Z2275⟩,⟨(R u57 Z2948 57),Z6394,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z915,(R (R Z4098 u15 15) u79 79),Z7576,Z915⟩,⟨(R u65 Z1698 65),(R Z4885 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2469 46),Z5540,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u46 Z3177 46),Z6680,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3209 u110 110),Z6716,(R u1 Z7 1)⟩,⟨Z940,(R (R Z4108 u15 15) u79 79),Z7599,Z940⟩,⟨(R Z1736 u42 42),(R Z4890 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2487,Z5566,Z2487,Z2487⟩⟩,⟨⟨(R u68 Z173 68),Z3424,Z6904,(R u68 Z173 68)⟩,⟨Z1119,(R Z4326 u91 91),Z1119,Z1119⟩,⟨(R u102 Z1966 102),(R (R Z4978 u15 15) u79 79),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2683,Z5854,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z392 1),Z3692,Z7108,(R u1 Z392 1)⟩,⟨Z1305,Z4649,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5146,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2809 53),Z6146,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3958,Z7395,(R (R Z646 u78 78) u79 79)⟩,⟨Z1498,(R Z4760 u78 78),Z1498,Z1498⟩,⟨(R u106 Z2281 106),(R Z5313 u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2973 121),Z6414,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 Z3292 128),Z6749,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z4170,Z7673,(R u4 Z984 4)⟩,⟨Z1789,(R (R Z4907 u15 15) u79 79),Z1789,Z1789⟩,⟨Z2560,Z5724,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3495,Z6944,(R u65 Z219 65)⟩,⟨Z1153,Z4392,Z1153,Z1153⟩,⟨Z2005,(R (R Z5029 u15 15) u79 79),Z2005,Z2005⟩,⟨Z2707,Z5954,Z2707,Z2707⟩⟩,⟨⟨(R Z462 u42 42),Z3756,Z7156,(R Z462 u42 42)⟩,⟨Z1337,Z4686,Z1337,Z1337⟩,⟨(R u106 Z2186 106),Z5191,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2857,Z6214,Z2857,Z2857⟩⟩,⟨⟨Z663,(R Z4008 u78 78),Z7429,Z663⟩,⟨(R u96 Z1528 96),(R Z4783 u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2346 u110 110),Z5397,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3011 57),Z6482,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 Z3311 128),Z6791,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4228,Z7820,Z1023⟩,⟨(R u4 Z1828 4),(R (R Z4936 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z5794,Z2613,Z2613⟩⟩,⟨⟨(R Z303 u15 15),Z3566,Z7028,(R Z303 u15 15)⟩,⟨Z1198,Z4526,Z1198,Z1198⟩,⟨Z2028,(R (R Z5046 u15 15) u79 79),Z2028,Z2028⟩,⟨(R u117 Z2739 117),Z6020,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3828,Z7228,(R (R Z544 u79 79) u91 91)⟩,⟨Z1398,Z4714,Z1398,Z1398⟩,⟨Z2221,(R Z5220 u91 91),Z2221,Z2221⟩,⟨Z2904,Z6284,Z2904,Z2904⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4035 u78 78),Z7458,(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1583 96),(R Z4819 u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2415,Z5415,Z2415,Z2415⟩,⟨(R Z3075 u64 64),Z6542,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3375,Z6833,(R u4 Z156 4)⟩,⟨Z1076,Z4258,Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,Z5831,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3632,Z7072,(R u4 Z351 4)⟩,⟨Z1231,Z4612,Z1231,Z1231⟩,⟨Z2062,Z5069,Z2062,Z2062⟩,⟨(R u53 Z2757 53),Z6090,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3868,Z7305,(R u68 Z581 68)⟩,⟨Z1450,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1450,Z1450⟩,⟨Z2250,Z5292,Z2250,Z2250⟩,⟨(R u121 Z2937 121),Z6350,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z887,(R (R (R Z4062 u15 15) u79 79) u91 91),Z7510,Z887⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z4870 u78 78),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2452 u79 79),(R Z5490 u91 91),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3098,Z6618,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3232 u64 64),Z6725,(R u1 Z11 1)⟩,⟨Z956,(R (R Z4115 u15 15) u79 79),Z7633,Z956⟩,⟨(R u106 Z1746 106),(R Z4894 u78 78),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u128 Z2497 128),Z5582,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3430,Z6911,(R u1 Z180 1)⟩,⟨Z1123,(R Z4346 u91 91),Z1123,Z1123⟩,⟨(R u102 Z1973 102),(R (R Z5008 u15 15) u79 79),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2691,Z5859,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z418 65),Z3719,Z7122,(R u65 Z418 65)⟩,⟨Z1313,Z4656,Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z5167,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2819 53),Z6162,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z3978 u78 78),Z7402,(R Z650 u78 78)⟩,⟨Z1506,(R Z4764 u78 78),Z1506,Z1506⟩,⟨Z2287,Z5329,Z2287,Z2287⟩,⟨(R u121 Z2977 121),Z6430,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u96 Z3297 96) 128),Z6768,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),Z4181,Z7691,(R u4 Z990 4)⟩,⟨Z1803,(R (R Z4917 u15 15) u79 79),Z1803,Z1803⟩,⟨Z2582,Z5729,Z2582,Z2582⟩⟩,⟨⟨(R Z250 u38 38),Z3501,Z6961,(R Z250 u38 38)⟩,⟨Z1169,Z4400,Z1169,Z1169⟩,⟨Z2010,(R (R Z5034 u15 15) u79 79),Z2010,Z2010⟩,⟨Z2716,Z5970,Z2716,Z2716⟩⟩,⟨⟨(R u106 Z470 106),Z3778,Z7188,(R u106 Z470 106)⟩,⟨Z1344,Z4691,Z1344,Z1344⟩,⟨Z2193,Z5200,Z2193,Z2193⟩,⟨(R Z2881 u64 64),Z6234,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4020 u78 78),Z7438,(R u46 Z667 46)⟩,⟨(R u96 Z1537 96),(R Z4793 u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 Z2358 46),Z5402,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 Z3026 121),Z6496,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3325,Z6797,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4237,Z7835,(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),(R (R Z4943 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2637,Z5802,Z2637,Z2637⟩⟩,⟨⟨(R Z329 u79 79),Z3583,Z7047,(R Z329 u79 79)⟩,⟨(R Z1208 u32 32),Z4546,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2040,(R (R Z5050 u15 15) u79 79),Z2040,Z2040⟩,⟨(R u117 Z2743 117),Z6038,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3833,Z7255,(R u4 Z551 4)⟩,⟨Z1418,Z4721,Z1418,Z1418⟩,⟨Z2225,Z5232,Z2225,Z2225⟩,⟨(R u57 Z2918 57),Z6302,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4041 u78 78),Z7469,(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1633 96),(R Z4824 u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2429,(R Z5425 u91 91),Z2429,Z2429⟩,⟨(R u128 Z3085 128),Z6558,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3384,Z6843,(R u68 Z161 68)⟩,⟨Z1093,Z4286,Z1093,Z1093⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2669,Z5837,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z365 68),Z3639,Z7077,(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),Z4622,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u102 Z2068 102),Z5074,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2780 117),Z6106,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3876,Z7333,(R u68 Z589 68)⟩,⟨Z1470,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1470,Z1470⟩,⟨Z2267,Z5297,Z2267,Z2267⟩,⟨(R u121 Z2941 121),Z6366,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z897,(R (R Z4080 u15 15) u79 79),Z7520,Z897⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z4876 u78 78),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u46 Z2456 46),(R Z5498 u91 91),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6642,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3237,Z6734,(R u1 Z16 1)⟩,⟨(R Z968 u91 91),Z4122,Z7644,(R Z968 u91 91)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z4898 u78 78),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2502 u110 110),Z5586,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z202 65),Z3469,Z6930,(R u65 Z202 65)⟩,⟨Z1127,(R Z4362 u91 91),Z1127,Z1127⟩,⟨Z1977,(R (R Z5021 u15 15) u79 79),Z1977,Z1977⟩,⟨Z2696,Z5864,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z427 65),Z3727,Z7131,(R u65 Z427 65)⟩,⟨Z1322,Z4670,Z1322,Z1322⟩,⟨(R u106 Z2171 106),Z5176,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2835 117),Z6182,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z655,(R Z3985 u78 78),Z7411,Z655⟩,⟨Z1510,(R Z4768 u78 78),Z1510,Z1510⟩,⟨(R u46 Z2302 46),Z5338,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z2981 121),Z6450,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3302 128),Z6781,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z4190,Z7720,(R u68 Z1006 68)⟩,⟨Z1814,(R (R Z4921 u15 15) u79 79),Z1814,Z1814⟩,⟨Z2601,Z5737,Z2601,Z2601⟩⟩,⟨⟨Z257,Z3527,Z6974,Z257⟩,⟨Z1177,Z4412,Z1177,Z1177⟩,⟨Z2014,(R (R Z5038 u15 15) u79 79),Z2014,Z2014⟩,⟨(R u53 Z2725 53),Z5986,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z493,Z3787,Z7200,Z493⟩,⟨Z1358,Z4697,Z1358,Z1358⟩,⟨Z2200,Z5206,Z2200,Z2200⟩,⟨(R u128 Z2890 128),Z6250,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4024 u78 78),Z7444,(R u46 Z671 46)⟩,⟨(R Z1551 u78 78),(R Z4797 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2402,Z5406,Z2402,Z2402⟩,⟨(R u121 Z3037 121),Z6510,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3351,Z6803,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4245,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),(R (R Z4947 u15 15) u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z5811,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3591,Z7057,Z334⟩,⟨(R u96 Z1216 96),Z4590,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2052 u38 38),(R (R Z5054 u15 15) u79 79),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2748 117),Z6054,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3841,Z7293,(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),Z4727,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2236,Z5262,Z2236,Z2236⟩,⟨(R u57 Z2929 57),Z6318,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4046 u78 78),Z7477,(R u65 Z843 65)⟩,⟨(R u96 Z1638 96),(R Z4852 u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2438,(R Z5456 u91 91),Z2438,Z2438⟩,⟨(R u128 Z3089 128),Z6578,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3390,Z6884,(R u68 Z165 68)⟩,⟨Z1105,Z4298,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2673,Z5842,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z372 68),Z3645,Z7084,(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z4636,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,Z5086,Z2081,Z2081⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6114,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z599,Z3881,Z7356,Z599⟩,⟨Z1476,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1476,Z1476⟩,⟨(R u106 Z2271 106),Z5303,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2945 121),Z6382,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z911,(R (R Z4092 u15 15) u79 79),Z7554,Z911⟩,⟨(R u1 Z1663 1),(R Z4882 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z5507 u91 91),Z2463,Z2463⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6664,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3245 128),Z6739,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4134,Z7649,(R u4 Z976 4)⟩,⟨Z1773,(R Z4902 u78 78),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5720,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3475,Z6935,(R u65 Z212 65)⟩,⟨Z1135,(R Z4368 u91 91),Z1135,Z1135⟩,⟨Z1995,(R (R Z5025 u15 15) u79 79),Z1995,Z1995⟩,⟨Z2703,Z5868,Z2703,Z2703⟩⟩,⟨⟨Z436,Z3742,Z7140,Z436⟩,⟨Z1331,Z4678,Z1331,Z1331⟩,⟨(R u106 Z2182 106),Z5185,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u117 Z2845 117),Z6198,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z3992 u78 78) u91 91),Z7421,(R u46 Z659 46)⟩,⟨Z1520,(R Z4778 u78 78),Z1520,Z1520⟩,⟨Z2336,Z5371,Z2336,Z2336⟩,⟨(R u57 Z3001 57),Z6462,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 Z3307 128),Z6786,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4198,Z7757,(R u68 Z1013 68)⟩,⟨Z1818,(R (R Z4931 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2608,Z5749,Z2608,Z2608⟩⟩,⟨⟨(R Z275 u78 78),Z3545,Z6986,(R Z275 u78 78)⟩,⟨Z1181,Z4420,Z1181,Z1181⟩,⟨Z2024,(R (R Z5042 u15 15) u79 79),Z2024,Z2024⟩,⟨(R u53 Z2735 53),Z6002,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3806,Z7217,(R Z519 u15 15)⟩,⟨Z1367,Z4705,Z1367,Z1367⟩,⟨Z2215,(R Z5214 u91 91),Z2215,Z2215⟩,⟨(R u128 Z2899 128),Z6266,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4028 u78 78),Z7451,(R (R Z779 u15 15) u32 32)⟩,⟨Z1568,(R (R Z4808 u78 78) u91 91),Z1568,Z1568⟩,⟨Z2407,Z5411,Z2407,Z2407⟩,⟨Z3061,Z6526,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3357,Z6823,(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z4250,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z5819,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z341 4),Z3603,Z7066,(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),Z4600,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u102 Z2057 102),(R Z5058 u91 91),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2752 117),Z6070,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3860,Z7297,(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,Z5283,Z2240,Z2240⟩,⟨(R u121 Z2933 121),Z6330,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z859,(R (R Z4054 u15 15) u79 79),Z7501,Z859⟩,⟨(R u96 Z1643 96),(R Z4856 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2448,(R Z5481 u91 91),Z2448,Z2448⟩,⟨Z3094,Z6594,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3417,Z6893,(R u68 Z169 68)⟩,⟨Z1113,Z4309,Z1113,Z1113⟩,⟨(R u102 Z1954 102),(R (R Z4974 u15 15) u79 79),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2678,Z5848,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z379 68),Z3683,Z7089,(R u68 Z379 68)⟩,⟨Z1290,Z4643,Z1290,Z1290⟩,⟨(R u57 Z2099 57),Z5108,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6130,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R Z622 u15 15),Z3886,Z7368,(R Z622 u15 15)⟩,⟨Z1487,(R Z4752 u78 78),Z1487,Z1487⟩,⟨Z2276,Z5309,Z2276,Z2276⟩,⟨(R u57 Z2950 57),Z6402,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z916,(R (R Z4100 u15 15) u79 79),Z7578,Z916⟩,⟨(R u65 Z1700 65),(R Z4886 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z5558,Z2472,Z2472⟩,⟨(R u46 Z3178 46),Z6682,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3211,Z6718,(R u1 Z8 1)⟩,⟨Z941,(R (R Z4112 u15 15) u79 79),Z7618,Z941⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z4891 u78 78),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u128 Z2488 128),Z5570,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3425,Z6906,(R u68 Z174 68)⟩,⟨Z1120,(R Z4334 u91 91),Z1120,Z1120⟩,⟨(R u102 Z1969 102),(R (R Z5004 u15 15) u79 79),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2684,Z5855,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z396 1),Z3694,Z7115,(R u1 Z396 1)⟩,⟨Z1310,Z4650,Z1310,Z1310⟩,⟨(R u121 Z2121 121),Z5157,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2810 53),Z6150,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z3973 u15 15) u78 78) u79 79),Z7399,(R (R Z647 u78 78) u79 79)⟩,⟨Z1499,(R Z4761 u78 78),Z1499,Z1499⟩,⟨(R u106 Z2282 106),(R Z5320 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2974 121),Z6418,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 (R u96 Z3294 96) 128),Z6750,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z4174,Z7675,(R u4 Z986 4)⟩,⟨Z1790,(R (R Z4913 u15 15) u79 79),Z1790,Z1790⟩,⟨Z2576,Z5725,Z2576,Z2576⟩⟩,⟨⟨Z225,Z3496,Z6947,Z225⟩,⟨Z1160,Z4394,Z1160,Z1160⟩,⟨Z2007,(R (R Z5030 u15 15) u79 79),Z2007,Z2007⟩,⟨Z2713,Z5958,Z2713,Z2713⟩⟩,⟨⟨(R Z464 u42 42),Z3758,Z7160,(R Z464 u42 42)⟩,⟨Z1338,Z4688,Z1338,Z1338⟩,⟨(R (R u106 Z2187 106) u110 110),Z5192,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2859,Z6222,Z2859,Z2859⟩⟩,⟨⟨Z664,(R Z4016 u78 78),Z7431,Z664⟩,⟨(R u96 Z1530 96),(R Z4790 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2347,Z5398,Z2347,Z2347⟩,⟨(R u57 Z3012 57),Z6484,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3317,Z6794,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4230,Z7824,(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z5796,Z2623,Z2623⟩⟩,⟨⟨Z304,Z3575,Z7038,Z304⟩,⟨(R Z1203 u32 32),Z4528,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2029,(R (R Z5047 u15 15) u79 79),Z2029,Z2029⟩,⟨(R u117 Z2740 117),Z6022,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3829,Z7238,(R (R Z545 u79 79) u91 91)⟩,⟨Z1403,Z4716,Z1403,Z1403⟩,⟨Z2222,(R Z5221 u91 91),Z2222,Z2222⟩,⟨(R u128 Z2905 128),Z6286,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4036 u78 78),Z7459,(R Z784 u32 32)⟩,⟨(R u96 Z1588 96),(R Z4820 u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2418,Z5416,Z2418,Z2418⟩,⟨Z3076,Z6546,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3376,Z6837,(R u4 Z157 4)⟩,⟨Z1087,Z4260,Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,Z5833,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3633,Z7073,(R u4 Z352 4)⟩,⟨Z1235,Z4614,Z1235,Z1235⟩,⟨Z2064,Z5070,Z2064,Z2064⟩,⟨(R u53 Z2758 53),Z6092,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3873,Z7310,(R u68 Z583 68)⟩,⟨Z1455,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1455,Z1455⟩,⟨Z2252,Z5294,Z2252,Z2252⟩,⟨(R u121 Z2938 121),Z6354,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z888,(R (R (R Z4064 u15 15) u79 79) u91 91),Z7512,Z888⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z4871 u78 78),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2453 u79 79),(R Z5492 u91 91),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3102,Z6622,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3233 u64 64),Z6731,(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R (R Z4116 u15 15) u79 79),Z7635,(R Z964 u91 91)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z4895 u78 78),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2498,Z5583,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z186 1),Z3441,Z6914,(R u1 Z186 1)⟩,⟨Z1124,(R Z4352 u91 91),Z1124,Z1124⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5009 u15 15) u79 79),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2693,Z5860,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z421 65),Z3721,Z7123,(R u65 Z421 65)⟩,⟨Z1316,Z4658,Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z5168,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2820 53),Z6170,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z651 u79 79),(R Z3980 u78 78),Z7405,(R Z651 u79 79)⟩,⟨Z1507,(R Z4765 u78 78),Z1507,Z1507⟩,⟨Z2293,Z5331,Z2293,Z2293⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6438,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u96 Z3299 96) 128),Z6769,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4182,Z7695,(R u68 Z999 68)⟩,⟨Z1805,(R (R Z4918 u15 15) u79 79),Z1805,Z1805⟩,⟨Z2585,Z5730,Z2585,Z2585⟩⟩,⟨⟨(R Z251 u38 38),Z3503,Z6964,(R Z251 u38 38)⟩,⟨Z1172,Z4406,Z1172,Z1172⟩,⟨Z2011,(R (R Z5035 u15 15) u79 79),Z2011,Z2011⟩,⟨Z2717,Z5974,Z2717,Z2717⟩⟩,⟨⟨(R u106 Z476 106),Z3780,Z7190,(R u106 Z476 106)⟩,⟨Z1346,Z4692,Z1346,Z1346⟩,⟨Z2194,Z5201,Z2194,Z2194⟩,⟨(R Z2883 u64 64),Z6238,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4021 u78 78),Z7439,(R u46 Z668 46)⟩,⟨(R u96 Z1539 96),(R Z4794 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2364 46),Z5403,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u121 Z3027 121),Z6498,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3327,Z6798,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z4238,Z7840,(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),(R (R Z4944 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,Z5804,Z2639,Z2639⟩⟩,⟨⟨Z330,Z3585,Z7051,Z330⟩,⟨(R u96 Z1210 96),Z4548,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2047,(R (R Z5051 u15 15) u79 79),Z2047,Z2047⟩,⟨(R u117 Z2744 117),Z6042,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3835,Z7259,(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),Z4722,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2226,Z5233,Z2226,Z2226⟩,⟨(R u57 Z2920 57),Z6306,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z811,(R Z4042 u78 78),Z7472,Z811⟩,⟨(R u96 Z1635 96),(R Z4825 u78 78),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2430,(R Z5428 u91 91),Z2430,Z2430⟩,⟨Z3086,Z6560,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3385,Z6846,(R u68 Z162 68)⟩,⟨Z1098,Z4290,Z1098,Z1098⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2670,Z5838,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z366 68),Z3641,Z7079,(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z4624,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u102 Z2070 102),Z5080,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6108,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3877,Z7340,(R u68 Z590 68)⟩,⟨Z1471,(R (R (R Z4745 u15 15) u78 78) u79 79),Z1471,Z1471⟩,⟨(R Z2268 u42 42),Z5298,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2942 121),Z6370,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z899,(R (R Z4086 u15 15) u79 79),Z7522,Z899⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z4877 u78 78),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u46 Z2458 46),(R Z5500 u91 91),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6646,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3242 128),Z6736,(R u1 Z17 1)⟩,⟨(R Z969 u91 91),Z4124,Z7645,(R Z969 u91 91)⟩,⟨Z1765,(R Z4899 u78 78),Z1765,Z1765⟩,⟨Z2507,Z5717,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z206 65),Z3470,Z6932,(R u65 Z206 65)⟩,⟨Z1128,(R Z4365 u91 91),Z1128,Z1128⟩,⟨Z1982,(R (R Z5022 u15 15) u79 79),Z1982,Z1982⟩,⟨Z2697,Z5865,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z428 65),Z3729,Z7132,(R u65 Z428 65)⟩,⟨Z1326,Z4672,Z1326,Z1326⟩,⟨(R u106 Z2176 106),Z5179,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2836 117),Z6186,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u46 Z656 46),(R Z3986 u78 78),Z7412,(R u46 Z656 46)⟩,⟨Z1517,(R (R Z4769 u78 78) u91 91),Z1517,Z1517⟩,⟨(R u46 Z2304 46),Z5339,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6454,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u96 Z3303 96) 128),Z6782,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4192,Z7730,(R u68 Z1008 68)⟩,⟨Z1815,(R (R Z4923 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2602,Z5739,Z2602,Z2602⟩⟩,⟨⟨(R u102 Z258 102),Z3531,Z6976,(R u102 Z258 102)⟩,⟨Z1178,Z4414,Z1178,Z1178⟩,⟨Z2020,(R (R Z5039 u15 15) u79 79),Z2020,Z2020⟩,⟨(R u53 Z2726 53),Z5990,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3789,Z7204,(R Z514 u15 15)⟩,⟨Z1363,Z4698,Z1363,Z1363⟩,⟨Z2207,Z5207,Z2207,Z2207⟩,⟨(R u128 Z2893 128),Z6254,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4025 u78 78),Z7447,(R u46 Z672 46)⟩,⟨Z1553,(R Z4798 u78 78),Z1553,Z1553⟩,⟨Z2403,Z5407,Z2403,Z2403⟩,⟨(R u121 Z3039 121),Z6514,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3352,Z6809,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4246,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z5812,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3593,Z7058,(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),Z4594,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2053 u38 38),(R (R Z5055 u15 15) u79 79),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2749 117),Z6058,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3854,Z7294,(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),Z4728,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2237,Z5263,Z2237,Z2237⟩,⟨(R u121 Z2930 121),Z6322,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4048 u78 78),Z7480,(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z4853 u78 78),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2439,(R Z5476 u91 91),Z2439,Z2439⟩,⟨(R u128 Z3090 128),Z6582,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3412,Z6886,(R u68 Z166 68)⟩,⟨Z1107,Z4302,Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R (R Z4971 u15 15) u79 79),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2674,Z5843,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z373 68),Z3647,Z7085,(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z4638,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5087,Z2083,Z2083⟩,⟨(R u117 Z2786 117),Z6118,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z609,Z3882,Z7357,Z609⟩,⟨Z1479,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1479,Z1479⟩,⟨(R u106 Z2272 106),Z5305,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z2946,Z6390,Z2946,Z2946⟩⟩,⟨⟨Z913,(R (R Z4094 u15 15) u79 79),Z7567,Z913⟩,⟨(R u1 Z1668 1),(R Z4883 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u46 Z2465 46),(R Z5508 u91 91),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6666,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3247 128),Z6741,(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z4158,Z7650,(R u4 Z978 4)⟩,⟨Z1782,(R Z4903 u78 78),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5721,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3488,Z6938,(R u65 Z213 65)⟩,⟨Z1137,Z4380,Z1137,Z1137⟩,⟨Z1998,(R (R Z5026 u15 15) u79 79),Z1998,Z1998⟩,⟨Z2704,Z5871,Z2704,Z2704⟩⟩,⟨⟨Z440,Z3745,Z7143,Z440⟩,⟨Z1334,Z4679,Z1334,Z1334⟩,⟨(R (R u106 Z2183 106) u110 110),Z5186,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u117 Z2846 117),Z6202,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z660,(R Z3994 u78 78),Z7423,Z660⟩,⟨(R Z1521 u32 32),(R Z4779 u78 78),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2342 u110 110),Z5393,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3002 57),Z6466,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 (R u96 Z3308 96) 128),Z6787,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z4210,Z7760,(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),(R (R Z4933 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2609,Z5789,Z2609,Z2609⟩⟩,⟨⟨Z281,Z3546,Z6995,Z281⟩,⟨Z1182,Z4518,Z1182,Z1182⟩,⟨Z2025,(R (R Z5043 u15 15) u79 79),Z2025,Z2025⟩,⟨(R u53 Z2736 53),Z6006,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z523,Z3823,Z7220,Z523⟩,⟨Z1394,Z4706,Z1394,Z1394⟩,⟨Z2216,(R Z5215 u91 91),Z2216,Z2216⟩,⟨(R u128 Z2900 128),Z6270,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4031 u78 78),Z7453,(R Z780 u15 15)⟩,⟨Z1571,(R (R Z4811 u78 78) u91 91),Z1571,Z1571⟩,⟨Z2409,Z5412,Z2409,Z2409⟩,⟨Z3072,Z6534,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3359,Z6827,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z4251,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z5822,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z345 4),Z3611,Z7068,(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),Z4602,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u102 Z2058 102),Z5059,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2753,Z6074,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3861,Z7298,(R u68 Z574 68)⟩,⟨(R u96 Z1439 96),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2241,Z5285,Z2241,Z2241⟩,⟨(R u121 Z2934 121),Z6338,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z864,(R (R Z4056 u15 15) u79 79),Z7502,Z864⟩,⟨(R u96 Z1644 96),(R Z4857 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2449 u79 79),(R Z5484 u91 91),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 Z3095 128),Z6602,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3418,Z6895,(R u68 Z170 68)⟩,⟨Z1114,Z4310,Z1114,Z1114⟩,⟨(R u102 Z1957 102),(R (R Z4975 u15 15) u79 79),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2679,Z5849,Z2679,Z2679⟩⟩,⟨⟨Z384,Z3684,Z7092,Z384⟩,⟨Z1299,Z4644,Z1299,Z1299⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5111,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2806,Z6134,Z2806,Z2806⟩⟩,⟨⟨(R Z623 u15 15),Z3930,Z7381,(R Z623 u15 15)⟩,⟨Z1495,(R (R Z4753 u78 78) u91 91),Z1495,Z1495⟩,⟨Z2278,Z5310,Z2278,Z2278⟩,⟨(R u57 Z2951 57),Z6406,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z917,(R (R Z4102 u15 15) u79 79),Z7582,Z917⟩,⟨Z1706,(R Z4887 u78 78),Z1706,Z1706⟩,⟨(R Z2479 u64 64),Z5559,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3180 u64 64),Z6702,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41662 ok41662)
