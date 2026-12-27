import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s29905 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 13825441870) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 1022435876628267088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040714415) (lf 6789194540624220913696) (lf 16040714415) (lf 16040714415))) (node (node (lf 7379454317793767374980) (lf 837764097616855084) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 1026916379263598638) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 7969786150348663422988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023639) (lf 1153035866164822072) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 1080989263820882020) (lf 1812111379) (lf 1812111379)) (node (lf 16577454265) (lf 139646433460320) (lf 16577454265) (lf 16577454265)) (node (lf 14564384969) (lf 5903633724897170210836) (lf 14564384969) (lf 14564384969)) (lf 3326221)) (node (node (lf 33537050976269) (lf 131949717749788) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 1022424878290599968) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175128745) (lf 6936696430122569564182) (lf 16175128745) (lf 16175128745)) (lf 3547567))) (node (node (node (lf 1204359) (lf 229381) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 131956697071716) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 5682263784414951669772) (lf 5436416071) (lf 5436416071)) (node (lf 141303419347121) (lf 1153025968949411872) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 42333143932939) (lf 963865983540641799) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702701) (lf 98962489573428) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595529) (lf 1153040261258608652) (lf 132505178595529) (lf 132505178595529)) (node (lf 16711884985) (lf 1153043563148984382) (lf 16711884985) (lf 16711884985))) (node (node (lf 10182836931263069331460) (lf 15435874332) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107989973884518550) (lf 1022439170599796748) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14967038159) (lf 6493974571253223391252) (lf 14967038159) (lf 14967038159)) (lf 3277079)) (node (node (lf 11476983971) (lf 98967723868206) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 1022413883576811558) (lf 17114325167) (lf 17114325167)) (node (lf 909355) (lf 8191246163922941165590) (lf 909355) (lf 909355)) (lf 3440975))) (node (node (node (lf 1351813) (lf 12483338298) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 783720898263105580) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 6936651388628737638412) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 1153018272636338212) (lf 2023603) (lf 2023603))) (node (node (lf 96216999387275) (lf 963872583764852794) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550840499) (lf 927843786141843514) (lf 12550840499) (lf 12550840499)) (node (lf 16443285653) (lf 8191029986742780477454) (lf 16443285653) (lf 16443285653)) (lf 14093884496544365527102)) (node (node (lf 2214797333) (lf 95663954444316) (lf 2214797333) (lf 2214797333)) (node (lf 16711622837) (lf 846758100450377748) (lf 16711622837) (lf 16711622837)) (node (lf 843875) (lf 7010510426915794632724) (lf 843875) (lf 843875)) (lf 3162407)) (node (node (lf 8412526040113757855876) (lf 12080382004) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685090977) (lf 140749300523056) (lf 12685090977) (lf 12685090977)) (node (lf 8389533805) (lf 7969732114849716273178) (lf 8389533805) (lf 8389533805)) (lf 3318163))) (node (node (node (lf 79791760605869320014184452) (lf 16107217008) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 1080958476085887020) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 7010483400919983849484) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023543) (lf 1153035864956862502) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1080977169327194190) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1144046255204073548) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 7305658328797149446158) (lf 122609976533143) (lf 122609976533143)) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 6443073564) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 1022413882771505178) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074083391570215076) (lf 1153025968144105492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797)) (node (node (lf 3288670247) (lf 139650460008506) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 972880880249536572) (lf 13356277955) (lf 13356277955)) (node (lf 7584211023) (lf 1153025968546758682) (lf 7584211023) (lf 7584211023)) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 3441021) (lf 286727) (lf 286727)) (node (lf 11745468587) (lf 126458199326806) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 140752723771472) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657386792662171696) (lf 8191147090228696973344) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812062219) (lf 94566926254124) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 95665833902126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 8191183108030599725068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1693419988264353848) (lf 1153025970828460092) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5570256915) (lf 1080990363332509798) (lf 5570256915) (lf 5570256915)) (node (lf 12819259559) (lf 1144039658134405220) (lf 12819259559) (lf 12819259559)) (node (lf 16711884953) (lf 5903651739295679725588) (lf 16711884953) (lf 16711884953)) (lf 3260687)) (node (node (lf 53328528777241) (lf 98967589650476) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058221) (lf 1022439171941974048) (lf 12685058221) (lf 12685058221)) (node (lf 16712081609) (lf 6789149499130388987926) (lf 16712081609) (lf 16712081609)) (lf 3293509))) (node (node (node (lf 1335435) (lf 98964972404764) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 131956831289446) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973352521) (lf 6493920523659648335884) (lf 5973352521) (lf 5973352521)) (node (lf 16174948529) (lf 8191237162221244547104) (lf 16174948529) (lf 16174948529))) (node (node (lf 81000834017446539126980612) (lf 837768495663366196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 927840487606960180) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360086160) (lf 6124985643284297842702) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1007675) (lf 8191291226307494019142) (lf 1007675) (lf 1007675))) (node (node (lf 1252013892092182534) (lf 17046683676) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1405154423310975000) (lf 846754801915494414) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139652943757518) (lf 7305631310497920057364) (lf 139652943757518) (lf 139652943757518)) (lf 3244315)) (node (node (lf 55528894341157) (lf 117659421818926) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 1022424878693253158) (lf 17114325167) (lf 17114325167)) (node (lf 1941731) (lf 6125039693076896153626) (lf 1941731) (lf 1941731)) (lf 3244369))) (node (node (node (lf 319495) (lf 13825531982) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 6862999537914772619308) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 6493947545257412608012) (lf 1663115) (lf 1663115)) (node (lf 8389599349) (lf 7969840206738331500580) (lf 8389599349) (lf 8389599349))) (node (node (lf 927820697673220230) (lf 113258623778892) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466531) (lf 1080966173472718906) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 6936669404126758780942) (lf 52232775721031) (lf 52232775721031)) (lf 141304358756543)) (node (node (lf 5972959257) (lf 837768490630152220) (lf 5972959257) (lf 5972959257)) (node (lf 16711622809) (lf 1022431474555158548) (lf 16711622809) (lf 16711622809)) (node (lf 1892579) (lf 8191147083631627206676) (lf 1892579) (lf 1892579)) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 136351522422836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248526497) (lf 1022424879901212728) (lf 17248526497) (lf 17248526497)) (node (lf 7315693645) (lf 1153012774407028762) (lf 7315693645) (lf 7315693645)) (lf 3490145))) (node (node (node (lf 1384583) (lf 16643981319) (lf 1384583) (lf 1384583)) (node (lf 61027123601455) (lf 1144008871808827436) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858300559) (lf 7969714092754625363980) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800679) (lf 7674692308155511570480) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715087) (lf 1144027564110495822) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 1035941170838765646) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962077846) (lf 1153018271159943182) (lf 999917878962077846) (lf 999917878962077846)) (lf 3514795)) (node (node (lf 12550627475) (lf 117654187327516) (lf 12550627475) (lf 12550627475)) (node (lf 846779546229620890) (lf 1022424877887946778) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 108203214782563297027211302) (lf 8191246162823429537812) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277113)) (node (node (lf 3825606697) (lf 15301640268) (lf 3825606697) (lf 3825606697)) (node (lf 11953832472922519257092) (lf 140750105632828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523735119) (lf 1153043560733065242) (lf 8523735119) (lf 8523735119)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 139652339056726) (lf 11745452195) (lf 11745452195)) (node (lf 127008023109831) (lf 5903597691702104670220) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194289) (lf 8191183119025716002848) (lf 16175194289) (lf 16175194289))) (node (node (lf 13624254603) (lf 1116987274514333740) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365777) (lf 1080959576402952238) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192783) (lf 7969840193544191967244) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130777) (lf 1153030368875036732) (lf 16712130777) (lf 16712130777))) (node (node (lf 10403111059) (lf 11677319196) (lf 10403111059) (lf 10403111059)) (node (lf 16577454247) (lf 1022405085738827788) (lf 16577454247) (lf 16577454247)) (node (lf 1663131) (lf 6936669407425293664276) (lf 1663131) (lf 1663131)) (lf 3195157)) (node (node (lf 1297089471455625232) (lf 117659287601196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 174826577149998) (lf 1022418281489170468) (lf 174826577149998) (lf 174826577149998)) (node (lf 1080990369708572840) (lf 1153018271696814102) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3227975))) (node (node (node (lf 1597603) (lf 6442680327) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646791) (lf 7231790286609372577804) (lf 1646791) (lf 1646791)) (node (lf 958547) (lf 7969930276531855818784) (lf 958547) (lf 958547))) (node (node (lf 79174300680324) (lf 98964972765236) (lf 79174300680324) (lf 79174300680324)) (node (lf 16174686381) (lf 1035926878664048692) (lf 16174686381) (lf 16174686381)) (node (lf 1522263958621798418) (lf 8191020979543525720078) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 1711436586065690684) (lf 8191327260602071187536) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14429659287) (lf 94564442800156) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 1022431474152505358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287299617) (lf 1153009475469443092) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 99517413499043) (lf 131953073193006) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248542909) (lf 1022418282294476848) (lf 17248542909) (lf 17248542909)) (node (lf 1958091) (lf 7010483408616565243930) (lf 1958091) (lf 1958091)) (lf 3424599))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 837764095133827116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12248998395249496195084) (lf 7305604284502109274124) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389566517) (lf 1153018272770555942) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 131950321729612) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1117005965339246668) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 6936696425724523053070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153061708850118846)) (node (node (lf 12416393367) (lf 1035926877187244060) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 1022405086409916438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13134604257418382426180) (lf 7969822183543728963604) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506477)) (node (node (lf 11745435815) (lf 113262180548666) (lf 11745435815) (lf 11745435815)) (node (lf 17248428193) (lf 140752723574840) (lf 17248428193) (lf 17248428193)) (node (lf 7315497005) (lf 6936804518712649908250) (lf 7315497005) (lf 7315497005)) (lf 3457381))) (node (node (node (lf 1384581) (lf 1015815) (lf 1384581) (lf 1384581)) (node (lf 105015240155303) (lf 810743598760230958) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606508239) (lf 7231862344203410636812) (lf 131406606508239) (lf 131406606508239)) (node (lf 16712130791) (lf 1153029268558086192) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 1117010364392734806) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 9371972923417646891086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1153024868229808142) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 18143888236557) (lf 131948912312348) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504349) (lf 140752723329050) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 1153040261795479572) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 1384615) (lf 1015884) (lf 1384615) (lf 1384615)) (node (lf 15369576645) (lf 1022435875420307518) (lf 15369576645) (lf 15369576645)) (node (lf 17114734831) (lf 6936714450018637217824) (lf 17114734831) (lf 17114734831)) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 16643981408) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 6936615359831718608908) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17248952557) (lf 7674692299359418548256) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 837765197128482862) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 8855274923874838855732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843418129) (lf 1153025967607234572) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114361) (lf 8191327249606954909756) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 13825064988) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 1022420478901846028) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701911) (lf 7969687075554907602964) (lf 69825498701911) (lf 69825498701911)) (lf 3326229)) (node (node (lf 2886000675) (lf 131952938975276) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 1022424878559035428) (lf 12819325103) (lf 12819325103)) (node (lf 909421) (lf 7674692293861860409366) (lf 909421) (lf 909421)) (lf 3391821))) (node (node (node (lf 303109) (lf 11678031918) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 139654620758136) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712329) (lf 1153002877862707212) (lf 1712329) (lf 1712329)) (node (lf 2023669) (lf 1153043561135718432) (lf 2023669) (lf 2023669))) (node (node (lf 9961448974183116652550) (lf 1116991672560844852) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8855234388183685070992) (lf 102261024456762) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443449493) (lf 6493929531958414721038) (lf 16443449493) (lf 16443449493)) (lf 69826438225983)) (node (node (lf 1677910037) (lf 1144008871808172060) (lf 1677910037) (lf 1677910037)) (node (lf 16711622837) (lf 720657310883774484) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457250336) (lf 7231862348601457147924) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819243169) (lf 1022431476434206768) (lf 12819243169) (lf 12819243169)) (node (lf 1663147) (lf 7969714100451206758426) (lf 1663147) (lf 1663147)) (lf 3277145))) (node (node (node (lf 335889) (lf 1106016) (lf 335889) (lf 335889)) (node (lf 8707709974640019669132) (lf 1080958476085723180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139655) (lf 6125039685380314759180) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114357) (lf 1153022670817132582) (lf 16712114357) (lf 16712114357))) (node (node (lf 5435957263) (lf 113258623926350) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 131948912312396) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 8191075022739054264334) (lf 135804250415303) (lf 135804250415303)) (lf 17249067257)) (node (node (lf 14563877013) (lf 102261024309276) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 1022431474689376278) (lf 105016045559979) (lf 105016045559979)) (node (lf 15906676901) (lf 7674692292762348781588) (lf 15906676901) (lf 15906676901)) (lf 3244337)) (node (node (lf 15503581351) (lf 126456320278586) (lf 15503581351) (lf 15503581351)) (node (lf 1153025970829394080) (lf 891816086956720188) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 131957302001836) (lf 7674692296060883664922) (lf 131957302001836) (lf 131957302001836)) (lf 3457383))) (node (node (node (lf 1646737) (lf 17046757502) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 9150422825756193669166) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 8191102043237306908684) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114783959) (lf 1153043562209460272) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 131950321729632) (lf 14027202705) (lf 14027202705)) (node (lf 12819308723) (lf 1144039658134208608) (lf 12819308723) (lf 12819308723)) (node (lf 12691792317210438467608) (lf 1153035863346249742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195149)) (node (node (lf 33537051025421) (lf 1117018059967332380) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 1022418281220735008) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175128805) (lf 1153006177068728342) (lf 16175128805) (lf 16175128805)) (lf 3162431)) (node (node (lf 12416589993) (lf 125358150811726) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 1022439174357893188) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911055) (lf 6936723457217891975200) (lf 16040911055) (lf 16040911055)) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 3959791659) (lf 139651802185806) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821732469624815622) (lf 999913473130086480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9372026984762097385646) (lf 6936768493214165762080) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1138699) (lf 94566926090284) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 927837187193028654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 8191147079233580695564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2039929) (lf 1153040264211398712) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1117018060839911524) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 9371981942711529554020) (lf 12416508055) (lf 12416508055)) (node (lf 16711885015) (lf 6789077440436839301140) (lf 16711885015) (lf 16711885015)) (lf 3162383)) (node (node (lf 10478020867438799962124) (lf 136347764326428) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107381) (lf 1022425977802244128) (lf 12685107381) (lf 12685107381)) (node (lf 16712081637) (lf 7969714098252183502870) (lf 16712081637) (lf 16712081637)) (lf 3178821))) (node (node (node (lf 1335431) (lf 1089564) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 136354743648356) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 5903624713299868942348) (lf 5973286983) (lf 5973286983)) (node (lf 132507057660081) (lf 7305793446681575456800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 42334217805837) (lf 95666437881902) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 1080962874132234292) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595473) (lf 1153043559793541132) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445854497302812229816) (lf 7969885260326791331908) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147925139) (lf 16107044892) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 140752723214348) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 6789122476433113088020) (lf 17114587351) (lf 17114587351)) (lf 3293463)) (node (node (lf 8338730055520019054755) (lf 102266258800686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 1022418281623388198) (lf 12819325103) (lf 12819325103)) (node (lf 614443) (lf 8191291199919214952470) (lf 614443) (lf 614443)) (lf 3457359))) (node (node (node (lf 1613957) (lf 12483354682) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 783720899605282860) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695947) (lf 1153003977374351372) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 6936804524210208047140) (lf 1859763) (lf 1859763))) (node (node (lf 113811198713999) (lf 1026922978548154426) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170915) (lf 1080966172667281466) (lf 12148170915) (lf 12148170915)) (node (lf 134154915709076) (lf 1153003977508569102) (lf 134154915709076) (lf 134154915709076)) (lf 115457101795695841518534718)) (node (node (lf 3825410069) (lf 1026916379263352860) (lf 3825410069) (lf 3825410069)) (node (lf 136901614280873) (lf 1022420479438716948) (lf 136901614280873) (lf 136901614280873)) (node (lf 811075) (lf 1153012774004375572) (lf 811075) (lf 811075)) (lf 3211559)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (node (lf 17248526521) (lf 846777891659677752) (lf 17248526521) (lf 17248526521)) (node (lf 7584194637) (lf 6789149501329412243482) (lf 7584194637) (lf 7584194637)) (lf 3375457))) (node (node (node (lf 1106053) (lf 16107044871) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 94566322274348) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 7231844329804901122060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523817079) (lf 1153040263003439142) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 1117005966346223694) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 963883576398102606) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 1153012773601722382) (lf 135804653068439) (lf 135804653068439)) (lf 3195139)) (node (node (lf 1269787) (lf 125351037075484) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 1022418280818081818) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 3825541159) (lf 13825065036) (lf 3825541159) (lf 3825541159)) (node (lf 1017924579749298371) (lf 1022435875286089788) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7584210991) (lf 7674737332057157451802) (lf 7584210991) (lf 7584210991)) (lf 3375473)))) (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 131955757547606) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 1022439175700070488) (lf 118211393151171) (lf 118211393151171)) (node (lf 13577312605488510795824) (lf 1153018272367902752) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 1026915281966759980) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1144009971320225838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1153022669072302092) (lf 1712209) (lf 1712209)) (node (lf 1693419988130136120) (lf 7674728343549600366652) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10134659219) (lf 126452763689062) (lf 10134659219) (lf 10134659219)) (node (lf 12819259543) (lf 9372063008604333998182) (lf 12819259543) (lf 12819259543)) (node (lf 1117012018962432152) (lf 6125012668180596998164) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293455)) (node (node (lf 53328528777233) (lf 102266124582956) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916332548268) (lf 140752723378208) (lf 103916332548268) (lf 103916332548268)) (node (lf 16712081577) (lf 7231871356900223533078) (lf 16712081577) (lf 16712081577)) (lf 3342661))) (node (node (node (lf 1597579) (lf 98959536390151) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 136354877866086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 6789068428839538032652) (lf 13490512069) (lf 13490512069)) (node (lf 141303419117745) (lf 1153029267484344352) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 81000834017453136398098436) (lf 98964972601396) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686313) (lf 1080962874132398132) (lf 11879686313) (lf 11879686313)) (node (lf 131955422773392) (lf 6936642382528994508814) (lf 131955422773392) (lf 131955422773392)) (node (lf 1711436586065756268) (lf 1153035867104346182) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10256777027746147745798) (lf 783720896249823260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405189058262892568) (lf 1022420479036063758) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 53332690018385) (lf 7674566191972782178324) (lf 53332690018385) (lf 53332690018385)) (lf 3277083)) (node (node (lf 88253503491431971867082756) (lf 11677728814) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341497) (lf 1022425978204897318) (lf 12819341497) (lf 12819341497)) (node (lf 1941707) (lf 6493974574551758274586) (lf 1941707) (lf 1941707)) (lf 3260753))) (node (node (node (lf 581639) (lf 14362001413) (lf 581639) (lf 581639)) (node (lf 130304812884133) (lf 810742499248603180) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 6789095450437302304780) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121131109) (lf 8191201135623248773156) (lf 8121131109) (lf 8121131109))) (node (node (lf 7600842263877932630150) (lf 8926265420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 1144016568390221882) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 7010456380421731205134) (lf 52232775720983) (lf 52232775720983)) (lf 140204310388959)) (node (node (lf 5973155865) (lf 98961147199516) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1022439171136667668) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 1153018271562596372) (lf 1859779) (lf 1859779)) (lf 3326247)) (node (node (lf 10847144904496058220550) (lf 12080611380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12416589985) (lf 1022425979412856888) (lf 12416589985) (lf 12416589985)) (node (lf 7315693613) (lf 6936768489915630878746) (lf 7315693613) (lf 7315693613)) (lf 3514795))) (node (node (node (lf 1646727) (lf 16644104312) (lf 1646727) (lf 1646727)) (node (lf 25841409253391) (lf 6862999539014284247086) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945543) (lf 8191075021639542636556) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523800663) (lf 1153024870511509552) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456911) (lf 1026938371710943318) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1080977167783559246) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101206) (lf 6936804512115580141582) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3383707)) (node (node (lf 12550627467) (lf 1035945568885194780) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 1022425977399590938) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911047) (lf 1153030366190682132) (lf 16040911047) (lf 16040911047)) (lf 3309881)) (node (node (lf 11342766245) (lf 15435874380) (lf 11342766245) (lf 11342766245)) (node (lf 11953940559313576148996) (lf 140752723607612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523735087) (lf 6125057710773940551712) (lf 8523735087) (lf 8523735087)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 15301640288) (lf 12550791339) (lf 12550791339)) (node (lf 7896134315035445444742) (lf 6051171644292049518604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141303419363537) (lf 1153022670414479392) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403045515) (lf 94566926483500) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 837768491838160948) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 8191201122429109239820) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130745) (lf 7969930291925018607676) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 12080021532) (lf 12013723795) (lf 12013723795)) (node (lf 16577454231) (lf 1022413881831981068) (lf 16577454231) (lf 16577454231)) (node (lf 14899822746) (lf 7010456383720266088468) (lf 14899822746) (lf 14899822746)) (lf 3227925)) (node (node (lf 10625756950164750401552) (lf 11543511084) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 174830805049402) (lf 846766896543399972) (lf 174830805049402) (lf 174830805049402)) (node (lf 1117019166727536808) (lf 6936804516513626652694) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 9060483100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 16107143280) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399365) (lf 7674512144379207122956) (lf 14027399365) (lf 14027399365)) (node (lf 958515) (lf 8191291205416773091360) (lf 958515) (lf 958515))) (node (node (lf 94567463469188) (lf 1026919680013271092) (lf 94567463469188) (lf 94567463469188)) (node (lf 132503030833297) (lf 1080962874937835572) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777861) (lf 1153002877996924942) (lf 1777861) (lf 1777861)) (node (lf 14020088513050675347516) (lf 1153040265822011472) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642899) (lf 1035922479140667420) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 1022435872199081998) (lf 1515701) (lf 1515701)) (node (lf 1585320401457315920) (lf 6493992585651732906004) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244321)) (node (node (lf 125906229436579) (lf 136351119769646) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819308721) (lf 846773493613166640) (lf 12819308721) (lf 12819308721)) (node (lf 1958059) (lf 7231844337501482516506) (lf 1958059) (lf 1958059)) (lf 3178841))) (node (node (node (lf 1630343) (lf 786437) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 837764097012875308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386380) (lf 7674539165976971395084) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852564533) (lf 6936804525309719674918) (lf 7852564533) (lf 7852564533))) (node (node (lf 1140973581) (lf 136348368306252) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 1144027563506122828) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 7305631307199385174030) (lf 122610110881991) (lf 122610110881991)) (lf 1153061708849987774)) (node (node (lf 14563877015) (lf 1080962874132037660) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 846759199962005526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13134604257418382426148) (lf 8191183112428646236180) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522861)) (node (node (lf 11745419427) (lf 117660227125306) (lf 11745419427) (lf 11745419427)) (node (lf 855787295642878112) (lf 855787289937690684) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16175177957) (lf 1153022670011826202) (lf 16175177957) (lf 16175177957)) (lf 3506533))) (node (node (node (lf 1646725) (lf 1106044) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 837765193303277614) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945487) (lf 7674584201973245181964) (lf 122609573945487) (lf 122609573945487)) (node (lf 16712130775) (lf 1153030368069730352) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940557) (lf 117656670666838) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 9371981930616901648462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 1153025967741452302) (lf 53332287348809) (lf 53332287348809)) (lf 3260681)) (node (node (lf 33537319477275) (lf 8322285596) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860085) (lf 1022407286104293408) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 1153043560330412052) (lf 15503777959) (lf 15503777959)) (lf 3440955)) (node (node (lf 11879653541) (lf 17046683724) (lf 11879653541) (lf 11879653541)) (node (lf 1026930679425286276) (lf 1022425980218163268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194319) (lf 1153011675298037792) (lf 16175194319) (lf 16175194319)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 1015904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489704943750) (lf 7010402336126691033100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177937) (lf 7969840204539308245024) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624369291) (lf 837765197262700590) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795126800) (lf 837768495059386420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192777) (lf 8191237151226128269324) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018073) (lf 1153040264479834172) (lf 17249018073) (lf 17249018073))) (node (node (lf 83417800140907063963435012) (lf 14362001436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974287270038) (lf 1022424876948422668) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825498701903) (lf 1153006176934510612) (lf 69825498701903) (lf 69825498701903)) (lf 3162391)) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1022431475628900388) (lf 17114325179) (lf 17114325179)) (node (lf 893003) (lf 1153024868766679062) (lf 893003) (lf 893003)) (lf 3457357))) (node (node (node (lf 565253) (lf 11678048302) (lf 565253) (lf 565253)) (node (lf 103915460059277) (lf 17046683772) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777865) (lf 5682272791614206427148) (lf 1777865) (lf 1777865)) (node (lf 2007267) (lf 6936723459416915230756) (lf 2007267) (lf 2007267))) (node (node (lf 9961593089371192508422) (lf 98964972994612) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1080966172667117626) (lf 1466419) (lf 1466419)) (node (lf 2007237) (lf 6936651389728249266190) (lf 2007237) (lf 2007237)) (lf 14093884496544902529118)) (node (node (lf 2214797335) (lf 810743593928343580) (lf 2214797335) (lf 2214797335)) (node (lf 1515689) (lf 1022405086275698708) (lf 1515689) (lf 1515689)) (node (lf 1585320401054597152) (lf 7674584206371291693076) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 12080218164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248542897) (lf 1022435874480783408) (lf 17248542897) (lf 17248542897)) (node (lf 1071986468854513834) (lf 1153009475872096282) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3293529))) (node (node (node (lf 335897) (lf 15301910628) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 1116987273641558060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 6493974566855176880140) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007269) (lf 7674692302657953431590) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 1026933973664432206) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 8322285644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1153009475066789902) (lf 119311441649815) (lf 119311441649815)) (lf 17249067249)) (node (node (lf 12416458905) (lf 1080966172666970140) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1022435872735952918) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443547813) (lf 7969840197942238478356) (lf 16443547813) (lf 16443547813)) (lf 3260721)) (node (node (lf 8486285992611741450374) (lf 131953878499386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153025970560958624) (lf 1022425979681292348) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1957999) (lf 7969840201240773361690) (lf 1957999) (lf 1957999)) (lf 3359083))) (node (node (node (lf 1384601) (lf 783720902088310828) (lf 1384601) (lf 1384601)) (node (lf 96218744414351) (lf 837765196524503086) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 1153012773467504652) (lf 122609439662223) (lf 122609439662223)) (node (lf 2089207) (lf 7674692312553558081592) (lf 2089207) (lf 2089207))) (node (node (lf 7674638256168252850316) (lf 131948912312327) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416606359) (lf 126452159529056) (lf 12416606359) (lf 12416606359)) (node (lf 12691900403601495359512) (lf 8191327224318187470862) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244301)) (node (node (lf 18143888187405) (lf 1144039658134208540) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 846764697520144416) (lf 33538661785629) (lf 33538661785629)) (node (lf 16711999717) (lf 6125039690877872898070) (lf 16711999717) (lf 16711999717)) (lf 3244351)) (node (node (lf 1450153) (lf 126457662455886) (lf 1450153) (lf 1450153)) (node (lf 56630151012419) (lf 140752723673156) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911023) (lf 7010510433512864399392) (lf 16040911023) (lf 16040911023)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 14362083414) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821735768226848774) (lf 1022439175163199568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974385) (lf 7674638256163890004000) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 927836090164428844) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 8855401021365870575662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 1153018271025725452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1693419988264583256) (lf 1153043562746331192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422740499) (lf 125353252061284) (lf 3422740499) (lf 3422740499)) (node (lf 16577405095) (lf 9372026978707803340900) (lf 16577405095) (lf 16577405095)) (node (lf 14564384921) (lf 6936651393026784149524) (lf 14564384921) (lf 14564384921)) (lf 3211535)) (node (node (lf 10478020865789331144716) (lf 139646433460252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685107373) (lf 1022431475360464928) (lf 12685107373) (lf 12685107373)) (node (lf 16175112393) (lf 1153009475603660822) (lf 16175112393) (lf 16175112393)) (lf 3195205))) (node (node (node (lf 1597575) (lf 229383) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 15301836900) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 6051198665889813790732) (lf 5436416069) (lf 5436416069)) (node (lf 17248952529) (lf 7674728328156437577760) (lf 17248952529) (lf 17248952529))) (node (node (lf 80999653353768227677749252) (lf 1026916381478387758) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702697) (lf 927840485727911988) (lf 11879702697) (lf 11879702697)) (node (lf 131955422773448) (lf 5903624714399380570126) (lf 131955422773448) (lf 131955422773448)) (node (lf 1024123) (lf 1153030369411907652) (lf 1024123) (lf 1024123))) (node (node (lf 12147957909) (lf 16643981340) (lf 12147957909) (lf 12147957909)) (node (lf 66524279119913) (lf 1022405085873045518) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587343) (lf 6936696429023057936404) (lf 17114587343) (lf 17114587343)) (lf 3326231)) (node (node (lf 1351717) (lf 11677564974) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 846767996055027750) (lf 17114325179) (lf 17114325179)) (node (lf 109412288176133264657432618) (lf 1153035863883120662) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178833))) (node (node (node (lf 122887) (lf 1089612) (lf 122887) (lf 122887)) (node (lf 130304812916909) (lf 9150368781461153497132) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 5903651734897633214476) (lf 13893197963) (lf 13893197963)) (node (lf 135256306630834) (lf 7674674287159932289060) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 113811198697611) (lf 1116994971095728186) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170899) (lf 102262903668794) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 5903651735997144842254) (lf 1761367) (lf 1761367)) (lf 141304358953183)) (node (node (lf 5972893717) (lf 1116988373152940060) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280857) (lf 1022421578950361108) (lf 136901614280857) (lf 136901614280857)) (node (lf 811043) (lf 6789194534027151147028) (lf 811043) (lf 811043)) (lf 3227943)) (node (node (lf 56628003266595) (lf 126455917625396) (lf 56628003266595) (lf 56628003266595)) (node (lf 12685025441) (lf 1022420481854636088) (lf 12685025441) (lf 12685025441)) (node (lf 7584194605) (lf 6936723453919357091866) (lf 7584194605) (lf 7584194605)) (lf 3408225))) (node (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1144008871808598060) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 7305631306099873546252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147495) (lf 6936804530807277813808) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 113258624155726) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 8855401038958056620110) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 7674638246268285353998) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 32437539397651) (lf 113256140750876) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844221082) (lf 846761398985261082) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13208400242012121219142) (lf 8191237155624174780436) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211577)) (node (node (lf 3288670245) (lf 14362001484) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 999902478013808700) (lf 1613893) (lf 1613893)) (node (lf 8523735143) (lf 1153035864151556122) (lf 8523735143) (lf 8523735143)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 136353804124246) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 140752723837016) (lf 127007486173379) (lf 127007486173379)) (node (lf 17248952559) (lf 6936804522011184791584) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9150611976940543574062) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 7010609501709550452748) (lf 53331750412365) (lf 53331750412365)) (node (lf 17249018103) (lf 7969876248729490063420) (lf 17249018103) (lf 17249018103))) (node (node (lf 10403094675) (lf 131950321827952) (lf 10403094675) (lf 10403094675)) (node (lf 12013854871) (lf 1022398488668962828) (lf 12013854871) (lf 12013854871)) (node (lf 1827019) (lf 6493947549655459119124) (lf 1827019) (lf 1827019)) (lf 3326223)) (node (node (lf 1297054836503805968) (lf 11543347244) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564735) (lf 1022408385884373028) (lf 1564735) (lf 1564735)) (node (lf 1117024664420122824) (lf 7305658333195195957270) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3162439))) (node (node (node (lf 1335443) (lf 98965106622492) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 15436054630) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 6936642381429482881036) (lf 14027399367) (lf 14027399367)) (node (lf 9445818464107209818288) (lf 7674737335355692335136) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 95117487743115) (lf 927840488210939956) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030833321) (lf 98964368785460) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360086160) (lf 7010429358823966933006) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 14020088513050675347516) (lf 8191327255104513048646) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1252047977019793414) (lf 810742494416699420) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 11511308765289616048152) (lf 1022424877082640398) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690018337) (lf 7969714097152671875092) (lf 53332690018337) (lf 53332690018337)) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 125356003328046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819341489) (lf 1022431475763118118) (lf 12819341489) (lf 12819341489)) (node (lf 1941675) (lf 6789122479731647971354) (lf 1941675) (lf 1941675)) (lf 3342673))) (node (node (node (lf 1171591) (lf 14362386518) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 6936669403027247153164) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121131061) (lf 1153024869706203172) (lf 8121131061) (lf 8121131061))) (node (node (lf 927837190414786694) (lf 125353251864652) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824099) (lf 963883575726948428) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1153006176531857422) (lf 48934106488855) (lf 48934106488855)) (lf 140204310257855)) (node (node (lf 10268893333) (lf 98962489376796) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 140747421278228) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859747) (lf 6936804515414115024916) (lf 1859747) (lf 1859747)) (lf 3375405)) (node (node (lf 10847144907794593103878) (lf 139650057355316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17248493745) (lf 1022431476971077688) (lf 17248493745) (lf 17248493745)) (node (lf 8389501005) (lf 7969786158045244817434) (lf 8389501005) (lf 8389501005)) (lf 3375461))) (node (node (node (lf 1187973) (lf 1015813) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 810743595539005486) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 1153009474932572172) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986798679) (lf 1153025970023153712) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940559) (lf 1035945570965700694) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 113258019946574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270018969750) (lf 7305739393590442262542) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178761)) (node (node (lf 102264984453258) (lf 125351037239324) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 1022431474957811738) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 8191291198819703324692) (lf 16040911015) (lf 16040911015)) (lf 3326265)) (node (node (lf 11879653543) (lf 16107044940) (lf 11879653543) (lf 11879653543)) (node (lf 11953940561512800755716) (lf 1022424880303865918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449731119) (lf 6493992592248802672672) (lf 7449731119) (lf 7449731119)) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 11745452171) (lf 15435874400) (lf 11745452171) (lf 11745452171)) (node (lf 8486430125394151096454) (lf 6124958620587021942796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141303419363505) (lf 7010609512704666730528) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11476787339) (lf 1144008872278605868) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 7600896326860307644468) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395977) (lf 1153024868095590412) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956283609) (lf 8191291220809935880252) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013756563) (lf 12482723868) (lf 12013756563) (lf 12013756563)) (node (lf 16577257623) (lf 1022418279878557708) (lf 16577257623) (lf 16577257623)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 10805772432) (lf 125355869110316) (lf 10805772432) (lf 10805772432)) (node (lf 174830805049390) (lf 1022420480512458788) (lf 174830805049390) (lf 174830805049390)) (node (lf 1117024664419893416) (lf 7969822184643240591382) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3293511))) (node (node (node (lf 106501) (lf 11543814188) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 139654083887216) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646789) (lf 7969660049559096819724) (lf 1646789) (lf 1646789)) (node (lf 974899) (lf 1153035864554209312) (lf 974899) (lf 974899))) (node (node (lf 94567664820356) (lf 1035926879268028468) (lf 94567664820356) (lf 94567664820356)) (node (lf 16174686377) (lf 1144013269855338548) (lf 16174686377) (lf 16174686377)) (node (lf 2007257) (lf 5903633721598635327502) (lf 2007257) (lf 2007257)) (node (lf 2089087) (lf 1153043564356943952) (lf 2089087) (lf 2089087))) (node (node (lf 963853893275631750) (lf 1116987273641295900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 140752723230734) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738332016672) (lf 6789140490831622602772) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277089)) (node (node (lf 99517413531813) (lf 11677958190) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819308705) (lf 1022420481317765168) (lf 12819308705) (lf 12819308705)) (node (lf 1859787) (lf 7305631313796454940698) (lf 1859787) (lf 1859787)) (lf 3211609))) (node (node (node (lf 204807) (lf 1089632) (lf 204807) (lf 204807)) (node (lf 8707655931444491223180) (lf 9371783753541599313964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531337228) (lf 7969687071156861091852) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16712114405) (lf 7674674288259443916838) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214731791) (lf 8926494796) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 1080981565829988428) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 7674566188674247294990) (lf 135804653084887) (lf 135804653084887)) (lf 1148553160883421374)) (node (node (lf 10805780629) (lf 98964368424988) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 1022424877619511318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076771388835266596) (lf 1153022669609173012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178801)) (node (node (lf 127005338427555) (lf 12483035194) (lf 127005338427555) (lf 127005338427555)) (node (lf 1153025970829459632) (lf 882808887701962812) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 16175177901) (lf 7010609509406131847194) (lf 16175177901) (lf 16175177901)) (lf 3359079))) (node (node (node (lf 1253521) (lf 17046741118) (lf 1253521) (lf 1253521)) (node (lf 131403519221927) (lf 837765194645454894) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 1153011673955860492) (lf 131405666967695) (lf 131405666967695)) (node (lf 2040055) (lf 1153035865627951152) (lf 2040055) (lf 2040055))) (node (node (lf 11879587985) (lf 1144031962157006934) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 9372026966613175435342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 7305793436785970806798) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 15944730714125) (lf 1035953265466703900) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 1022408385615937568) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143297191) (lf 5903651740395191353366) (lf 131407143297191) (lf 131407143297191)) (lf 3473723)) (node (node (lf 12416524453) (lf 117661569302606) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 1022431477776384068) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 6494001599448057430048) (lf 16175194287) (lf 16175194287)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 17046683744) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7674485122781442850828) (lf 1646665) (lf 1646665)) (node (lf 16175177905) (lf 8191201133424225517600) (lf 16175177905) (lf 16175177905))) (node (node (lf 7453250302387237781643) (lf 927837189676056622) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 9371783757939645825076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553310987325458780586000) (lf 8191291194421656813580) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018041) (lf 1153043563014766652) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182728842672787832836) (lf 786460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986675349635222) (lf 1022431474018287628) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364418639) (lf 6051252713483388846100) (lf 69825364418639) (lf 69825364418639)) (lf 3211543)) (node (node (lf 11476967587) (lf 11543740460) (lf 11476967587) (lf 11476967587)) (node (lf 1564847) (lf 1022435873675477028) (lf 1564847) (lf 1564847)) (node (lf 892971) (lf 7305793441184017317910) (lf 892971) (lf 892971)) (lf 3490125))) (node (node (node (lf 1155205) (lf 12080685108) (lf 1155205) (lf 1155205)) (node (lf 103915728511141) (lf 6641611587432091074604) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 5903633720499123699724) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 6789194542823244169252) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723237347941498886) (lf 1144013270325116980) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 927843784262795322) (lf 3959857203) (lf 3959857203)) (node (lf 1613973) (lf 7231799294908138962958) (lf 1613973) (lf 1613973)) (lf 14093884496544902529086)) (node (node (lf 3825410071) (lf 837765192095219740) (lf 3825410071) (lf 3825410071)) (node (lf 1515673) (lf 1022407285298987028) (lf 1515673) (lf 1515673)) (node (lf 1859683) (lf 6789149498030877360148) (lf 1859683) (lf 1859683)) (lf 3260709)) (node (node (lf 8412526037914533249156) (lf 113261777895476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248542881) (lf 140749300326448) (lf 17248542881) (lf 17248542881)) (node (lf 1941613) (lf 6789140494130157486106) (lf 1941613) (lf 1941613)) (lf 3342681))) (node (node (node (lf 598041) (lf 15436128358) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 94566322110508) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 6789122472035066576908) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443547829) (lf 1153024869840420902) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 1035941173053407310) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 139646433230924) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 7305649321597894688782) (lf 135804250415255) (lf 135804250415255)) (lf 17249018097)) (node (node (lf 14563942553) (lf 1144016568389681180) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 1022439171270885398) (lf 103916399648923) (lf 103916399648923)) (node (lf 15369543845) (lf 8191201126827155750932) (lf 15369543845) (lf 15369543845)) (lf 3309873)) (node (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (node (lf 1153024871049330848) (lf 936852083230507068) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 7584211047) (lf 1153024869035114522) (lf 7584211047) (lf 7584211047)) (lf 3391851))) (node (node (node (lf 1646745) (lf 810742499852582956) (lf 1646745) (lf 1646745)) (node (lf 105015105904783) (lf 927837185985052718) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491791) (lf 6936768482219049484300) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577781975) (lf 8191201146618365050936) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 8926494816) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 131949717749856) (lf 12819308711) (lf 12819308711)) (node (lf 103972048137830297584074776) (lf 1153040261392826382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260685)) (node (node (lf 33537319477269) (lf 1117019159478976540) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810925) (lf 1022420480244023328) (lf 68723570810925) (lf 68723570810925)) (node (lf 16712081639) (lf 6493974572352735019030) (lf 16712081639) (lf 16712081639)) (lf 3309887)) (node (node (lf 1515689) (lf 131955220676686) (lf 1515689) (lf 1515689)) (node (lf 56630687948871) (lf 1022435875957178438) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718415) (lf 7969741125347505913888) (lf 17114718415) (lf 17114718415)) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 3959775267) (lf 125358687682646) (lf 3959775267) (lf 3959775267)) (node (lf 118211393167559) (lf 140751447810128) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657386792662171728) (lf 7969786161343779700768) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812045835) (lf 963864887183458348) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 1080959575597514798) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 6936804511016068513804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693419988264583224) (lf 7674701321951836094524) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5570224147) (lf 1144039658604183652) (lf 5570224147) (lf 5570224147)) (node (lf 16577405079) (lf 9372063007504822370404) (lf 16577405079) (lf 16577405079)) (node (lf 16711885001) (lf 1153003977911222292) (lf 16711885001) (lf 16711885001)) (lf 3244303)) (node (node (lf 1318945) (lf 95669054717996) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1022435873407041568) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175112361) (lf 6125057705276382412822) (lf 16175112361) (lf 16175112361)) (lf 3227973))) (node (node (node (lf 1204363) (lf 1105948) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 139653278580836) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 6124985642184786214924) (lf 5973286981) (lf 5973286981)) (node (lf 17248952497) (lf 7969876233336327274528) (lf 17248952497) (lf 17248952497))) (node (node (lf 81000833945388945089052676) (lf 1144009971790233646) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 8855364995867386429492) (lf 11879702673) (lf 11879702673)) (node (lf 114912791167120) (lf 6051198666989325418510) (lf 114912791167120) (lf 114912791167120)) (node (lf 1040507) (lf 1153035866970128452) (lf 1040507) (lf 1040507))) (node (node (lf 810731505810817156) (lf 1015836) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119897) (lf 1022413881966198798) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202699579599) (lf 7010483405318030360596) (lf 140202699579599) (lf 140202699579599)) (lf 3162395)) (node (node (lf 55528357437477) (lf 113261375242286) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551866543) (lf 1022420480646676518) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958125) (lf 1153040261929697302) (lf 1958125) (lf 1958125)) (lf 3211601))) (node (node (node (lf 188423) (lf 13825515598) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 9371729710346070769708) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663171) (lf 6125012663782550487052) (lf 1663171) (lf 1663171)) (node (lf 2007157) (lf 7674692301558441803812) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 1144016568860000314) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1532083) (lf 9371972912422530613306) (lf 1532083) (lf 1532083)) (node (lf 48934106587207) (lf 6125012664882062114830) (lf 48934106587207) (lf 48934106587207)) (lf 141304358887647)) (node (node (lf 3825475609) (lf 95665833492508) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 1022424877485293588) (lf 16711622825) (lf 16711622825)) (node (lf 1876195) (lf 6936768486617095995412) (lf 1876195) (lf 1876195)) (lf 3260711)) (node (node (lf 10846892702916925472774) (lf 131953475846196) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17248526513) (lf 1022421581366280248) (lf 17248526513) (lf 17248526513)) (node (lf 8389501029) (lf 7010510430214329516058) (lf 8389501029) (lf 8389501029)) (lf 3473761))) (node (node (node (lf 1253511) (lf 16644087928) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 9371972904725949218860) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 7674566187574735667212) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147479) (lf 1153022671488221232) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 113258758373454) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 1026933971449806926) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101254) (lf 7969786151448175050766) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3416479)) (node (node (lf 1270030489893355530) (lf 1080977167783411740) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 855787295844155546) (lf 1022420479841370138) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 13208400242012121219110) (lf 7674737328758622568468) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227961)) (node (node (lf 3825541157) (lf 786508) (lf 3825541157) (lf 3825541157)) (node (lf 55530505183301) (lf 1022439173821022268) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927759) (lf 1153040262198132762) (lf 7449927759) (lf 7449927759)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 11611234443) (lf 14362312790) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044291) (lf 140752723886174) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194321) (lf 7969822190140798730272) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476770955) (lf 1080958477495304236) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 9371972905825460846638) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434573) (lf 7674692288364302270476) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956299993) (lf 1153029269363392572) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013707411) (lf 11543085084) (lf 12013707411) (lf 12013707411)) (node (lf 12819161239) (lf 1022401787203895308) (lf 12819161239) (lf 12819161239)) (node (lf 1826971) (lf 6789095454835348815892) (lf 1826971) (lf 1826971)) (lf 3178773)) (node (node (lf 10625756950164750401552) (lf 113261241024556) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 1022413883442593828) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117024664420122792) (lf 7674593214670058078230) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3211591))) (node (node (node (lf 1597587) (lf 6442680325) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 139653412798566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 7010429357724455305228) (lf 14564270279) (lf 14564270279)) (node (lf 974965) (lf 8191246169420499304480) (lf 974965) (lf 974965))) (node (node (lf 774698310208405636) (lf 963869285229969460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 1144013269855109172) (lf 11879686289) (lf 11879686289)) (node (lf 131955422724240) (lf 7305577264003856629774) (lf 131955422724240) (lf 131955422724240)) (node (lf 1711436586065756220) (lf 1153043563685855302) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10268893331) (lf 94563100622876) (lf 10268893331) (lf 10268893331)) (node (lf 1405189058262794264) (lf 1022425976594284558) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332689952801) (lf 8191075026037589147668) (lf 53332689952801) (lf 53332689952801)) (lf 3178785)) (node (node (lf 88255274414891845003001860) (lf 126455514972206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819341473) (lf 140752723427366) (lf 12819341473) (lf 12819341473)) (node (lf 1958115) (lf 6936696432321592819738) (lf 1958115) (lf 1958115)) (lf 3342675))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 837764093791649836) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386436) (lf 7010456379322219577356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389566565) (lf 1153035864822644772) (lf 8389566565) (lf 8389566565))) (node (node (lf 927837190347636870) (lf 126452763508812) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824083) (lf 1026933971449659468) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 6493974567954688507918) (lf 52232641372183) (lf 52232641372183)) (lf 1153061708850118878)) (node (node (lf 10805780631) (lf 1026919677798285340) (lf 10805780631) (lf 10805780631)) (node (lf 34638576050203) (lf 140752723279892) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 7674674278363839266836) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 11342766243) (lf 12482871354) (lf 11342766243) (lf 11342766243)) (node (lf 17248493729) (lf 1022435875017654328) (lf 17248493729) (lf 17248493729)) (node (lf 8389500973) (lf 1153018271965249562) (lf 8389500973) (lf 8389500973)) (lf 3424613))) (node (node (node (lf 1253509) (lf 1089660) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 9150395804158429397038) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 6936714439023520940044) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114800375) (lf 7305793455477668479024) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 1117010364258517078) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1144027563506270286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 7674692289463813898254) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211529)) (node (node (lf 18143888236565) (lf 126450683084828) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504365) (lf 1022435873004388378) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577781959) (lf 1153035863748902932) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 12416524455) (lf 16643981388) (lf 12416524455) (lf 12416524455)) (node (lf 15369543875) (lf 1022431477373730878) (lf 15369543875) (lf 15369543875)) (node (lf 16175194343) (lf 6789140497428692369440) (lf 16175194343) (lf 16175194343)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 16107044960) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 6493893502061884063756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507191877809) (lf 7231970441589584003104) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624270987) (lf 810743599364210734) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 837768493180338228) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 7674701295563557027852) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712114393) (lf 1153035866433257532) (lf 16712114393) (lf 16712114393))) (node (node (lf 801725406134829203) (lf 622620) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 855785096216887446) (lf 846753702403866636) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690001999) (lf 7674539170375017906196) (lf 53332690001999) (lf 53332690001999)) (lf 3293461)) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 1564859) (lf 1022421580024102948) (lf 1564859) (lf 1564859)) (node (lf 1117024664285675688) (lf 1153022669743390742) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3342663))) (node (node (node (lf 172037) (lf 11543830572) (lf 172037) (lf 172037)) (node (lf 103915460059301) (lf 16644014200) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 8191020978444014092300) (lf 14564335817) (lf 14564335817)) (node (lf 111830139851395718072385586) (lf 1153040262600785952) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171471) (lf 1080962875541815348) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 927843783054819386) (lf 16174686353) (lf 16174686353)) (node (lf 1777813) (lf 6124994650483552600078) (lf 1777813) (lf 1777813)) (node (lf 69826975096895) (lf 1153043564893814872) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1253401) (lf 94566321848348) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1022401787740766228) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315872) (lf 6936714443421567451156) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178789)) (node (node (lf 125906229502117) (lf 139649654702126) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248542905) (lf 1022424879364341808) (lf 17248542905) (lf 17248542905)) (node (lf 1859755) (lf 7674566195271317061658) (lf 1859755) (lf 1859755)) (lf 3227993))) (node (node (node (lf 204805) (lf 786439) (lf 204805) (lf 204805)) (node (lf 8707709976289488486540) (lf 94564443062316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1153006176397639692) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 7969822193439333613606) (lf 2040053) (lf 2040053))) (node (node (lf 3288473615) (lf 963883579015348302) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 125351037239372) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 7969714093854136991758) (lf 122610110881943) (lf 122610110881943)) (lf 141304358969585)) (node (node (lf 12416393365) (lf 1144013269854748700) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 1022425977131155478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906676933) (lf 7010609506107596963860) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 15503515811) (lf 125356808634426) (lf 15503515811) (lf 15503515811)) (node (lf 1153025970829459616) (lf 1022424880169648188) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 15906676909) (lf 7231970438291049119770) (lf 15906676909) (lf 15906676909)) (lf 3424615))) (node (node (node (lf 1384593) (lf 17046683655) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 8412553062806469427246) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439694991) (lf 7010510422517748121612) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114783975) (lf 1153040263674527792) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 126452763508832) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 1080989262411497568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769417) (lf 1153030365788028942) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 33537051025429) (lf 1080989262411497500) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 1022413883174158368) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 6936669408524805292054) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 1384613) (lf 13825212494) (lf 1384613) (lf 1384613)) (node (lf 56630151028807) (lf 1022435875822960708) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718439) (lf 6789149504627947126816) (lf 17114718439) (lf 17114718439)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 139646903238663) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 126459138850916) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 1152999579327774732) (lf 4899528773) (lf 4899528773)) (node (lf 141303419347153) (lf 1153024869437767712) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15944059559947) (lf 963865986695086126) (lf 15944059559947) (lf 15944059559947)) (node (lf 11216124826914660876304) (lf 927840484519936052) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461298454544) (lf 1153035863212032012) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303956054201) (lf 1153035866567475262) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182836929063844724740) (lf 15301640220) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974287171734) (lf 1022435872064864268) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1576312652513853518) (lf 6125039689778361270292) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3227927)) (node (node (lf 12013838499) (lf 139649520484396) (lf 12013838499) (lf 12013838499)) (node (lf 2089151) (lf 140752723410980) (lf 2089151) (lf 2089151)) (node (lf 909387) (lf 7674728322658879438870) (lf 909387) (lf 909387)) (lf 3408207))) (node (node (node (lf 1220741) (lf 12080701492) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 6862972516317008347180) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 6124994649384040972300) (lf 5302231115) (lf 5302231115)) (node (lf 2023651) (lf 6936768495413189017636) (lf 2023651) (lf 2023651))) (node (node (lf 9961593105863934074886) (lf 102263507484730) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1482931) (lf 8855364999165921312826) (lf 1482931) (lf 1482931)) (node (lf 2007189) (lf 7305586271203111387150) (lf 2007189) (lf 2007189)) (lf 14093884496544902398014)) (node (node (lf 5972893719) (lf 95662612267036) (lf 5972893719) (lf 5972893719)) (node (lf 2039993) (lf 1022418280415428628) (lf 2039993) (lf 2039993)) (node (lf 827491) (lf 6936723450620822208532) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685090993) (lf 140752723509296) (lf 12685090993) (lf 12685090993)) (node (lf 7584194661) (lf 6936714446720102334490) (lf 7584194661) (lf 7584194661)) (lf 3277151))) (node (node (node (lf 598057) (lf 15436144742) (lf 598057) (lf 598057)) (node (lf 26941189349415) (lf 927836087681400876) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784527) (lf 6936696424625011425292) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007221) (lf 1153025969352065062) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 1080977169192976462) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 1144039658134208588) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 6936723447322287325198) (lf 135804653068487) (lf 135804653068487)) (lf 141304291852528)) (node (node (lf 14564139161) (lf 113254932774940) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 1022405086678351898) (lf 103916399583387) (lf 103916399583387)) (node (lf 130307497435301) (lf 1153024868632461332) (lf 130307497435301) (lf 130307497435301)) (lf 3326257)) (node (node (lf 2751782949) (lf 12483264570) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 1022431477239513148) (lf 4765294659) (lf 4765294659)) (node (lf 8523751535) (lf 7674701303260138422298) (lf 8523751535) (lf 8523751535)) (lf 3457387))) (node (node (node (lf 1646761) (lf 810742494416699399) (lf 1646761) (lf 1646761)) (node (lf 105015105872015) (lf 95663954690094) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 7674638245168773726220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023655) (lf 1153024871048380472) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 1035953267547095140) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 1144046255204073568) (lf 12819308695) (lf 12819308695)) (node (lf 12691900407449987383320) (lf 1153043559927758862) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293453)) (node (node (lf 33537319477261) (lf 126452159528988) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 1022421579755667488) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175128777) (lf 6789122477532624715798) (lf 16175128777) (lf 16175128777)) (lf 3350935)) (node (node (lf 1400875) (lf 136353267253326) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 1022439174492110918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718383) (lf 1153012774809681952) (lf 17114718383) (lf 17114718383)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p29905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc809c03d00820db48088fc111520df444050118562096a807c5eb189b1a94626500782863caa3b7c01d0ede20f41c68f2f803a15f441c86a50b06401c79788c2a00f21742e386511ec9204640988111ec51dbe3b7839f11791dbe1c6839f00c7160c3b78906803b018c038801d200d403632785c720171a9435650098562083412a50078cea0b1c7f9857d03b540163378ff08e9f1fac3a75003807e0104800ce4d1abe0b5c73f4ecb82ea2d7a6d4cdab1a4205d462d46af8d4a1aba68fc2051d9531666d48c5902ea347a7ffcd3102ea31b269ecdc31a7a05bc6fb4f9d846616ea797c583040a0af41a887770f0220747b1857d11fd36be6988c6d02ea36ea626c6ad1e5e3e723d1c7eb0f45231e4538c5f02ea36ba453c16f02f631323b7c5c70ca21a9446388a7040a0af41a886eb8dd61dba7b2c6a51eca1ab27fec81d1ec53fee19f83da9ff300f402082a3041209527f5c6591fd53fde2d9862c9fd700fc02082bf1fd53f6e7ed80609feb01847ed80aa9fe70cfc1cb83189fe317c436847d7807e010c26184f10a651e863eb87fb0f413fbe16383189fdb140c27347d18fd61f427f5c33f05e502ee02280ba9fd317942b247ab893e06443d587e10e691bc63f986f100c11ea624f87a900c13f9e32785c70a7e0bcc17881a506da154c3568fe58f9e1fec4044fe382a20202138c27103b53f167e38fc50d453f863d9871b8ffe1c6a7e2c15b1f893f7e0c78fcb9f961c7a388c8010e213f76526837314a93f6e37c86ee8f6f1edc3f981938e66064a7ecc29d01723f5e3ae87c10e153f5607f812a9fa71d9c3ac4fd1809e014419047ef8ff61fbc31b4761900e1d827e7c7f30f6d3f3639787038ffe1c0a7e5c7f30e653f2619f86a28df3200437c4fc782ba3f1607a80809f87013c028831c9f830ddc1b9887c9f7f03dc0404fbd8df2200438e4fbb8a121a8a7dcc4ff0de7018437987b88f531ea43784fb78f6e1ea63f987a89f6b0acc040473b8fe61cea7d9c0ed01013ec628184ea9f5f0adc15a80809f5b0a8c7d5c5f5050d134609e814b09a13ea619083190222054409a4f5d8bfe3d723d8c6770bee1b423cfc7fb0f6116962f0848f0b4a1e7c2314fa78f021dda7d2c2a105053e8e15082868fb31fac3ec4fa18cf63e7e1cf86d09f3b20443b786bd8d4e1af431a83509f373bb44014f998c120a341414f97900e1f127cac6691f27179435d4f9181d603227c7c2131e9d3e361fe85649f1717440518eea9f1313841904f37858e3cda7c3c43501011c9e3ff87269f0b1cd47c1c6f300c13e0639987678fe61d9a3eec1f70b291e7e3ee88070f3d3dfe3dd876b8f821daa7bec5730b253dee2ef86ba9ef317d431647df8fbe16927bbc5d51eeb110c7b34f738bea0a0a7b8c6790d9d3d5e1b582cd059e3d5c28946e78dce20127b7c48f0c151bae37588030d590d9e109839906cd1b0635386c09edb01e403e81949ed7104475d4f0d8bd21b023e4c5f31e191ba637487c89ebf173c7af86ba9ed31a042774f678be616ea222c445088200ca355c6a70d563d9679d8f638d4e19a42f286bc8ad315042b44f618a9217e4208867d0aed3d7e79d86b09ebb0e9c3684f5b8a9215340ed47db8dd61f6c2d246b38d663d662d2880310261f6a3a8c79d0f961d427abc449088e00ca7aac20d1db30b1c76c4f539e72205a7a8c54b0a9a00ca7a7c397058e0daa7a6c66b0a3a1aea3cdc7eb0f353d2e2e2848f087e028c2294f498c123d1e40288070fc93d1675e87e29e871a9c35e4f419c4235840bd8c989e7f151c2eb8f0c9e7b0a4c3054f3b9e5e204279cc7fb0fad3cde2d98ed89e6b0ac41294f338b823cc635286aa8d771a9c35d4f2f9026200a796c0cf019a009c03a81349e570cbc03087690de71f843794f2985961912793c3e1082909d6028856d04ea076a17bc04103d6066c0de42ed85da18f417b40af807a090c0574f258e2220043984f23821e1912790c2c106c53c7e34081349e3b0afc18d4f1b807e0afc16581269d7719fc75d446d885a11b42544f1989aa191278bc03f02ae02022bac5490aea16ea78ac19b037606e432e82f09e27066c0dd4f118cbe0bc2716c0510412082c0ed4e239c46108420f8e249c4738b42128e229e1f068410d4f0d841a16ea6f5c1e103ca37aa785c10d024d3c260f483289e0f04340ab81269e0b137c3224f038c4a12ba780c053086202021d9c3b70766382a77fc5490cee191277ec2491ded3bee08682e7024d3be621c869d0c4a165277bc03d015d3bd61da83cb079e39b239cc8010e711e363ff878c9de719bc1a4c5ff07421b421a3c34706920202778c43901013bbe30084889ddb204c3b741cf85920cec0e7831889573b6c29944a5894a01e42554eeb891a10fc2294ee9858e0dac773c5b90a253b96106838506cd3b362e88ecc9d8f14fc32985cb1d8d3b8e38f87f30e0d3b8634086449dbf0d041784edd858e191276dcebd0f853b661cb83629daf148475f4ed58ca2173c1be86ac9da70b1c1b14ed18d4e1afc360862f0b321ab2767c8150ee3201c3b84ecd814608ba765c2bd06a13b26163821306c53b1e0d485549d8b12342994ec3886a1652760c25307660bba3d2c7030ffe1e9275fc4430a253af640988109d7715242fd81d90aed3ae633d86d48b1f145c21f83fd08c516362c6807f0b1d) (ReplayFast.packedGroup 6 0x3f26104828685b706a416d4a598b9a2962553c6571f912a8e551848d154d405e16090171e410d761ae8644a12311142dd508f8eb21d9c198508d9e623cec35f50598bf24162845c6d90cde1b4a844c08b0065421e2e78f30a0fb0e6483e50858ce64202821c65120853b060db8ec106c5420e33790818cb20d04351507f8b66415a52cc5cf14b13cb62f68f2ca0fb084c82b507b86fe41e632886ae9f0b3e140c64edf8c924042564c6591dbd2ace2dc825695332a64559837115912a661bf8379153141de03b807b032941d67e9829ea0e701d4257507185820bc2837c6790da941b612585baa0d71c443765069836e419e2eb8560a0cb18042dd506385821912830c5c70c9e3cc282fc095019d41760478ef6a0b720343968182a0b3104423f505787063c823e2c7c50f861b9c75e90559e62166435d505389e21a12828cf3b2015413e0cf81b8a09b0f842094ff3a02212347f9880ca09717dc33b857703e2165a824cf2305ba049a823c1111e3d41161fa847ea0870dfc805504187d21e2c030503f812e120a81ec7930fe940ee04980c6a073195c28386a2a06f1b9c3fb46b3887e1aca81ac1fd0b2140ce3ae86eea063055c093502f8126033a816cf23024d40ae377875d053940a60f187f2a04f1b8c382502582561c6c372502381260322810c11102d9407633786ce854f0a9c1528080a0231734798458f891a163a804c0ed01993dc62fe8f70a00b03dc0ca4ff589a6142a7f9c6e90a651ace352820506f21aca7f4c1e91e553f9e0fd85909fb30abc15580809fab1bbc3ae829e9f53171c3554f8d89ea1a121abc20506ad3d7e0fd85949e5f03ac0664f2d84021ef2240c5b109013c561f084169df7012c80e4d1f81ae3f62453c0351fe9204e3528fe68b4b10fc2d248078d4a3d7a04bc04d012d20062a38f2e8eef0b2c3bb47ff9fa23ea23fdc0411e291fe63368f8c8b1f179c2c747f38a8240123f8c17d114d1fae3548d1e8fd3011c7ea47e18a823fa23efc5d520211f562ea900884e3014413847cf858e3fca3e5c04f1e591f060ab8efa87670ed41d943538d520d4a2a8c53f0aa1046e01b811a8acb15042b241ad807206b20d7c039035d06ae01c81aa87d300ec1f443eb80760faa054c0350151029601a80a4814f00d405340ab806a02aa095c047025504b6023812c8253011c094411f806e047a05cc045017102f602280bc817f011405f41c9809207220e5c0490395071e02481c6839b01240e64121806e04821f6c03b07d9047601b811c8803012c20044038096100a1ffc04b07fd101602584048d7f1a9c35f4799900e1e623c9c8130fa91d1e3f087468e7b1f8439e46fd8fc21bf23adc7e10eb51c263f087088f231f843c947878fe61e1a3a2c7f30e891c7e3f9871e8e271fcc38947818fe61e423a9c7810ea51e763e5879c8e5b1f2c39647bd8fd61f7a3d7c7eb0fd11eb63fd87f88eff1fec3e744b18efe12c23c5c77f0f151e5e3bf87bc8f0b1dfc3d6477d8efe1e5a3bcc7c10ef91d763e0875c8e931f043a4473f8f821cfa371c8010dc51d0640087848dc31ffc37046f78ffe1de237ac7ff0e8118de3f8863689631ebc25840618dee0182377c6f500c11bb637780608dcb1bb403040178dca005a371c6e3002d407e2ee85678a82159a786c6a71e190d46354835086af1aa41ab43558d520d52358c6a50d611b0e35386c28aa714fc2a945558a7e1552801c04d200535a62ea8d689f2301347c84fad84123eb278fc04f1e3d09d60f68274815f03c40574f2780a63c9a7a6c5e91e993c4e0f58f129e0f00fc7834f0b807e3c2a77cc1fd1df1076e02881da882f014c20b441b80a6106a20ac0530829104e02984128833014c20c41bb808206ea059c03d016502c601e80b0834715340d143e38a960f8a093c03f024d032e02680ca819f013406745778a9215da09ac04f0269033602680cc818f013406340c9809a032205ac03d016906e602081b8838301040e041bd808206f20dfc041037d0fce02183f29dab1a9476a45618a8e1582234c04d08d13fe62ea8ff89eb701447ad4ef38db23bca63ac227044631d2370c6e1002d407621087a8812f031c04a80970b75406e20b854b0c89406661e8d0102ea35d280bc5b70c89405670f8e970a623a6a807c5b70b6a02747a850058bca159a234c0ed08d2400e04b80c89ffb084c1d18286850b013402882849f77280428e8a0e9f2f172c0d4822a9e5f15342db81bd04a9397e21f848d08c938b632b8fba9ad30acc3564cf399e6099472f4cc59b9e05c46424cb19aaa05bc6e949078ce6195c28186a29187054c0a886a29147195c32247779fa200b408881db06411dbe6b68cb108ba35a2375ccc5182205d465246ad8be6128c316401d9fd6007229dc7770f023ff2031c6a50dd50076036806f003a0aa40318ff9067e0e74356406385520e6419f819507b500767f5886f003a160c809876f200a018c44b88b3115222f42e3864f040a0e3c807406390de0074809876f0a76018a356c38b07a914ee19f821d0716400a031d005003a160c03188a51186241c1c78f2e80c7171c32886a5007a0104038806310f60ac412a8675067e15f42d98e2d07b618b418c8187091618f435184f111461ab429d88059f2e2012031d005003a018c420838f10e9018e802801d1e5e018a3b7c86f003a)) (q (ReplayFast.packedGroup 6 0xbdc14151c181e6129a8dfc51d13ed2ffe0fa81bc96bb2ffc60584cd16b946f6086808d1ea146ee2a3854900fa01ec2c851b99016200c3d78eed2132181a7bec5df0cc63d0a661c4311ef9139602384e519851bce37984f89eff0cbc7bf84faa36f1bbc3b58f08a037169c2d6828689cb012c67b804919c615cc0248ce3009633dc0278b35062a0c34181901b09ca241c8db501b8092338c0258cf72036195c8dbc65b03e246da80dc04b19ee10c480d51b78862164a8dac10b024d3df60f88f7ca367110c24244e589ca19128d8c7330321447678f911ca35f066c0dc51ad81e23bda8d5c2c70cfe0c6a8d4c1f70379469e166821706c546960aa8126a34707dc2b04a7d892e124453e4dbf9b7e31bc0ba8d36a31f19bc8c751a187ae18ac1e9519f81d240ea8cec6230c2e16ea8cdc6571e4145de8bb87f4a15b0b0485650858a0642128ccc5470caa43628cbc7090e55465633a831aa327414435d47f98a821fe2858c5f1216146460a78134a31f0e6c8c2518d9e62462e81b8684a313159434283f509e2139a8c3c5230da9461636c86d0a3070fd4245847ea30317f475c517f8f26200a8bec943101545d61cd908a9f3f104433e84e683271bc40c94f218cea3b72760c43f08c52a3632b90d895030e7c3d84a79841a0e1476c4a778cba06dc53ac38905dd29ce0ed831894df0afc340831a8fa73d0c2d083508f3b1544227879d0fa5291621a83f2948717f47cf4a418cf644aa49ec5df0b8624f251fc20306a128f61468608928b19fc322493f84a6096415780b09257111c1f9489b9256226c49d837914e924ee2e086b092571704520889b0b821ac41c08f551485226e2e0889b125629b43588f3106da0e0432386490c9e24ec5228a79151a0b0410685d71d8124ee324865114dd24ae44d85c11e6219244a2489b927e404431785c10d620db4328864f0c8e125c4958a6d070224ec44c889b14d629dc51f8341036e175c176856105de049409183ef07e20b0c0198fd9041e094a49dc38106da24ec7aa8a3c927726b41609174925724ac2e085df12763c847a28f4292871ebc303492b86da24ec4a1892b036e175c2b08341097a0bb2520c36d0d6124fe52085c114e624fc536c3790d6129062e08a411e6219445364a418b821ac42e0836d127e0e04798864f0582195c1a082ef150206dc520517b8a8e228a8bcc67506723c728bbcebd0d754346328837320153c86160838d06da434479051758a8e434a49ec4970c0d24ae49e837712553d167a28606803b162c00e8080a2e7129425780ed09111a5e08986918d2e1a44322517184da071a8b7c2d7035545b60898644a2d7022c07380b08e1b1df43865169829a049c32f8f1f1e3619128b3c21122cb07548b1c5fb050544860a99120a2c303fc08f515f82360ca48aec76b0e2d456e37a81c704ba031a8acc03501be1b9226cc56f09b2105a8abc02d005205b2307c61b0c1e16ea8aac17b0239454e37c874101520fb410e854f03814546080816f02391ede3db84f8a29f1a8421d8593229e15822abc4350aad453e35091370e4b174c2c944878efa1c92240c481090d45362fb86d49d6f14c475b470187d21e2c380514b8b2a452603d850aa28f03e4257514580ea142a8a1c1290026071a8a0c67b0da544fe2188418a27b1e2c38c513b82ba142a89cc07f00ee12b289bc6a10b293d262e08f48a26b0afc87d51338b5616e4129431f83ce00e4023813d1f050c5e18f8641062d44c6266812aa25f142c32b86710c8918de3ec86368aaf155c1f94115822a1912896c0ff023944ae15f8644a253067c0de42eb83ee00b479182eb224f156c0de51258aba165a891c11b001a0292890c4db0269447e18382fb0c8944761868644a23704040ba811c8f7f1c243df511988d613842095117811a02c288ac1cb0dea1cda889c0850176029c888c6f90e09443e08d90c9025544361658032a1df43bc383510b80ea129a394c10302ce04ac38f8728a213022c07380c88d7b3af477686bca20f190c31f831ca20b3d0c881cecf06a1440607980b0a1ff07cc0de4f499e923cc287ec1f5037543ee33a83189f0f010c7c350f99f060184390877d025600541ff4e99885214c407187a89d273a64749852f1c3543de32f84c28c6b18d41a850f581ae035470250f3811202ea878c0e301b2333a877c71f025134e601b803b007234e2876c67f0aed43ae2f58205189943a60cb81caa1cf19a47b18f530fc13c562158f14a1cb1eb440b50e3832e06aa870c23f03751aae32786aaa1bf3b6c29c50dd8702436e2e786b0a1b30b1c77050d780f2065286acf3b0d61434e33a88a2a1a319d42db88a2a19f03bc05a50cd81d20332865c5f903ae15da864c7110e39431e2fc85baa18b069476650c381ce02d2361c5eb0d852b562468ad49ebb0b1c18d43a7874e084c7ae864106d5430632486aea17f0b1c1cb8364a17b1bf438a50b99f0642e285dc6630d7d42e63dc84faa16f19d484050b583b20c82859c5cd0d612afe088813495772afc2468abaa16319ec1d286d0a15f06941f28560a11b198c84650ad8cbe1912855c43b0b2d42a60d486530aa5429e19990a5857e3c42851c3730fd52a9e33a8aa6a14319ec1a4509f8cca1fba84ec0f50329426e16481daa13316741aa5097867e241a84ac2bf06720bba849c20904ad) (ReplayFast.packedGroup 6 0x7cc87050f581b243d2878c0e521e140a6334902894b3170452c50838db2420a3f9c6690fe51fa609c87e88fc319a43f0427183da09c23e7c6750f9d1f0601f87c0a3cb035c14e91e50ea9000e073800289cb011427240cb81ce032a8a6c677229941a632e9068a09b10ac8264f2788563c9a789c0411e250b1616292e2a61b0a8c849530b9f4e203c35753099dda0d42983c67b0da116662cc859d220929de15f833314ed3e2675d81d91f114c1621480e50dc94a4e07980b4a3df10b42358418a1f310d494944c189821912001c08b2212180406340018096133487c8003000247ba0d6c19703591a362b984148ae307c42b8868d0b254c0e076847320454c062d58484a5ff180424152fd8aba06f297dc14b0de1002e01d87870de2002c1f452bd81e24af297cc0eb20751e96069808508be14bc92a87a509394bde2d985b909114bd63149146a5e7412c2c652f18b4e16cc12947358eb61cd2977c0f31ded4bb607992eba4b602c2778c1fb1de1026e04d80990b754ba607c81fb0c520ae2973c0f7095d4b960469100a5c70b0c01952e1806206ea96fc47325bb03b425352db8a264b660b480329f7f053c7df426f84de4b5e0758096889f10fc22752d59e8e182a53ac2bf14e94b4e2a585490c7e139c8d8c42d0829451606a91b0a1df43cc08190ee851301e48a24281851216cc14052d18a8217743ed52cf84120a8480d8256903b207436052cd873a0c6a965c65123254b261cf8ff0a58f1a0427652c586ee25622aac80b0fa2155295dc2c7072e4aea961c0e920454b061998f1ca57f18f418d52bd811a3bda95dc33f06354ae62e090d09d6319248c94ead841e027267dccfb1d621174756472782ce1c9c387521781fe485a896c13922594ade27081349fe31b6c7f852b59f061ee427e52b38596045a958c08501a6029a11cc2390b7549f61ef927ca55f065c0e352ad807610947c152ab81124942954c15503294a9e23d9108a54b1a54347916ca25f10bc0ae84d3225d4a8e0ae92a181de06528f0d1e1023548e623780c884b70b5c91c425184a216b412d512fa25e105a94fc4c5025547868f0870ea53b11cc064529b890e100a94cc67f0b254a5e0ae924c928b00b40ed82cb12894a562b681db0bea1652949c55d0b254a460ba9280a51f10c420b528d8876142a945c0ef01614a26792818ca50f03bc77b52858c720c1c178528381be11340535281810e029a93fc6790a4e1b5293ec42107fd3f7e09d8fdf025548ce0fe8080a42f04e49199216a4f7021493cc0d3017549de8b6813486270c2c1898644a4eb10bc2095273821604d2938c30105f21912937c1f71e0149b625c911ea4d73b8c879487990f221d404052698036008404052678032007c04051238df2448a8aed15d024149960238f84a4c745b491e52618ce619c420b4f0388723c0a92fc1fd0b253bee0f38039028e038c77d525d85ca40c28a8c14122a1496e04780910b75496626b924ea4af15741f9525588be02ea929c26d017146be0f591aea4a3117405d520f806e483a054c085089a02a2159c5d50565493e0a98abea49b00f40778080a49710dc257472b8e561bf405346d58bfa1b527b8c5271ee109be13782790b75492603c80b0a48f040416b811aa48b0894054524380f601f42b98594a483078c1945125886a449291fc55b05ed48f60a984d7026948ee377876b0651400e23b9002a473079c194523788f6408a91ac5030cae130a919d0c90239000e3c88f8300060ffa918c18f1e4a0472917c42b08f64132778c0f91de148b601d84271f05308604480b88fe31fc46108173185948ae4948915071e2442905d20b02fe05cc58752298b6e151c2a68b3f016201dc07881bd04a5489e58e8531163d2fc65f8853117dd48960498f50a4432dbc2988b6c967f16dc9104b3d967a2e445e282d9167d488e06a8b30a443096487f8256a43f0ce48ef521d8c760f9426140ab889a037c055521b85aa050c08d52198272485e07f8128a42b021c054521385b2438a908c6270b19483e7c1871502394836073808b018d478e8f1818ca4172d9c0b88b18a413010401e8258a40316dc32185470a9a18ec12b8253237a48025b1cbc502e62d8a903c0db240b021c0524b6b97b605cc5b550ff8a8e153487f520381ca035c598520185e206f28ffc6430c7e0c6259ed1ff16860b4c59e51ff85aa0b5c5ca51fd9faa012c5c151fb97be14c45f151f9807600e45cc51f7a3ee05f40b98b36a3ef2d0c0b78b66a3eb036c0718b1ca2471c4489151cba3962c640bd8b42a39705f48e551f3803e019405851f185ce477a065c08b0195472e0bf8b0c981710bc8e54c05980a2e1c5c4852b170930166058c010a5a3012605c5310a5e302a8f7c721025547b65c0816f16d147ae5c2816f16d947a60958fe109f1479e0698f82a36b05348da51e58e0602e28f1c72f23c31c6c09451df8a8e15345ff51dd979a2f242268b149a3f01241328d1ea3b70bdc88351d9827604aa8ebc0e11fa94756025804716ad474e0588027024d474631f85490a9613b4275846b0829473e2a3854d23514736239910885670acc31651cb8a92152c2698416905320a44168080981b30346048531171547260f883189f8718fc3218fc2a37b00fc8de51c78866471229dc38f0a761faa8e2c0f3095d40ce8198298a387))) (q (q (ReplayFast.packedGroup 6 0x4ef2a1cc6650b8246328bfc5c126d245fc7985437936a0a4c4ce5435a79e125c255543381264082a18c47f285f10bc20b542d85624eb2a15d0bd225945061cf9140a46710e491954298a32509e3358f7aa84b1b7455354238922170429988051e61508619f86750d45507e33186baa83b0f8c2199172a837101c24051438e3e1d148a15419810a02e2a0bc243257950560aa8f0aa0d70514080906aa827009c03a8126a82313d47f95065842641927f2d31d1fca41829e6c7c70a653f6e7ed920682433c9409053ab8a8e4f3232ec5470cb94e961ce93a4a15319a49d545cb8b9642a289bc43b226d503e03b85968933038424c540d8f5e502e2f084910c0d50262ee8606a21f03fc8875407840a0d427b7c5c31edd4fa633e93e8a80b3f9479843f387c20fcaa01c5f309053cf62488f3ca803124430553ff892e170c30553fd8bbe181a52ec5c314b94fee0bf85389d83146c2468ec0a7f317342e38962a7ef057c1e950918be642428f4c13f23d14fd68b58484a6e7066c97145c98b9a4dca258c53f0b924fd200bc4b1002d4fd635485eb040a1ef2857d0af1d994fce35482030b8a1ef29f8c64b0d092b3e2488497159d2a7e24b8a9ea7df146c7864fc98c023f229f6c4f50a654fae10485f505460a0a835d06b023d3b1628d8ec4a7d310442774a71990e38340b88dd088130dc453842418cfa10242734231846209042dd53e782f231b29f2c5df0bd227f29f1c37b268f08041499346a7c3166482853df8a4a3afa9eec06306a14f6e10592e2a66b4cd42bb4fa38bfe3e8a9ecc07505714f5e20583e2a7ab056c0ca41d5842207529e9c439094d4f4610287da8b3f148c2cf53458d52080c21f9344a79f198c7bd53cd8a9216329e5c08d25153de61548f78a7930af43319104a78f05bc6b85105871e17ac1029104a78b026c0b653c38ae60c5a9e0cf13062d4efe77687cca77b0afc1998318a7774d449b247db8bda10fc3ed53b99f9604b29dbc5b304ad4ed62ea8254a76744349d8c4470a254ebe1508254a75b175412b53a1856217547d6820927414d8e2a09362a75717942b453a9871e4e523bbc77702220cec18d53a7857a08141aa51b783d246da985c37326154e9610482a122c54b2607480c895db07b415c4adb8cf64b22552cadb15da123c57e4aa1954a2a829d1c52307514436164910ca743442412b4aa59556123c552539fa5264cf4316539d8a46144a9cdc16f1ab54e662ff9186a72f149436a51878cf2461a2f8c5f11d714e562f58f42a72707ac0ed51bfa37e28129c5c5eb27154e462ef85c120a14e3e4b9906112d94e362ef8eb0a71717a4541530ba6161faa98bc5f5262d4e260b581691ea14e1e1af85baa3c303fc09c91e0a70b060462253838f5e1f1a9c0c0e9012d4dfe62f8e19089a385a9bec2091f924cbc884937b8336095208bc133022d427e2a0909ea6f319fc9475377a4b602ca7ccc5b50c8907560ea8f98a6eb195499546ff8ed61bfa9b9c43f0f794dc63ad87208d6717342f686b2a6df014402985768e8f071c3a38720a6db1774304506387ea15a232ec65d20c54dae0cd81daa6d3177433285668b3f19e427344998932036c305859f08a54d9e7e6818ea6cb19943435095822a05b232cc6592129179e2a085e70f794d8e2f387daa6c30aec0b18354a6bf17849a9535d8c02110c2dd535b83b20c629acc60108fd4d5e03e807b0b2d4d563bc8722a6a7123c303535183860c8c18c534f808200f4128534da29a16321d4c5ff07523ae29a5c02b005e05b29a4c36d1d914d1e05185d104594d162e887bca68705dc6d65341841a0b041c383689edf17847b7533f927e023412c533d81e202d299dc5e30c113b261d18ec8a66f4cdc70153399b5605e462d533798fa05c46e5533580a6103c019533383de076a3f1c7930fc540fe2d985b70b7240fa998c1530269458e0ec9162a16b19fc85a532f85063e4414551a3a3461652996c1f103b540f60ed83169eaf19942ee8567207a1a1a761cec30ac13b9e7738f56a65715848d181b8a653023405953278fb61f8a992c2b12647175431653218fa21ebc2a982230c114c7e0ec867f06320c8c3434f998bf63e6298ec5c70c9e154a3a6c5c90a7e06a4100837b0fb61d34766531b8bf607647cc53198bea082415185d505060bdc1295309900616849845317841217542dd53159d7610c420947c98baa110c3e453138052082c49f531186fa08041498ed51f2e1d4e3a9880ea0a341447a1530fa1a23e6c8514a3f857a0dbc51f5265827649927bfc14b1efd00762c4801c8003108c0005231828248c2897cc0b225d48062d49200a2bf050c8af4e9982923a622d2c5c30b493f7e0818fde928b3d6c4a24eb18cc63ac2914c5a9245145a60859168a29f07f48a7514b8876452a97ec433094d20062d488008ff707ac3fd4fbf809e3efa53ac33314e9491e0a19246a5570364955524581ba4912928c0d924a1495606c9254a52b07c494a5131827e44c2054c0d90151484e0ef9212a2ab05048aa511381a6444a8b7c1e722dd44de0fe9136a1f307dc87c500988e64022346c4310d194b8e0fb92fca24f07dc8935273829a49ca892c1f72249495e21a9256a1c7077c8714b3f8b522cfa903c171240d44d619c91348ff3179c3fc44d98876136288cc42d2231432e33f90caa1c3) (ReplayFast.packedGroup 6 0x51c2159c18b0c7e18ec15986dd0d450acea4a818b00823f0c31f85af0a8e16a42a6863b0b12162ca38869b056618b404088c304e152560208fc3031652aca4a80f702ba51e2a55c63f0c76189435154958316151c2a686dd239e18a4a38838907b9523e0f480e1053d50167ad91069f6b151c2a6804103e63ed40dd52ad8a92152c26d84169eff3d6c18c4f2b83e60ac40dd42718c7e190c2a4854d063609c48834b03a3f62df2156c5b70b52095415182ad1eb521de4098a69103f0dbc5ca418b831628ea409cb09035229a22a8c66d0acd062e50e8b0327561a0c40f8a350b82151c2a4818b0d3610eca478bd10b223f9c5d781dd03ee41dc5df8049173e2e2ca4a80e10072065c0a3836d1e560cbc806849b0ec6202c37a87af2812072a0c5ca351606207ca5291bb27561a0c4098bcf1252193c2e0854920c228bc40585dd0fa21ebc7a4855103d215240ca8b870312062c1978877145e1da42ee92ad0c0d2c0e2a38a269027204c40fc33f2755204e40984f10c7e190c31d8fc3103e4eac35191bb294a473ca568f87236a07c418c83b1167a2732579d4050aa1207e40984f127563f0c31f8643216e46eca528f8703ee07c432c83b10631204e40986832755204e581864f29560ccc7e1864328c613c451a85c10c7e16bc2db85470a9218ec2c691bb294a52b485b88130216415c7a88f3110161f442a98551034a109c32c83b1078e0f2418c81f11eb6164414380c5087249cc262881f0bba1784579481f834a13c4303860901ca07947bf8b790a62207a581ca350b82151c2a48b0312f61774a588af90d62202c3d78607092e2b7aa58c5b70a8e0db41bc8ed9158d52be278863b098552ae278863b27560cfca5594ad8c7e190c18d9107073a2e8aa55d1b5098552a61d8831aa0af415c3f254a7973e2efc1128b2297972e7c5e882d7169d2e8e0f88f5a903f2e445e78b79179a00e40a4842909fe1ee47c1804b0092207c5e58ba303e23c02a52c5470a92528e03c80770b21517e2a4854b28bd52863278f48a93f18fc321827704e60c62a4ec5470a9a08f4a4dc1f30375526618782869fb72e0458d8b6901b605047ed5497801a4552a4ac5490a8e163431f863b07ba524e351843b1fcd48960889224a92303a4143548f8c7e151c2a4863b0b1a07c4351948d88761642a43c547290d522e21c8c4ca02f197c80b548981b605040bd818c9ffb17d47fe54878cb64362854c4eb09da14541fa90a89f6710dc7d950a99f2a3d4c85454859cea393c1128c9ea603169c980548396462d3c0bd8b8a9dc30df41c088288f434434770458f8b1e1e843fc54798b12162c040543999f211847554eaf8c9250e267fceb51d5e117467f541f888651e2575c67915d5503664f8de502ea35ba9ccc6650d0949be2f4941ea30f205482bc6e720c140be2e38f95281a2062813c5f70cee4dba7cfc42f086e11fa57ec37f28e52bde020926e955700bc209465d823e004c0d7426b9466276c135865d15552bae027805309dd238647088df00652b6653c89988cbb28d428a886510c2285c28d89fd1dae05a40b58f510cba28a47cf84b521b119764328a35142e146c4fe8ed702d621840b48f511246179416390d90d0219744018ebd1ec60e349a890d314612aae1358a351416146450b474d941614744fe45c9a04e02ea254c68105921912135c39f13b61d3425491870b5e176c2d9939d24fe4e6481786790a2a453451489fd1362248c2a08a33094a27b43528aab08c2197440587d90b9209ac2b482c70cca228c518465da0c241ec510865d138d2aae2e6843f091a1a948a68a290a82248c84590571462271c76f837f101633bc796838513311d3625491870b5e176c2d9927f27322a1c575897115fa2b64352843f21b2415c53c865b155629843a68af6895312a450b8517141512a64fe8515230111b605880b50baa496a233c42d08da12a423385baa73b4e742d89186a90317f475cc39f1d713e2616381d91f1e42d47c4831928ff054455f547d86ee080c1c7947b8bd618caa3cc5fd091151de28d89fea89710b420b51038712512a7cccf990a253d660eb90ec8a4f149c1d4459b8a7e171c7ac900c80c7018c1aa445581e63c0a228c4550b361142626c5490a8e164a319cc4d28ee18cc88154779e8618bc62654758f62076aa39c5c120151f4e15e87d29f4b08247d2547183ee06eaa37c2cd042e0daaa36c2c70cbe0ccc1c182eea0b7416c76a546b8cf64e5aa34c1f1062d410e2e690429f4b17fc7d25467811a00ca355c5c70d5551961ce8283054e04c419e8316a7c304cc190530983523b322ccc59927c24c2480554638cbe010401f82f2a22b0e7c96050e3832e4454871546195b628ca7c6c6671f19517e2188414a61b175498653d18d524f42a2ec19d043546263329188a8b70e3c4da545986da4032a2bc5f308fd515607280df04591eae0a480e30f55514e4e8907d134d5146205847e9f033e0419444b1887e12c2548c5ef0bf62a42a27cf3b0d8151361c786c0a19710f4289505988224fa482c90cb0266111231ac6c10d7e168431a52f18baa4bc4316544b86660f52a24c5df0d81511e1cf86d4a6a320243d6880b0fb21994323863d0c72159c9a88686a88b058c75f54438c4a4162a20c39f229950fe31e863926b5187630e85baa87b038c91d543b8386)) (q (ReplayFast.packedGroup 6 0x3cae114921285372fd42a3854d01ca036406f8bb7165a2c6c76590e11e562f5c5cc821d242507be7fe8bf503de3d6c14d80e501b22edc1398b2c9ffb10747fe429b85360c0c5aa813921ae00dc7c1872124311d761e78bfa853707bc7ad825d23621c8c390875d0e120a6c5db8273165a02fc22b845d28be2fca14dc1ef1eb609742a385490a9a07945cc921f0376163410e86050535006638e91b1003140be07481949ffb151c2a48bf508522fdc350925e9f6b151c2a486050d3a163200ccba921fe151c2a48019028a2fdc350843b24bd006601b902f1f6a0bfc5f68151009e01243a181fd206a2e640cb9171038e2cb412e8263018e2edc00c808b24ce2c6c20e8ffd0dd940d60fe85470a9a010490f8081291610745fa86ed01be039458d90e1176d40be0f0902f176d3ed60a8804f0a8e152403c91fb03be07845cc8bb71f6a40d28fdc0d100f20bfc5f680490e86151c2a486ed24be487c3508b9917ee065c214917117ea03b459650ff8e3a43fa8e4c4c50a92152c26584cf17ee50bc5f951b1860643fe90c8b54a1af01240238ba906062d52817c5470a922fec34e9210a0470f445fd4ffd81be034c5fa8b2d009a3bc27eed2ad17e50bc6321863b293a0bc487f4fc5827a43ba79ac6830a8e15249088bfa9e57022c8d64ecb811602ba74cc1fb0c4e16425f8d49d10ee2f5c10e817f01492f6e04285490a96495493c8bf508ae11848d88bf2978f16bc2db949917452eee06a80e1164d2e5e5d18b970b523de45d3c1f129152e5e15486dd067e0e7429e83da96ff146c8174b458c123d1ca394b3797e22dfa582c63f0a8e152431d949295bf00fc2a6854b012604340194acb8b82171c58249858e5e06324abc95d156a2a741bc895692bb25741bf8371159525764c2837312b915562e3864f0aaa4182534c5490a96105c290841494ab1a740fe863f0a8e152431d90351f8a2b7a49ccb3714d224e41bc8a54966f2cdc565838112b92cde1bb837513092be62e593bf147d2bc621d8a64912b2254557c17b02e22cda547c1fd291529960fd8c4c90ef151c2a6949a843f2ddc1118b7c8317087c0fe818b0c0a16bc2db85470b52152419f83330b26522c54791df00f210c421d91f916122c1c76c887715e22e545ef8be317b6012c5328f790c5a2e8c1e58ba716fa077c74c845708ba03345954a65a3be2c245ca8b070a8e0f3c5be91fb15f22abc0d48a64961316bc2d483bf078618b243bc21f06662ad48ef818b0b6e151c5838ed910ed2bc65788fdc960f16dc2d48f3495e30df41bb8a9c951f151c2a481fd151d2b7e2d785a90d3a18b2563cb1917ae11345ef4a8f886a164a533c26516e929362e5877f8efe202476a497b96e62de41698b7c912b3b2c59d479780f201dc626453d9f8618fc321831b0632053c29e421f8316087c44a879690ef21dc56548958c7e190c44a83b9063122f65ca8bb5044a2c623cbc21f031616bc2d48797077a18b407b94ad1027053c0ca4797843e3f0c0c5863f0c86151c2a4831b0632053c29e86dd03e2435c2c9453d8b5e151c2d485490c5a10e407b81f1003a164a10fcfc3031618fc2db86430a92153429e8813043a0acc10f82d107160e5c7a7831b06320f6c088862503e229340ed807300f23ff47a880c52045087e10f8a3a856718fc32183ad112a0c6210fc8130a7a0db415986430c7622f4179821f075a0ec40c5821d294e16bc2d4939e843f173c10e818b0c0a18fc2d785b70c8615242a6831b063222541ed86dd0c4a07c462681db083a10ec12e8287218649cc35884c510161f443a78797043e2ec41128b14843f087c0a3814b170d087e3b6821f06511e5e2a38b9d17362dcc98e853115f11db60f381e9171d087e3b4876d0eb61e5c4bd81e9053a087c0728b9a92f72ddc5dd8bb90a6213e210fc225043e0a74a2a8b1c917b204c10e853d1f86062c31f85af0b6e190c45e838b072e3d3c18d831902223d440498895050e2e8a44ac5490a9a25ea409c2b31026267c31d8a751399204e44a8813147522567e1818b0c7e16dc32185490a9a0e5c7a78a7906360c6408888951ea2024c0f881db103f0aa47fe4813903e204a4bdc2b50552076a40fc6430c7e0e3418c831b05a214f40c5863b071646d415883db03e21b7462684350876130a409c2d10a7a0acc0c585af103e52b48da8a6707624c944bd881294cf2e5c5e382d71689204e0c58439102626da526c63f0b5e190c2d4862d0dba0ec4523d1c9189925ee4f0854721463e9c4078a4712f6410c56f4a47a8b214f240fc2d1071614f2409c63f0c86151c2a4839d05520c641ed81f10dba164a29ec2b3031618fc2db86430a8e18ec1778ed9103e0ad415882a91eb60c641c6853d0c8618fc0c5881f05520ad47ad831907760e3415885b71db20acc409863b0566190c1778ab5153a0ddc5f5481f8b6e3b6431d82b30c860bbc2a385a904a60f4c1c6839d0a7a2734409c547148e2b2c409881e948f151c76a837d10062e5477681a9147e2b1a29eca6714d229345238a550b8e4c3a159d1cf0316151c2a68f2b0b6e525476c86430c760bc415981a500823f0c2d785b50a7a151c2d4854d28e207dca568257189a05340858079087210c47a8808b090606541e9839d29622c24583897b158e2b7c5788a8f0c921acaa58cfe5147552562a3854d0712) (ReplayFast.packedGroup 6 0x2fb40418b2d12f3099c8f2482f8a2a15244be8f95102a1b9c2a3882f12f106ae0d58bf48e7b15545f8818b003214542a385490e7a25f44bc8f95102a1b9c417d06113051cf600c850f16d22fe45c0817315c62fea2aac007168e12dc39e8bf717f62fe45c08bf50a622f6c0718fb517e6108c0a48f350096151c2a49211176e2b7c4b6882f12e6064c0f2855495bf18145fa804d000e2d1c56f8b6902e605c45eb8b1b1612039c8848bc91732115c77d4fb5803210c45344f3597f22e0459680d50032001c5a38f3508ae14849398b55027643bc2878b689f0310dc2854f359e6a2fd439ec73d17f53d6e25b84ec9e6b2fe45c0845d13ee3cae00381ab168d2f6e5f88bda97f3151c2a48f6d20ee164a5f8cbfb0a920064364863f0a8e3fc42c64bdb8d061b7c5fd4ba982163d42571c3c317ad1efe085923c8e7b151c2a486830e6718942c641ab896e14c45fb401997f2001c5a38019035612dc5fb852d0a3f2e0414dc155200906ae5fc801902362fdc0d58007168e18fc321863b1f324b9458d841b05362cb220dc04d15bd06ae26284c903562fca14dcbf90a92152c14d92d315c6106c2308bf285372fe422b8bdb0f7e147a0d5c5490a96512a08dc007096e2d1a00cc01917ea2fe40038b470a5606aa00cc007168e0a6c5c0863f02362da425b80190e6613ac502473397ea2fe40038b47007e16bc2da804f244a2cb4242845f13ed046e0038b4717ea2fe401f8163096e2fdc399811b0f661c0c38d8ba916aa013c085873d1ea2022c041925516592ea608191c902551cf60aa803f009e042c817900e8e6704fc0a58b551792001c5a382e3866646d214dc007168e0a6c0a481aa85372fd40718007168e06443998fcf023606ae25b8bf682372fd421484f900332fe40038b47098a4724009d27316a9001e00c8bc90286046c00381ab176e0b8c58d829b0e7a2e048f680e125ca2fd40098bf90a5e3e040c840138236001c39e91ed05c62c6c5c092e503562edc070801917920a6c0a18ba917ee49645aa80ff0026047a5d4c119295d1cf60d580190c7e190c39e907703de0c6239ec3bd17f50b8e08d800702f606045c08bd7075e006408d8007035605ec5c091ff20ee07be2d785b71eb607bc1ce949083df18fc3218195029e4b320d5c11b000e06ac58d817b03022e041e28bd68357408c08d8007170247b40be941717ad046e00c8bc9023207a40f38bb705e22e62003c1ef17ea00645e48143000e2d5407f81ab16360a6c08d801301ca09c45db429b80322f242a3854d05a20b5c16a8b9917ae09240df41ab800e2d5407f81ef17ea00645e481430a8e037c009811b05a20b5c8ed8b98802703fc0238bf500322f240a180370a92152c38787150e363e0c20e842117e64a7c20b400783de2fd400c8bc9028600dc0278bf105361da438a82e3000e2cb402286ed0e721cf45cc82d7248e046c5b480fd002606ac5d48b1b044a2edc79a832c975315342a5803d28cd1cf60f78bf505c600dc5f880191792050c0038b2d008a1bb437c829b0e2a013c2a3854d0a9601048e782d1023603f4006810100662da40468b1b014a0874a38400785361c5402780191792050c0038b99008248945b4810102360b448e7400785361c5439e8bb703de2fd41718bf1009e00645e48143006e0b5c923811b16d2001c00992250dda00f439c8b1b044a06aa39ec019179204641788b99248e2da4a4f92f885c703940718bb720462e0214dc1ef17ea1cf417180e501b20a6c5db8b2d175220ae0f682731eb50b8e01b81ef17ea2fc400c8bc902863e0c0248ba9000e00645e4854705c60bdc5cc82d710552fc620e842908423f745fb42e385a2457a0f7c1ef16d2040400c8bc905c60b445f84ef982a6135c2854bf183f2457a171c1ef16d2040400c8bc902860b8c08d87170ed607e4194475d810e037405242e380320b8c5e441ef80322f240f782d105c70b5c8e78b9883df07bc5c0825b23c22d5212dc0f7102507be00c8bc9028604640f780e101b603545db8b1b165a0bc401e9417009a4c0c9128b3d17f22d548e4910e83f3151c2a481dd03d22edc31484390b2107be00c8bc90286063400c8bc903de2e648e782d100322f2408c81ef17320bc45db81e90e661d9c0a1832883df1ccc3b3818f8286096a073c5470a9a51c41c491ce8033152400c8ef917f5006600c8739006e07bc5d480490536063c5db81e10eba2e040a082e304ba0994596920d01ce1d740f78ba9031e2edc0f080491ffa00dc58d81f91fb5039e0c78bb703de2ea401b804900321ce414d81e10eba2e040a082e304ca2cb4026825d0e2215342a5903b012601b40738033163603f48aa42e385c63ff481542e39f6a2fea0fcc5470a9a087411290fd1731063e17181f9165a3cac58d808500321ce40f78ba9053601247fe8bf50df200dc0a08bf102f62e6495881df0de21ccc38380bb091a063a795c3bf0a9a151c8708b9903de2ea400c87390e222f5c16c9213043a46b40468b69020205dc08d814105c70f2c5c041f980321ce40f78ba905361c4402681f917320f2c5c0814105c600f40458f5101fa3b2c5eb82d902fa046a171c1ef1752006439c829b03f22e6458d8f2b077e2f5a0fcc04d03f2006437c85470a9a01048ef81bb21c20b8c168821d16362f5c0c09123240a04e45b4922516a9)))) (q (q (q (ReplayFast.packedGroup 6 0x222a110ced520160ddc454401b8a4e00fc021807100e608842a788670036232c2cb85931ff2220c46a918710ea23244448fe5035243dc455488980de01cc46d4885808e409200dc8890a4e219c33182210a9e22c4469801b10ea22144728fb71fca197c0d488ac916301c40398ff90b2d006e29388670cc60884037806d00e201cc42e88b11ff2234c7ca86bf071a006c485888d1f6e3f9432f81a91169006e037803f0036010c0398f6b0a16130c31e81352169234e8c388d3112522c603880730442153c2cb48898442219c32585270cc601bc036803f008601c403988fd2022202c40488030fa21eb475e868509e2130c32f88b10b9622247fc885d1ef623e2753cec51db649ba46dcf6b0a15234e40c88170fa21eb4325803f0086172c34284f10986197c45d48cd9f1e0b1c7b581d90cfe1ffa110c5270d6a1a9c036803d0082010c03988cd1432240c469865b0ac2213436f85bd0bae28c425782211121233642a85270cc61ad4036803d0082010c03988cd0cb6158442686df0b7a175c25788db11aa220c4688649210e177c7a4880910060a343d68ebd290a1a1429593ce91b71a9c01e80410086236c7db890d0443177c24b8c9f1c9e3a9c6038607089608849934fb78cc600fc02186491dbe3edc40448db9126223c76f85df092e45f2466c07100e623342c989050a4e192476f880910061eb475e8f8d10ea23ac7b588da90eb146c937484d8082010c32d88238ba61582293c8751de6219c01f80431fb6208c42a84c30c8e196c42d886f0b8e3cc440487ad0a4e213427a866727e13f6e4118ef300de01cc293850a908f3fe4480482390de3bcc01f80431fb6130c42388550c8e208c42290110b9a202c3cd87af1f16502c41a8ff910c13f6e03780732746142a7e5cd2d18d205d46dc4fb59bde0b647064d11985a34940b88d109aa3051c6a84ecb8cf213aa00cc08501a60064a0c485d9d96020428a83a924ce49a443c8fb5088600fc0218515108a2154289886f0a3221340b68f6b246a0e8c42e88670cd2179476f864910124d447dbc7ad20a6130a7dac8470a36215279ac6811e57197c8954efb85424d3a777c2bf0666518a765c515075221e47658eef0a3b214428e88489ddf014c02785151ed13b2e029804d0a2a110c7774aed81d62bb274cc1f1086215cc2c843f388560fca5fec035008a479a5fdc13b23c52fe67e5818c97ef12e43224bf5800e0f9431d811b09852c9e9018b2701b22ee25f9c2432525004e01e854d0a96004a5a1c63f168613b25f8c47322712fbe2658b1a968710b48e84b13a43a001a39bc0d12551016658980590e7a47d20cbd29b0fd1016658980e301a216dc32185470a9a18ec01e90e117e62d0c7658b9b009a022c4158bdf175a016439b8b6d06d2065c5c08bf105ea2d245f782d9069a26e239bc54d0a8e43845cd91bd1692484c10e92bc832f2fcc5898b431056034431f86430642022c5f8405981c62fcc2a68b130a8e43845cd8b4310562eb40cb808b0e6e0164068915a97e71cf45894bf184ee031a5f6c63f1f311cf621c873c97770f7c1ff47478e8e04a2589c0e101c62eec5898bb901164402399c5470a921cca5e7c6f90e222f3a522c6250959001e00385470a9629125edcee324312f5e0b88fde979f525c0534bc982e24a025dbcb55060647525ccc5470a922e646264ba9873a40225d0c1fd1f0d2e66a5585909703013c5d44b69885212747db84f896bb077c5d04b1381c2036c5894b57829204ec5ad4b55809601245d54b47828e2f3a5a1c0e324452cb631f86430a9215340ed827f06352c6e08191e895e718fc2d785b70c860a1c5d1831895c71b742c84adf8a8e152474c498383fa3c5a4bec2e9239d25a62d785470b5215242c68a650c5920be09c910e8e171d24385473d8a8e152439e479d88464bea39ec6291fcd1ca6394817702ea2c62394cb0d02f22d0a2aac63f0b5e0f241d786d08a3f193c2e38af289ff2d7427f84c909962d5a27fcbfd099e2d6a0fcc14f157d06ae07b811b82ba065200cd1110149004e0269088800f001c5a380131702055400c81ab0b5e16d40ca8f6d01ee03a45348bf509062cb45f9845d1231004e00c81ab0a8e046c5fb84ff000e2d1c0fc801289ff148448e891f1232249c48b853127f2193c21f879c83f3046c5fb81490032143c5b481ab03f213fc5348bf3099a25a439485310106021c5fa9101163507e626281f90e52022459644ff8872046c5fb81ab17ea14c448e41f9898a14843949109010e2c6a0d5c1f9035600640038b470c7e18ec2878b6909fe12dc28f8b8102e605c45eb8b1b01e6497478186a28a3f12dc31f80f7234a3c0c84044ff8032143c5b481f9000e2d1c0139101163605c428f41f9800e2d1c0fc8b8102aa4a8400c850f16d2001c5a381f9170206ac58d817917ae12dc1e0863f0c760f2435141f997f600640d5850f16d205cc5eb81f902e22c6c5fa80e30d06001c5a3803f0a9a152c08d8bf7029210a434e8bc90aaa2d54027810b236a00cc174808b09fe2e648fc8b2d0f72079c0228f828aab0524081855509f23f848ec45558a92152c26284cd251e2fca0fccf2b17e906ae0038b4717f22e042aa8a19035615545fc8b8100322fc40c58bfb105e1cf45e481f90a1e2da436f817302e218143158bd716362edc1d8910122d6) (ReplayFast.packedGroup 6 0xcc25e4cc95044a39325ddc28924952e66a27947295fb4284a3a4aed827a04a2575c37f20b51eae21487aa8933170c24c484d88522132456c15d11592af606d8bce94eb040c5fd477f8d4a1dfa3cec04b0f3922d604c88b488c7123c2314a4188722e62159c3bf056512a62a684a89287194457e490d83be438a485c64922fd22ce08088b2921303b491c4905883e2eea481c27315d923361d188cc9203077c95748ff8a463b2a47ec67b222923e6292941e91ef0e847d248f381a65062036c3a100d9045e165811691df197c83848ed8cbe29d2177c65f05dd0bd632f82f491d7148c57548e58cbe449a46fc02926f9236e2d6903e91b319449854001827e000246ac43925e901b61048fa28023006c21d81fb1f8d002e226800b0df6029c002801100d9234e32f923e909b14ac42648d19dba42521a8c6e70ee20af4868859d06a1233e78d8bf69197169c2d584829193019c0328194918b3cd429448c180a6013c281867309d922fe31c84ec9177368422e8da291730144026804f073a0c5c1e68280916f014c0268e3319b2117471748b58036085c96c4477857e434a185c30b0c89092e11b824b08fa11dc2dd48b382ee486a179c65f05e522c6797847d25ad1d7611381790eb922be00d9232915b3db428545d98c4617621ffc7090f2202ec00883fe91530f7c20f83ea914b1134922489f884a00ec07181470dd922760949355072122663398fec912f01e403b859491270c5c84d831a9123437ca24488f81b62f22446c037006a308a445c01b27121912443c5e10f5e4d4a231c43f0bc2118a441cd5f02f632521f4c42707d101be0b8806e90f704fc095486f892e123c55e4861874617d442dc2130505215600d81fb010121360a284cb09f220f67f087e89073006c0278fe280df00d406d926480db00ec22684252081006e777801a807b1d3c40586b08037006c03788d1007a006c2e088d4807b00f400d883d11aa232ca0587e50dce3b5495c8882807b00f4464801b807a20f4037801b00da239444e88df0ca217342f188d90bdb125c8be901080db006c41c806d00de2182036c86f0b8620f43288f31091e170c2f6917c807b00f41fe806c908b0e6ca3548418cde46121fec525290101ce24883fd1d5501c633d83a51fdd01be56d803d00db01bc036807100e621e241ace6b190a08a4720465382f605bc62442db8ca60b6a3efc20103520dec766460b8cbe2902117c1751b9d010e16c82d7190d00f601e886e80830af4882403f871e224a01ec845045e170430286b500da00f4020804300e612bc42a8497007e1b7c7278c9f0c16202c76f901111121ac44478903045241a4448460b845e215424b85df0b82250a01fc855045e177c3ef9429092e170400d803f008648d444f8feb115e1944799880b10061ebc776860b11020a4c4608a79110d1f7e24b85c11e8908be11788608fab19ac445477f86fa173429f81a90efe3b1c76a880b0e9e1f7c3de422f909a3bbc3ea801b045e225c43d8a4d114920a6405859b8fa2172a117c7d5106a3bbc42d806f00da01c40398ee1040217ac42286a700de01b40388073201a166c40587d1045e028c2258ec7105108be806880b0e9e211410085cd045e06a441e47df889608ba3eaceef0baa21142e68841113222343ea834b202643aa3eac03d00821f541b687de8fab223444c85eb108221142e690510cc619ac33487d5118223bc47682c70a92434a3eac03f007a010402187d5246a2312446c64f0ca2223244cc841108a006c44b86510baa173401e80410faa0ac4809889904aa0af40ff93dc9083006c420838f107121064548840915719ac28c9192915300f402087d491270814a3d463386ee18ca447c6490ca222e2446c84d1165222e28c86ba910722fc53c888291030e3c851487d9ef6211e79d8f328faf20643d793fc8a4f177c304422184260e8c8b1401b8036149c01f8043246a0884479866b0fae20643d7884711fa21f44498ff9121a177c2df8607092e235243ec8190fa2006c7f585cb1175211e11085270086006c01f923511e619ac3eb88190f5e1f6432b8041120a222c2b0857b0bbe169c2d685bd1216182445587f28faf01c4037806d00e6217400d85271f2a1aec48585df0afa2432110c01b0cae010c01f92351fd6088444088470b821f5c79886b10ca20db443e88b30412175c90448818442006c021803f246a3fac2e387d7201a0db47648efb1f8222023ebc07100de01b4039885d0a4e202c40187af1d7a3e543eb888d0bbe509ca248887071a082498d488d803615f49d2888e8faf149c44688ed1ff2509c48442218036195c021803f246a3fac038806f00da01cc42e85270b9e22a41108f9511da22d433594271daa0df435d8909101620342d085830fa21d3c37488ff119e3b1c0d4822f089a1f5c47b42218086006c01f92351152173c32b8feb0a4e010440c88150fb21ebc3738ed5115e22d433585e5044222cc2c18561116e169c2d685670c1222ae0e1828d073a0a0a110c5cf00363fac327900d26920882454c5cf00363fac038806f00da01cc42e85270afa15ec4548819102a1b9c76a88b71166177c3279321201922a64548a4d116e509c45748a99202509c475488b920a160c48648478036010402188470b0615842eb888e9113193c80848678bbe17048c94847908e)) (q (ReplayFast.packedGroup 6 0x51ca6a7ce451a9e0b6473d4ce1809601240228ce08fbb10ec3ee4c31806e00ec01a8c3098ff31fc8e44cbf809632fa6cec421084a367269ac1e903ca34d2680d0411a0204f469151d5a30a279a54fc6051542124454f51d18876165c979807b1fe935ee02480471af531fe0708c7ea39331fc07280dd18cd309601b8039006a3092837d14d0cb615848a585a720dd3fd62178ff4a37f19ec44951b1811226126fbc1e903c237da65bc047196d36360238d8c99cb03846725171a2e23392681c1411a0546b609d93b9031937be0f281e91bdd45c60729170a34b12dc6954d8d809601246c64cb78092011465b518780a207b40404fb59f6a0b5416b8df09d6749ec8798c4895773acc55d4d51a136354287ac0e321e941060a18141027235fa5dfcbbf0c893f1621283ea8dfb1c5437e92909c0b01348204cd581a23074026808098ff335406d80e318fd335662d80df1c09305e60b8ccf01a6316a60ecc1d1f8a33528c2c4970922278a7e2c0df01b2304266acc6701a6335260ec0db01c6035460e4c7598ea3f12681c1470276340a87ac0d519f1339687a90f119c904860a08121031945562199154982f036c06a8c16968b17043248b44a2ab03cc8aa517f886a0f841f9857b0829457606180fa9a0f04f46835053827a414a847c1e9028645741984a83a11e0a6253ec60514fa2a0c53f517181ae3352215c053085602028afc141031932fe0228cbea2b7035c06e8c10930b02ec3818984a2ab499c9775143a54a04d2654c26304ce32a244fc711113d44f61e194a8a273142c262912b8fd243248965127885e136c891c1530a15445638d92188e0310943804db9810e1c061ef87008df71174955870d1209029e06f86e50de21c0c37d927b091a029a634cc6902f236e27e6c65f05c2191272cce5903c2399a05cc18d1f9a02e2243d13d115110162669131090e1012888c9250146266a3f8c8c702fe1fc2568ca31092e1244568510f8cfa13b2688c3ef0065308e0bb81791845231e4638d10801b0994006510d82e205bc61c50ff84fa417a6c4c1e103d23622052d42b01493a7e09f90ee9ad733a422e8e7299ef33fc22f845b19ed31d6659845d1ad5006673a8c9f19f23a7ca0680189793079c0f48e40801710940054835906a31d45e44fc59aaa32cc68d8fc51a0d08be1178c84a1fb0f8c01950f78cbe152433f912aa1d7056c07b88aea1c7082486fc5470bae16ea319c2030c65435e9d289b2a1ab173ca3e4efb8a02130a27ec13f099a13f213cc04d1df509de797852904f209dc36850af827a03fc16a811ea14706740dc509f88522c6a84dc1450292052c69150958b6a16bc2415091804e031a844c09301320a1a32ec14305ae197283fc55d25c2495a839c0f325f9291621c8a448f6f05243db5071833609d421a855d1e2624ac1185069a2da464282dc44708923b1a82cc07b27b136c601680270435344e1cf83da989f344c6d8817b189d2be64e089d513262be450950538286051c68050518a62379252fc49714bd349e0ba81711a4d41060758080a07f142434b81349d07384c74185311d013ec607480eb07b53ade2fc84829d6b013c02883169abb01440f880809a5f35cc0b78e38992712aca2441bf833e06fa111c223207d2b0e0c0817f1a5d2aee75b8eb495072a1c2478a8292cf125c246896692cb25c44b0848f12c9297e2478a5e9573324c6ae817b1c390ae603c807f05712ade3398fb090df21bc55d8ac290df21bc55c8491156d40fe7238225191d3ace297852d1d6531c601d8039006a31c200cc267003140d60c38536a04b408c5018a1d0a2e2842811d1bf0a3614644fa50178be646ca809c3710081403e89a8f131ff923661c788d883770b0c0dd50099e260bca7fec2bf06720bca263c6671e721eb484f8565098e1a12725cd5d05ae392a7fcc347120d3fbe2fd8213074607647c788cd265e0a2e049828a9fdb01f48394feb83ee07f41794fe78b86125ca044fe3884e0faa423c84728513f86340867f1e293f7e112920694eb036c0b88a749fbb03a491b4ea78a363a9a1a8c37306a13f6e29081d69f8f16ac2d8925b25151c06941844d0e01059e08181669117198c3348a2b072e3f1c33486610cc628ac163885f0cae222a7ecc383202d3f1e3e78f8f28de4cb23a3c2bf05dd00360f091430e0e02e4006800f0e8d3d86069936711e53b86221852125ca4fd2361c38f0d853b369968316836706cc99641eb83d64daa208c439095d075e7b081f103ae104433f85f926de3b8427393e90266054c2228efb091100f62e68381007a3b327e0c0a30f361d3c85784509f7f14cc9c186069f6f0a4c99d4fb3824e00b40dc4faf873641fc8c74fa58b824354a144fa38cde1a8a7a8c08d02d93c0635083dc97031b9c35843878bae08341c39341036e4cfa00dc01b17013bee00d8fb294ab006c52a4ef1803651e23d0c01b0f413b9e00d8ee69ddf006ca324ee18036416276dc01b21213b2e00d93349d8f006c8864ec580364eca755c01b1f7d0b1600d82c49cab006c96d4e4f80363bc2153c01b054d200600d88009c5f006c8074da380363f626d0c01b1f5d111600d844499b3006c7a84c7380363c02019c01b0065020600d8080868f006c1a3490d844a24325fdc1e103d23952111c227044631ca5e7c257041e08340b646ff8dfe) (ReplayFast.packedGroup 6 0x12d4185911f07b50ffe3f483ff0e412ab65fc812a911f2f5c3f48497111d14ee5808ac5155a14ec57d51e78e1e1c6c3f451e59d8e0c6a8f0cf0f062d47661d8927e8017037c0054b998bbe2e623d5c5310f5535460a08d5089fb108c27e4bd781b62f5a770cee11dad3ede2e28fb6a05f053c81751d58b82502a55ec17b15793e261d18f88a1d3077c8744f0f812a3c3a8b0c13922c1302e605918e849b19ec12651a582aa4a8283fc1f720fd06b60ef81ac888311049eb506b84124eba765c03720d52bbe33e8eca95cf24a448c891d0a362b9a56ecaef091e2b727dec35b07b52b9e48c8927123a2b9c489488f9f7a223a8d1c0f709593f5e13380bf81ae02fc7eb8298a31f16d42d78484a2fb382c66d80d71b2d059e044816698ef099463b415f9c6a35bc0af8de48dfb037c37e4e019ade485c6d24def9bde37b40f38e009e1f09ec78751718a9615242da85af28611cd639a8190a2b7169c2d68282a29717049c641bb83e606ea622d0f324f63112803c037200d43564e68989139626e486a89a0a2930de41ba899ca21b3c6c18d41bb83760702827c02901614026076903a9ff710ec8d1858c9ebf0d041ee4eff88763d7a6d7c4b520cd33fe5868e0a99ef33dca1c8cfe9a9f18f418e4c17958a0dc4556415f81c2353a00cc15f00324502441c8831c3d19be6d7910d0cde346a42ac855182d30e60bf817d1871314e6118276986745240b8816f18552eee5dd8d1718a636da5ddcbbb18a605c46194bbba2fa34aa1d2cbbb0749398685185ba92570fcc49584828033143c00c4da98f6251a47884d9f82f632126cbce0b19b636140068dfe9a8b107c6cf4d339c6a340e64f817b1add33960b7817d1bb930a609c81431b2d301e4e5898906ee26e2329c6531b512eee6818d4505a634ca533ca6716492156070915a8fb720d448747c382ea05dc64a46778f623c42337c17b18ad14d609d81471b2d10be672917084ef39d47308e811b4a33e4130c0d705d9006613080190c0a2eec25b8c2884c322b400cc4b7003214540af86050cde141c2848525094a098429a842f10aa09dc33b8c1d0d4338d43508de48a6b1fc433b8f0084c33bcc0af84f1030e065407a80ef01d23bfc2178605094a247448c8917124e244429a85c30d4a1f0c67c8c071cea09843ed4eff8c0a12940af8c23281921560af833f07b912e6078885483f712e48f040199dfe006455781fb097219ec8f04f11a14246fa614c15f09e214946144eff803218145dd815f09e214944568c2998461b4478846a19a9e35ba00cc4b7003119de07891f310a915566d1838a8693090c99e41fb8c0a15242a3948c8033057c30280190cde195c1a483ad077e1ec458281fb0cee46fa00cc6050032141c2aa85490a8e190c2d78591231e3fac1c5455582be00642aa86570cee1a8447e838a8d430e6c35083da8aab057c32b866f20ee15541a483af078219dc3d891be80330e7c00c4b49a3d62d22368ce351ade05bc6f240198cde057c36885fd0bfe0064066833f1f6100660af866f0da218142fe84a50a12141c00c8c231ff6368c1218c67104d0066302866f0da217f4252821d032a03d40778c2300312c3e1f790fc961b352c0b78dce82bf0e7c0af91810a4a057a176c13d0019057e176815f0db20a2405a42ed85da197c58782bf1dfd252680493bc85db12dc1764653a296194c0b88c2885db0e7c176492d92aa25241bb892c85db0bb4302914d16193c46788891d1236145c48c42ed8db213c428a82ed0a1e22b43f88f109f3b240c18b4f11924e247448c8925122e19247f942ed8d8a057c1c583c3096a143c176824c98cf319c6298c3302e2345a629c16f02f6314a633cdb718ce05d48d242eda4c616dc7a741bb9e2206ec1764e3da35e413c18c4d09858a3c42681c3a505b20b5471e4cbf846a091c2ba4c23a30a475424789f6918f011c65f42c385860bca2fbc2451f39057e36c82890bee445c302815f0a922c320afc5f70db20a2405880910a2617dc36c82890162024410791e50d921b1c2dd824723b20f4c0af928c8cef054c68145f7961e510430286d9161e47944638bbb184610ec285815f0bee19dc2a484b70d924e5c286842f046234ec17689129847479425b843b0db244ec56bc50f0fe1231e36491e508761b6456b47f18fe2231c61193851a11479658786d90bee152425984b50c0a0ec48a68f250bae1584286906ca297194c6865149989605ec6874b0f8c0a2c3634d914a955f01fc8a44895912a2c445578b0d02de2c3a8f0d1e117ed478e2eb91a2a3c30b7c8204e0583f638124a6c94d12e60dcc4ac4c0b981642528edc917092e24728ecc6d911592b9e328942284b316a42db825895af44ec9fb850a959f2b3c5738acf091e2b5a8e8c5a90b6e095a681c1350cf645b2680cd5902de3762559c5ab1565259e2d393b692cb093c975495f9a063402217c60512ca259c248895e883310bc20c506d846e41b28e4c16f1a9d45f60ba8c66a0830564816468b8412417a344c6890c5e1a2a7dac0fb24cd3d7615f82f29e4b47449a643a59c7e399416b8d46849b0e947ae4239849a08e2723c98b06e62672568cad114311f7634d87dc9a3b3ed468e8d2305a634926a7d15f1e4a454269dcd3b1a9e356416b8e469a77353c16a82d31a7529762e085c514b939162e0917d0ca2))) (q (q (ReplayFast.packedGroup 6 0x2054373889aa2ef0dc43614a9586fe0de454a51378db22a9a885c6410d4543d60d2946ca1e73a6c6cd84cb1d39221e2e18886a18b0fbc1f190bd87ea1f82828c66b201a171c828508d8cfe42060ec93bca0df12f4179505b814604640c250598b8219242ef947320a3464c40588090fb21eb43f084c90d0930de2ff885a986730cc61b4e7d84064312730c3b10cdd392e324918b218138ce4a283169bd3174c411860d1cc1365e7898f5c9adb208c693c60d20d900766b485d523e60072630d1f716f90a8e2fa82a326451fae6af8e1f02de3772361c38f0d861faa5ebcbd71b2d2e266628e0a96970cfc75a4b2197122d2c0bd8b20989f392c73e4c2f989e349c630816f185d34be6978de8986f348c62e81751b59306e60d8e08958732746b6817b1c652ae655c8ac318d605f461b42cd842e0b340d142a78a12141c1534fff8a0e368a048d117016202442894f998a26416c7cc4c8d9baa355c0ba8c8c990f321c6a681751ba13fee4b280b49f630dac1c545ab8b5616c49754e819d6a479254bc0d321dd298e71b8a631bcd229e0f181e91ca11d763ae8e80844f00d40f48227114d1cae0ce88e482cf022406c8a9702ce12343954f918862490c6ae4c2d806e00d46164de583ea06e2637cd1d0a6234ea256c07d00ea12b2021cc2d008631ba090d18502412aee55d8f909adf41446dd4c9f98da14c464f4c17a1c608248e1475d993e39d46b78e970eba3792453c0e5114e125c7ea4abb9576305a7c8cabb1c6d161e2c3858501013cbe0438089183d09be23486230c2e09ba723cdbb0a5a37a24bcc08912f11d7645990bd0eb9301e1b78c06914f03940f488a699a7098c0f090328d271a643498644982f38e42958e34958b012c0228cd2952f034c0b3919721e5298e6d38a7519410ade2f982a9056e40ec8d9436f9c8e0dbc1be89de94c31b748404a5fa0462872528cf2f14be0e041bc8a5094bf298c1ba8ac4929b253460b894d06f20dfc54b4a5794ae297c5304f7186664f043a34f67a0b20f4a797c973258a24c2560c3d315820f62703c379007d37f603b81bc9aff19d495d4ce7847e0f4a031c651057a018a0ddc23f0375335e09f814b1afd0bb66738e0719ae383c6c182ed1bf936560a3813b1b293c5e25084a31e2d3c561f985791e290d5e1c7835695830cfc36f4ab58c724afa54ec371158125764ae8a9d06f22ad2792c60121c5256e54c895313020dcc4ad47d78fae5122570c079281d135626a8ae09dff076418b4ce79dfe038406a8ce69dff381c06b8cd6930b03544c24ee3827a360a767c2b9228d380619983d29b8f44543974ac9a102190456447dd8b9e1f72314c6250c520f72524c38114913696a2d89de9ae719248464d49881a43f253dc66322ee1a1a4a3c3331e0d10264a3840914f5350ea51841095ff135457f43458b9a3ac21a1c3450685350603e910a8c3f082c019451f81aa46c21f3c3e70a3d184e309861e9a07280c7c5899e99f317547b34ccb8b5616c43164cc78d5a3572641d0c301664a4c048848498ef35cc651817b1c71306e6a4817b19052bd66f48ca302ea35ca39ad48f01c21cd2570cae1091a2bd260accc71836098c1338c14983731dc60d4cc7995205d4656ccad04c6099c6634cad999609946e34ca9995235041328cac99e732cc1328d4299c717bc633c43b0b25187e30f85ba98a70fcc2bc8f2697f7173c5fd4ae98bca17a49c58ebb15d12fee1018062960317cc2444ae781c2036c6414adda3b23dc2569c1d1062d20767d3881c95130134029848086870d0c04046c39d9e1b0a29dc53b15111f762e38994824327b424689fc811b02340908605077e0f1c58293aa8da710dc8a344dd881600ca26ac4dd15ba124456942a59602340a090c08d0242140c3028fdb1dfd048604683ad078e0efc0908fb11f223cbc1528c52824302341a483ad078a0f1c3ee84c50242135c26a8bfb03f6308c6994121983a1b4c6118e3509e212dc6b78d0302420b445734c538a0214149334bfb984638d46d290f523592c062978d7302f6328a369c6790da5223e2e092d512751f7604684370c0a451a350c5df0bba28ba2bbc17117090236302808d096618ec2d485490a063fea046c08d079215dc28184b5011a057421d860507820ebc973811b01d2225c33e835d0c8a04542878fdb0d424f0c27746a1a24e447467b82bf071608746118e7519f22fec1ad80be8aef12dc28184b5011a0574302900502364a8c44b8ed70aee308ca068e008aef19f426b912722da447428985b10aed137624b8adc86b733cc131826719c50c2e77188f2845f358464c81751bc1057e1178d4a811b1814281815f011a1b7c1d88f2509660c2c3ee850f20dd0c2e287914c811b057c21d85030c0a12d428284b3011a44dc2c691e307b60d6c79a838a811b057c21d86050cfa3f6c58084a5012602340fe81f107b60c2c629415f82be181428186df07624e720afc6050876057c8e2916b085e12dc76b8c230da21a820afced709ba47ac282843b0a0612dc2628fff1846223c633815ea3d7181476b84a49fff36ec6988d851ffe44e2447cd911b9e32146a5888f1ce93ed6076924a9d8b0f7c20f84029b3f367c6a54c758a261124762498d892e26325ebcc7502de35e4666800d1b910236580808d1602024c7da4b01822a0d740b644dd89ba) (ReplayFast.packedGroup 6 0x362c1d88f271baa3a92793d0db236a47cc11d85d50a9217bc7bb8a8924b63bee29484471c313a9686d86df22d63eb48da84bf1d4a01d4719812685db335c6ca82ec9d4b1b7c86d916b1f5a46d4058802920793a2e0868f509b17362c6eac07700f6474a6c5c5d51b1615242f792eb00ea049c25f867f1e45362e2ea91a507a646d41ce8c47088617cc25e84bf280a4bac11c80791b15311e29491b50d023d6c8da8dd51d163c6c03e8075188d376e046801898d303d49544c559bb631a40bf817318a93a8e5788b1295fb2bf41904e9398ae462a746d11113dd3a2e0ed8681063934a60ba8d289cf72e1c5b78171163d39be12893db04ad36ee07793d49b6b36ec66d926b1b6939a60aa91b52219398e59f82eb04a1396e1388e57848e30f2718ce31237d29ce09a802d022629ca71ac643227938c603d910c9c57305c8d74c8780da0a1c10a9286985730ac6434e2787de1e82712ca351362271c80989da9c3b009c8188d869c3746d489e4dd39b5a0c5a558c95d21ce27641bc83711561353652487ea9a0f108c7374cad995a3532614cc291a0d315e62b93e71b75315e0b9817f18ad322e7098dd302e2322a20ac62d086217bc20a4e198d024792658ccb11c2537fe9728c3899fb40b4820813719f935666ac8c8f02f638626facce502ee36ea61cc883187231b40c08d309bdb10b421984e70c723bea6b8c17b1ae137ae64f81711add378e7098d851b7634dc71a8e2b18da37fc081803b01be377e0f188849a3705cc68d4db59b0a1fa46984d1589222a52442c13d110931466288d1502f636d261acc351f95299e5338b769b4f14c49e38de6817f336c05f8dfe9a3f336c68f8dfe99fb3a0c8be82770a6233f473b8da704c2398a6e6ca4915a935e62d68ff69aeb17cc980862c988735e40b88c429a1f108c2138ea4989705c46504bd7885e257c67f8bd70da130f607892ea985730ac0bc81811a1d30ae6158177189530ee61e817f02e630ea61ecc3d02f235d26d9c1a126f536b62b9932c9b3b4dc414f4d99a36a2ada6c7cfad20ba3eaa6a9c44d16d11cd629887349a7f39946cc4c5d9a7e363c62e4b439a822d0c8164d3f82e605fc6254d2382de348a682cd051a7e32ac1308d46995b32b40be9342991332246a94d8f82f236b26c5c8230b25224e34088929b0f2c4c92d4d5b8296050c6ad4a9d82862a723c3cdef18be37c41128fd487db34dc6fb829f0eb21d5c3c386f907da318c90a8db2990337340b88c8095433a4c5508e1c8313335c0c482ec9aef473c11c4d6792be346469ec1e91a7935961d88fb09ac707840f48e569aa310942108ea29937326c0bd8d649a330a7c7ea8759084210946ce871f0fd2358a685cdeb1bea077c6f64c59a5c60952554c26720552a7609e8d04952b2a5454e8aa8984f309c62c4a898476093c2dd44dd951213742404c47816200ac20a456d8ada225a61fcf910ae6225a002c049008e00146c38c3f1b1e22946c54c35988e30d40b88d18988f05ec0b78c54984f311c61381711a15311e0bd816f188d34f60f08d3c9a4334846d54d179a2e340269bcd371c62109c7124d37885210947134d2d9bc605bc6b34a539aa2426c6964a4b9aee386a01cc037007234da524ca4b14a6292266bc14919ad376e70d8e5b1bb53756018802d082a01f40934c979bbe05e464b4d2d9c1e050c0a38d2c99bb45bc66e4d99884e3a2a65dc047008a32ea6abce151baa05bc6ab4c919bb632440ba8d5a9a4b366469281451c35399621484251d19337e024804519bd36660a481411ab534066808e189aef4e6c6ed4c419a0a35dc0ba8c409a57482c5be4cef9cf636647348d2b19dd396e0b88c909b8b323c6ec81711c31348e6bb8cc904c23712656cd0f02e6348a654ccad02ee32a2708d03319a6099c66f4dbf9bb235640ba8c8e8087010c1128dbe9a4305dc6904e0d83ee06e2551cc6f154536de298909e9a57098472d4ceb99a236046fc800d1c052bfe6758e6489ab135457f4d179a5605cc0be8d169a5736dc0bb8d2a991338440bd8c8899db012c0228cec9ba310a43794d4d9ba235340b78e0c9ca732ac0b78cc8954314b42958e18953f2a7c5504aa9952a2aa2724d2351e4e2262551cd5b05ae392254fca9f1545364e25f91ea9aab35546e9817519152b5656a8ddc99d733ac6c9800d1ca547ae0aa902c98fb351c63e81751b952b9612b8251033a4b8c2614ad58f86357a566cad5159a125c5724ad589222b528ecc2030d524d8a8e1c51709224fb27a3cf331d2b3d1c8ea4e1d9d2a14c470e51b182c6144a8d6c1a9007920761c7881d280d223e149888e9e7b178479e51978cc6192443e4a4986f2292254dcde7278e38da535c5eb100d1026204837f06f229aa1a3c3470b1638b404040bf84ca02fa525ca5314962a6a529c37b06e20dfc52950db8166504c05a4c49a67205cc0bf8c48990717cc6414b0b8062105a336c66d0cce2c2a7c4c5cf1e593d2e33f8f8894b7436c86090b314b51d469f187511e95462e70f8c9502e23772525c37106ea292a8c2c6490d093cee0e19134892749bc22ccf3b21810fde3319394840f150435285c10c921994a398b45101620243ec87af0f5a4da42b2860726ca1a140f083f7092611640a586ef0f7a1d241028207038d116e4018ebd1f2a202c3d787d90cd2159422d93fc9137)) (q (ReplayFast.packedGroup 6 0xf741c59325221210bc1ed8249073a08743028529098a00144af800d0876134c25a84b3118e12a48338d39252a338c0ee8cff053e3f543ac871f12be323c6b3812d1a8a34b2006c681001a13b40188c531b5a353c26140398a1e00e213fc5d50bea4fac715906a84ef1c44857403980721b7a125c60d1aed05860b08d2102e605f46864009853e3f543ac873b009601140048ced19ba32ba0cfcdef03d234d40f2816f1b7905867018d4702de372a01cc625007101ee26b8892807314a4002807b09ae2c4c01c83d3071617540b091090d1609542868d2682c30e2c10e84d714a6138430284c5085e058461a865318662eec21481e9053e1d647e784f90a6222345628fd482c30e2c26b8b130a1a183454440398a52135c52984e1098a0ec465687f11a2e442428690f102c202cc52480b50052292c03b81b9061e00e4670819f1a7a079c71f419f88523744637923a82c31fc426b8b1309c2013c2ea83130976045c3068d771b0e4c4c87e407b8a52001403d81611fea092c1e9838b0baa140403d850d096a12cc1f1827722121a2c44a82551e324c5c6b6819f1bfa033213bc3d3071608744af8605098a10bc46382770ca630cc5dd8c3103d2346213bc3d3071647cc70c8317015a3572125c161000a0ec468b850d073a14a403d8ff50fe2442487884b3096a47cc2808117095243f41258a49016a318403b8f1903720c245248cad12be33ac86a8d051a460e92125c7f1011e1754056825303ee499a0b0c0050a521a042768c53098618f432d8cc3063901ee2828160800b143c002400d8716175420a92c6800b46d4002800d20ee3db40aa92a9024e4014074810f00f6148422184bf00fe092c4a2831d0cfe1652125c4430a420554093802f25fe29a420b856f1b2501fe0aa8127005e25a4a0193791b2501ee0068155024e009c01792a900ca46d4294807b073a386203dc155024e043c0169077236a501434088cf063a36b4276400d800a0f741c583db0afe01ec25e84bf073a12dc10e91b5001a01fc125830906222e8c322424b88f611f488390ed0496419c2c6407f819a09fc03b8800801b2e2442a8cfd00fe115c006830906224eac322400d991607a405f85351886030400690ef1b9103066668171183d01fe2528529184609dc34084ed095236b203dc00507b60e7400283dd071615fc302821d07ba46d425b84bd097e030403f806900ee01ec0ee8581024e3574a5681f7005e009c07e8c710f42031c294841710aa115c14282ed19ae36547718e0e85db0a7c3aa87030eb21c7c176812918850bb60948c4519690a1665b82ed10aa0fb41428c81084e341a142cdab18b635f454b8cce818312fc40080c104fe17cc239932284ff14a4066868100ea40b2060c801097e12f428685d51d5a030412a9067041635e421c85930cfe3c8c81682851a81030642a8801097e12f428684b70c0a08748da823720da3ddc2f78529098a1a04254902d1686076c09b8cb7018209fc2b8829f291e017c6b18d8903c23a0c58d8dc28ae31d6438f812d188509fe69b8df71faa00ec01a8c62818333148be40058afe00141de84bd20ee055436f83c9024e4aa407480c11f663db413f8fab050216dc6c984bf104615c213fd1b5097e38ca060c02d236a17548498251037a15e476640058dbe18142bf91b5018201fc034807700f60774093802f005a009c13f838b14920f4c99b84b70a1a12f425f8c5519ae07dc00288231a56031c10d87570f42184c39ac529082e500a13fc0c10afe09fc1d891b528d10fb637886e50e0e1c6c7598129197109fe0fb825081831b7c302857f236a03041c58a4907a64cdc69584b70a1a12f425f8c551bd2335c0e0873507da1d5c002c62504ba31c469f8d8b04fe00123abc5ef266e31c48da84b718aa335c1c68d2b0c0a19fc81680750c4a186463f8097197634fc3c38aff0a622be21f6d3370e6a31c48da84b718aa335c69586df0c0a0fb412e8d491b1609fc002827d0c2500166388c7f053a40ac3ab86f90009362e42a8cbb2055352620e859287db1b7c1f686190be634ac2dd862519df164c03c843111b50fb61f685288e6b07a40f28e4287db34ac340902d00fa164a060c6df0afe0fb41e986df0baa030439a820920d645942bc81bc8e6b1b7c06087350bde20042ea91b50a1a12f425f85bb041e3ad418b867f128a479414290fd081e14a2647cdf71c463f52623c56f28050a1609380671a9200ca060c8010dbe17548da8c471f5a17d4104906b050a4c5c801824b01823bea623c6df236a40f439ac5d5236a36cc18b43ed9002175410e8605236a0ec4849896704a250b455984b7097a12fc0ce820f18aa06f4312854f0af24cb439a802f004203f43d0852908ae31fc62a8c47266e0fb43d58aff991e05c46ec43eda6fe0fb239acc7f236a0e34093806700ea43f404b83f515624cdc66b8aff19de1cd46754cfd946228d43318e24988f31746248c3b15da07a46ce457fa34a436c6c583dd0476093c2bf8c470a923c9c294867d03f633f2793c5490886431a67ed1a522d646d429484ed094a15248da850d097e15d413b8cfd1d4b308c50b4c479b1646942bf90db07ba093c12484bd097e15842c6457fa1b646941ee823b07b60e746ea90db236a311ca02857f0bde3ddc8e09322988f436c8da8c47280a3dda6c5d0db0dbe) (ReplayFast.packedGroup 6 0xf64695808f897e49c201cc005001240c40178021004e12fc19d8039100235e43d08f770a5100e619d88011e2e00e2021c5290d020baa004c50f0cdd0016002852500120674021910907de0ef436286c7190e433c07788130a4a148c07791a51eda44ec83b9405063646fc2d5863d011e412c82684c2811f023c86f4043800a1494004819d0a1e148c1f783c9077a1b1424f8a491cd23db48d1913b20ee30ac6488c7d1b7e356c21480e50b2a31f46468e3d00860bb496490cd042a458a021cc2b03d230b40228267236e010c819449fa0ee20046c98f6d227641dc12885970ab2156c57243ef800a00242919077073e1ec498385ff0d963c4413fc14f14e5002600285250a461434004910904fe0f6c1e986c50d8e0e2c544806d0a920fbc8da8e3087df2c4c3218aaf1efd09fe1cf8004801314340ce850f000a1494291851504fe1b1436386c907a60024252838b097a12fc14c8c2307de2db42bb8b1c87df41b481683eda0ce4d5a1cac8691fd10a6651889c7142e28cc4f68a0b13fa1934a084009800a1494287819d04fe1b1c36483d30716129463f821d0a1a1ad45dd88950ca630cc617906d03d2002412e82990eaa1bdc1ca40098a4a148c0668a53186a10a46128c3303d2308c7ea8009008e23ec3e58531203100266128c3303d200247ea8c3f0092309a066c5250a46006406642d38e4a18b213fcd130009067656d800480f7251488e400d829e45b4834911d15dd00160ce850f00f600347b69077030e001428a86df07aa0e34286827f05a603bc409811b22d6433c1d2808f811e4a2a1d2c5950b2e08dc2b590de85a71b7c7b6907715aa3734128875d129a2a6424885970ab6449454a85212276130a13fc48b238a2b544ae894d11222a6211bd10f1d6e14a20cec00d00f60ebc7b6838b033a03bc40993ab0b562a240588029252a0c5a0cec38b001a41dc400850f07920ebc002807b033a08dc7b6850d0b2a165c2eb865b09860fbc892825520d616cc107938104fe013c0a7867f0f4249da13fcead0b2e196c26183ef0b2a19fc74042379eda44ec08d808d0a4203bc066940c833b3db497340cd8242285a03dc00d00f6433c03d800d01de00140ce80cd102645ac08d8f6d20ee08dc294827f077a363c169831686270dfc1bc89b885a7413c0ed8573221d09fe99192f10bde43e42c9855b098508de03d800d01de143400280cd102645ac7b685f328064c9453483bd262e3ddc1058dd2833b0334077881322d63db483b83c9075e25a46c78ffb0be617bc4498528819b03bc0ca80671eda41dc0669293220217540148027011e470476d82530a8e06f2066c0ef032a019c08d8f6d0716175411d91010052009c8e08b131db501ee2878605001a001411b8c2b00f6292463e8c2d03d206746df80e504fe03a4409811b153a32442148ad5019a097481580471881033616980cc837300a40dc42d38e522d9a066c0cd0be6186404b427f949231f46df80e5185607a4616860505da0b4c0228d5b192210a4554827f19190b4e52482ed18fa36fc0728c2b03d230b43028f6d2276135c2598a9d19760b4c6468aa912f210946eb42ed995630640ba8cc885a7292413fc3bd15a9067603d82370a1e0014524862515a901ee11b800d1eda41dc00285d5261a259c128942d033a06f413f93230af20ef4737872b098601ec89d427f801a41dc11b850f1eda0014755900500ce09fc31283d4850b0e3c6d2837f137109fe83b8251285a06740de820f0baa2acc1c683bd0af24acc737803307c60fd45588ad4846f143c0068f6d20ee00141e483af07162004286827f050a08dc8368f770bde14a42c990f90ab601ec26142858a1a09fc83b88010baa09542d98d79200a03dc04b85d504aa35e410e8d4108ae35540af8bc9045e3f5c60f8cb302ea333205ecd41200900e63d08528801b143c0028039001a003e36f866e801b001401c87f1001a0e2c2f98c33112a1fc4221852120da4c5c7bb820f0416003c312866e801f30942ea821d0be6181432981e90fe2115c63f8bbb0c5a0a7c1d887590eaa1d7c3a287030f0a003c23d80c7051230d4214879d093e31442988d2918c9003e0f48457280636b46138c15038e240400780bd0dd6304c0bd8ca68073003401c828508e203cc94982d327562592142c039050a0e2c169c6df07b90a1601c800d0886001414283dd07b608ec1278f2727562a249ae8479275645ac16983130cb61632169cbd703e2076c2b6904e850b1b7c01cc00d0a4200142f9803909464a4c058846d0baa361c557948a807300342f9803907ba4c8c1c54039801a17cc002803907162924630819f8c324dda01cc00d0be6110c29080050baa00e41e9823b15123c9c2a5928f22d6500a01cc5f3088635dc10e860508ae0ec465681611a2e2c1c0f480e522d60a7ca0187590ebe1d9c3c281611a2e039465681e90c0a11b478a828914a60ca401c894d1cca127a01ccd1d195a2a8c637817305a63702006c50f00720014337800d094a003401c83db07ba00141c6836d0a2a0e2c36893ab0a1a135454f886f15a22a24331864d22ee0af41ce860314fa1664548400d80720014337800d01e64f4a006c03907b60f741c58249221208743028529000a10bc99285af001a135c2708313061e294c25d8ce11a7233fc0cf8fd50da2343c6a8400d8072))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c463d420b8c36311a0d1d1cb16222df40c08b3a833f0e5c002416186fe0e044c440cd862e46ac0ed40bfa36a0932058ca171436452c50e407d8dee0e42036c0c7019e148414440299ade379a004c029003e009c1078eda800b0014004806d00fa143c0588c6921b6189c25b8c550dbe148c2928a49094a37145688ea509ea2b32058c00500fa0f3400491b5056202c436f86c71cb502c600282b1001201b403e850d167e12f425f86df0d8a1b1c816823107d901f6004850f00da01f486d800518d23a4a03ec009000a0abc05f82b1048e08fc15580b1004e049c25e84bf00fa15842cb40bf801201b400282af2552023e2878e9280db0e2c00283c700120eb41df91b5055619dc00282b10542091403693ab116101b6036800500120ac425e8245047a12fc2b0850d236a12dc15782ab0b1a4d5c639823680db001415882af08210026002806d267a002400280f510260f441e583b920ee19dc00282a100da023c00480f5102645ac08d83c507960ee483b8f6d27563f1c8e28247047e0c5c05f931303b502fe65f8236811f001401c806d8a1e002400283c507a237340028009079603d440983d1077241dc33b800500120f1459f82a100da143c1e883b920ee3db411788b10bae165a036c005056200241e2850f07a23732004c0050012143c047806d15ae149436d86c7094a345c05f8c611cae4cf205fc24f1531023e004807f8a1e010a036c00500122b5c28780390dbe010e3f58df51a3634c201cc2b126790026002838b078e090c0044005800a00e46dd80bf236a40c40ab90db005e00b4013810f22d602c403c80f300fe48a404783b70086148c2928adb0cf601b4209902d0642196c8259332808740c40139229004200bc0ab86df008612fc81687a10cfe1cd2021c443008644ca047d031004e436c9148dbb011e0f6203fc039000a36ec05f9031004e02c407980791baa45ac087802d21b646d41e18249047601fc25f850d096e12f483383a5264a17bc92f40bf8a1e00e40028515017e067c291852515b6442406681a307861b1c0b08a4925263184680820b0496406c14092eb03b2225a105c0190531068e10580cd8072067c292910915b6148c05f850f000a01b40d183c302c2129468b80cd0497308c125424f9a2a2532125ca311532355c1258a4b04ce2a1c27a8a848347067c01c8adb017e001419d83d90f62092412782ec833f067c36f81a3041702fc105419f8072068c05f80050a1e082c1e1819e8497394c668419f94923184306819e84170e2c1ec41a383461b7c0d180bf000a0cec287803907b2092411d824f04964eac105916b26ba0a042948303060a30fc276420ba41a082c36893ab052a0bb62c6865b1d850a5628685bb0bb60c8c28a8f270ad608dc88f864709aa29ec568424b896636bc855420b81e61294925847116264bb20d1c0bf000a14340d183c3041617d487193188417001401c850f0a1a068c14a83c30baa18341258b0704a6496c10582ed016201e4032925f0cb6447c26192b31a210bb601c80050a1e14340d1824b0c1a02fc18d8295241a0f0c68b8161043a15e417690ed07e60be4654840885f334e40728d571a4a399466f8e1119a6079471d42ed860615cc11b42958a1a0cf42598ff505da0f8c294868107861754306824b160e0be425a925b26de1e820d1c515000a00e428780bf0a1a0c6c2ea833d06760f647bc932306da0924584920d0be617bc29482f9034601e403280ad24be196c71384c283471a0408b93230bde176c6bc860518e613b4027830305f62e840d183e30066020c67f86d106b60a546d38d0b1a3d0be625984b5229d0a5650c8a7f0a760d1454540bf800a143c1db83ab1a9a143c00283ab05fe00e41ce920d05fa058417c8301073e0edc10e83ef082a345c3f58cfd129a1024248829519e6339405f441581e610421f7c33b0baa0c6c978932323be17cc2f786450a5223942ad803118ce105445f431b867a03cc880801f115d0bb6290928c80ff0e7c1764039800a00e41e783c300fe3c1c8188157097e0fbc362831a87df00e400283c3079e01fc78386df097a12dc25f9031005e055c1db833b050a0c6c182867f07de1a0429443ef8c0a12dc62a91b508ae14841f78fb314924cdc6e2849f0f5637c462f8d7b044a12a21f7c60518aa0874986928f1b1a0fbc0ce84a998fe315499b8d3f1b8a1eac70b8d811bf200ec09f8cd287df31fc24f8c49187625341f78c96893f3a1c3d58e1487df2ac4298800103c237ea18dce63205a29246954285a06200848da8f170a521a045a1407f87860f3c56b4039800a00e403f91b5206200b40878285076a0bb2142c039000a01fc818810f005a46d414282ed867619ec57e42859e0e0eac749407f80fe00e4002850f0cde41dc7b683b50f62165203fcadb00730014287803900fe3db49ea83b5078203dc074822f206200b41428a491bca3a5c41a8999131a264a142c02d04a2398c5ff86390cfe12f48f1422f9b9a2b5411792cf033b2574142840880ff143c00280390cde3a4c1c583ab0a1a12fc5c48c572062009c010802f02ae0cec40087a1205a14a433083050cfe163444b8f25018e38941ad89b5135626a47d289b68073143c00280391eda4f541e080f701d2332c6bc8969275a37346c9868100fe14a201cc50f000a00e4004838b1492) (ReplayFast.packedGroup 6 0x12dc3228125097a23f42868515017e322c53180b1019e09747ce8c7111aa00a464f8deb05da30747468d851a6e37cc0b284f503ce2212067c5150162298c33082b91d9e08bc6f584f51bc6240c08b9186817f184430e400d8a1e001400782e905be0b94038821906da197c1ed800d0d9a1912006d16907b6001432f82d10a2a12dc2868645097a033c006916b18e2322c11e8bc9016a31fc0cf80bf14ba198428a839d0cfe08dc11786a1093613dc7df419f8a2a02c205ac473094900361ed85150162067c00680b5022f045c44b40bf873a02fa0cfd2930019033e1ed80050cbe0b4441180cf22d6086c14480291d0608f45e4827d033e34da144c00505a2322c5e4823d04fa279c50983e7143509f663f8c71046f0c44340923b0a5211ec6c6421b97520f6a067c0050cbe208c28a860f019e02d403c8077046d033e1c6800d1432279c50d8993143a17446b9400f8436003c1a4800506660864007807104fa0f6c36f80050cbe02d4059802b1e6a033a13ec219001e01c41b683b121864a4c217850f000a02d4059802b004e09f467f8cb103d23cd436884e500ea001416885150a520a2409a8457016200a46d38a9b1a6236d42798eca84fb001479a80050cbe033e11d82890b4e0932036c67f26d60bca007c00500da143c305800e80db143c067806c849b14342dd8557098501b6002850f049a01c410c866f07860f1c28682910c2601b42fa82830b76174c6cb406d98fe194c61980050c0a30bc168827d1e56138c18a8c2704c6030409b8a53026a009c036427d84fa0012148c0050a1e19bc038865f0a1a184c1488f2b09c608ec29488cb1e2a449c2614291800a143c126866f00e20f0c10c827d9e3a19041798681062e08ec2e98f12846f164c08bc56f046d01c610c80710b66045a134c3c70cdd01c6038821b8c1600120d0ca3109ea282a067c6db0cdd025ea2e82c3043501c60028383043209a4172916900e2478403880050cbe09a416f864522d20ba417283170d02068402885b90b5a001432f8529012e085406792ff1fc2158466140cf897a11ac09190fc818307a414e8fd30651025e0d090f7265901c6002826905be0b941c185b30b5a08641b683ad076201c487f809504fa11ec10d80cf012e3d6444b4071800a197c3228311096e45a42878515018201c405840c1a2d200144628d79087212dc2878b890b5a00140928cc7191608f4060917c847b051c11e4269800a0e0c287821905a2003c302824d185e19bc1e183c71866194c0f48269012a3c3c613826305220a743ac87672482414c529824b89ae092a148c0d1253a31fa134c0050a1e093433783c70ca60f0c61981e9001e1814168885504d20974140829d0eb21d9c14883151e550a46619895f1e1109a6002850f049a19bc1e388550ca60f0c61981e9001e181416882691e56138c1258a53062a3c2460a87690eb60a72134c0050706143c126866f0786086478e864105e651740158f35000a197c2948269050b41fc261426985123c0c26c88da849b143c7304219871200120cfcdeb189500361888070800b00340024189914e3962097c37b1395045e2d69376800b045c85f8004801b00140068385022e02cc10c8f4e816302c450c4117801a001453c9328801b0034321850f000a16dc1b4836b075e0ec45918b8b02e22dc2038cb89191603040c4917c801b143c00290bf00e2143c08b8005078241dc7b6819f28de3e3c7a780cd0b6608642ca800d0b2d02fe5188a33146a26644d8866314d501c62878005033e3b9408b807106ce1fc41b2863d0c820b3c81690311ecd01c6002811705321b7c1e180bf00e101ee25f902c80e30a641e1850f18660f1c32981e9033e30bc08b80050dbe1ad4362946f1dca0d2c7c78f4f058e09340388fd1072616e410c91af0ef61de461287670522376c61a8a53065e30fc0f8812f00f60a14134885509ee1e743778c51008a2b140b78cae825f04bc9ab8b0f00650a460f481170a1e28c44318a171332271c4d88291064e1bc420e84f71df230d214cc117000a143c0cf829885db052c6f58d8500523884081889c853319bc8da946f1dca3e3c7a785ad05320f6c06681ed062d0a66337833d097e40b425e867f2656163214acc49266d06f64b3825115663cfc0de400d8cfe196c00642858c7a0dac292905e84d330fc996800f0cb6412c57084391776236c5528a9f159e295c9888a7c822f2b6c08b40cf819e22c435680c6822f00142878117217d093e62e8a70847b04f40a58d8284773dd42944117822e46d42878005047a08ea08bc50f000a08ec12785290a1a0ec4a3783c31e9e0b1c75a90d9022e1a0410c913d0066138425d83e2849f143c0028f4f03fe3e3c22b823b07920f1c32983c3186607a41d88c2f28de0e143028ed7047a092c61a8a53049e189463f8bbb1c1a10a4612839509ea0a1413482630af24cb46134269850a09a44f28991141e281c3bf89be850b2284815424f8ca607a430286251c1a2eec612842918fe215c3d4424b8876448a11ecf8f07860ec4a3791ab1d9908ee2878005033e08ec7b69077078a0f04a378f8f1e9e03347558d788477067c002850f04760efc33784b7206212fc167836b1af207f4142423b800a067c287946f07b60ad4154866f236a0332117c9b31472266c5358a368183310c06082611b92)) (q (ReplayFast.packedGroup 6 0x20c47c187b90a921a0c2a591b503262e1c14a92b5098a4a3a0c9c0070076064a12cc2591262294445e42e5a37a143c602883285bf001c1f2896114a22b1a169cb9d0a622e6a055c007240a02ac5b642cfa44e2c42159cb25166214c459940e580b22e140728b76852b2e1c5a884fd1705077e5cf81df175d0a460f780710d06001c01d86ed1f721be46009283163d0a2612c800707ca151c5638b9512c6252c0d4892e850f0a243b681e51721093e5ab824e84fb0a545a38b86847b012c0228b2e83df001c2128427180101c613e807102ba401413e8071047a0f4434f864320ee0ef40f790fa847b09f4038815d213a16bc2d4862d00e209f42a3854920ee5232038c27d096e01c414381a325ca08f2143c27d05221a7c1598287164222540388643059e0bcc17886d90a92152c13e8503285e16bc2da85b70a8e062c811848920120e241d88f1305050b3e2a4854b04fa140ca1785af0b6a16a436c818b20461224026900904fe0e2c1e383b1182e41aa148c2b3050e2c8444a80710b5e40740c585490a9609f4281942f086e16d4321924f20461224026900901da09fc16783431fd60a42167c5a90716473c8354287850e0ace13e8071086e44048e280f3003e1424778429d976a2d840b98b7680e309f434d85af00e240740c5850322e20a668118c0e80e309f425b8071050f143c44a407184fa142413e869b087616bc2d491f322d612e4605862d294a445c0388b4884fb2c4c13e8155200a09f431d863f050e0a64351428784fa0a7403c806514a909f658985470a9209f4159841b050e0ae4161d4ab1a850ae631f8c05231e517c273927309fe2812143cb13050e0ace321863b17da09f6287827c850f0ce4783424d800e00ec85c8149049909f65898683000e18fc31d833f0d4609f473d8237084e25f4143804f236a006c0858e2f05a2020c93984c5052a13ec3dd87b50ed61be415983c706562ec45e68b15114a2e42159d4ab17e22902143c33f295909f6143833f0c7618fc35186dd2376529436c845516261a0c32185470a92153415982ef21c251c40fb8af7043a164420e812300262c9c84a852909da2f1c5aa82c304fa2e1c5338b7716f2052c15c427d800e00ec13e8b6302e63fa45b042c3800e00ec5be8bc5176a09f47f442b9800e00ec8198df703d22d8a159d1bb294a16dc2d491cf024e009c49f8ef6850f16dc321863b0c7e0cfc35183b1078e16bc159838921860a1a159cb13053f46d4a564287850e2e8c87d429d879e18fc31d93d50d450a662a385491eda41dc5714295829605245bc4291965a441a144c76d17610a166d08b0484ff16d42a6854b02d6395213ec14916de05cc5f1424f970e093609f8b50847b31848fb8b5f02ee2cea11cc1e503c22e3211bd20b1a562c440bc8b5e845f01ac03284ae8003003400080050cbe45a488f90a4843304447a8400195b6001479a800d000a00048b585290a1a17cc236807901e6500c04790f70472105c01580b283673c743a383170cfe4e4a07dcca503023042000c00d000a000415882a901f604861998f710e8e4b0418b867f036503ee00680010a1e0eec7494001801a00140008e0081630dd41c089de812b0034002808f86661d1a000c397000a0034058850f096e0004047812118aa0edc66b812503ee1864306800d052a0edc12781e90db631fc002860505a20e7419487690a1a3cd487b875b0b7614a414f8cef043a1614a2e9267012a03ea090c3b70e8d00061cb800501620484170800d0a1e12dc62a808f076e335c12786db097a197c14a86050a1a191430981e905a23cd418890f7073a0ca429491ef0ec61da422b84731b1a1c0c3ad8855053e48b410e945d010602ec65e800119e90486006808f076e1d1c002408f801a023a058c00d214e0012006c00d0a9216bc05881211026053c7b690770792401407a82d32755048600685470a9204842c6420b8b5e16a49e9862c833f148493940cf8b5e16a4067416580d601a462640b1801a151c2a4858d02ca00340cf863f01623fc40c58605000a0e242a4854d06da0b4428a820b0242135c27082b30a1e08649de81c3178e4cb4861825d1cf631fc10d822f16f22ddc0a580c0845f14c491081711639086e50c8ae90cc61aec40c88150fb21b9c2b38a5b15f5086600680b10e66045a105c52102cb00340cf80b1000a0594090419f951e2c220b2d273071218fc321854712910486006863f01624b0400241178b5e16a41ed80cf951e18b2058c00d0b5216bc1d683b10c5a522c21c80b100ee148425340b1801a0ec45cb83ab0c8616a42d783ad000a18b4a458feb24e6441a036c2bf1e3a01b418b400d800a3cd400683c9075e02c43d883c1000a41dc85088fd0cf609fa058c00d07920f041e280050432143c0588f6d20ee14a445680cf21ee1652067c0e9032a04dc23e84732552430c002865f05a218146bc824d0056031c12e8d5502be503407280c0817f2f2491d40b1801a0f241e280050cbe3db483b8529115a110c05882df24e605549548645200a045c2f986ad04160b4a058c00d000a0f0410c82bf115a001432f828505e501c60908ea4805343248b0400f8c923d1a006c00d000a003c16f8071000a197c32280051e6a1b1436f8619047500362878005001e0ba416f82e500e208641b6800d075a0d24002865f22d2) (ReplayFast.packedGroup 6 0x151c2c680ab079e16dc32181550c7e16a42a691a504ae51c417791b5077a4432055c1550b5e16a4802862c8117004c1d7801d0a8e15242c683c9019e14f2009c0b9096e004a00dc01d0a8e15244ca8937126a24cc3248fa88027048c00d80b9003a190c2a3854d0e6607bc07280ab04fa0634009947105de0a7a009c27d01ca00742a485470b1a474458391bd034a07dc11380130a8e00742a485930862087407281ef0b1a1814003803b011647f45bb418d803a15242a3858d0c0a001c01d86430a9a0014177947103ee08742c9920108620a740c6804b1faa07a45b18b78831b2dac5c140ab803a15242a3858d02461b6c0c5873303de181400d80b90a2a16dc32185a923e2497c1db825308620d8c5db818d032609641678b0303be3e5440c87d90fe6070c055819f05c6093a0efc9d912660ddc4bf419f800e00ec0058b851772088c8eb41938a8e00742a4925f003616dc03c85a9017247c412985af1dee0ccc70e418d803a0ccc0024123803600742a3806f8a92163406783dc803702e425b801b0172039c302801d001a0db428a80070c7e16dc321854912fa1ccc072850f07861b6c1d8827d050e062c0c68d6505a22bcc8618123024a01bc0cf8319256e070c5d1821b04ba0b3c0058bb901822f320c6c63f0c860e2470d401b8172039c00e85af0b6a16dc2d4862d12fa522c08b850f031a4a4c0c9801b175202720c9c01d019e52b20c6c5b70b520e246ea825481cf00749d540b9803a2c4c21d8c4d03e215242a3824b24be441a055c23916ba2e3a038c00707ca2df45ef8b19158e2cac3d28be680b3001c6048b2303be002a00ec0ab003a1a7c7e18058803b01647e1805900ce008400e807107820d048ef882d024e02e202cc01d015605748028059015718ec31f833f0d461b7400e94a52376065202cc01d0b5e16a434d80110c5a529408d801d867e3f0c055833f0c8600740c682ef10ee016407381591ffd063607391b501560cfc13840e7867e02ac178801d167a190c17980e7051a01c436e86d90316151c2a4894f12a225544a985e52941039e19f8fc300b21424055833f00b210ec14240b997d62d3c16c8b9e8157016434d801d1e020162037c63f1c69007602c84b701561cf400e80590a92152c0558503285e10dc245836d0b5e16d403785150dba45ca037c4f100e2151c037818b00321b5c4b88977130214cc402900c80df151c03785491f2a25d44b7896b12fe14cc335864f0f8901be40a881b0dce1ba4299938e803b039c19f83db0c860bcc02c80ab00de10dc2db85a90a12007412a839707150076949801d238101be02c85470a9252340fb806e8157016419f843b0d3606340558193282e016428785091c0a02e20c9c059067e1a6c037818d8b5e151c2d4854905e207dc316948c815701c419f80590d3602ac2a4854b0a0650bc11e8007171630245cf8b4f16e22f440f3889f248d02e60038b8b1812303c59a8b23084a11343d240ab867e016434d806f80e21a0c31f86430c762efc5a78bd11796423a02cc33f0a8e1524161833f1626016420d810d04fa01c400383e50a8e0b9460e850f180a089c4b0824d05210166589819300b20cfc3218a4103ee0bbc0f891b5220d01662db864303260da4589833f0c7618fc3518071000e151c2a680b915be10c410f8b03052a0b3c02c947105de0eec59b806f170a2d7c4bd844d069a2a4a037c00707ca4884169806f069a08a40f391dd149d0166167800703de01645c28b5f1b722e0a02cc21d059e016405586f90e6209f40c6423d847a20ac5aa4295867e02e40c98b130c86151c2a690e105de46d4138421f867e087c05c422792da3f944b9421f8c7618fc3518627051a01c42a3854912da25bc4b885bf0bba182482b8972817307bc2db864303262c4c19f827d00e2151c2d4854d052a2c0c05c8257059e51c4177828700de2e145bc897b16e6087c5bb887f044d01be0f7922100de46d417640b983260a54581833f0b6e190c1b485470a9a02e4a3882ef180d02e614a833f03260394589827d00e216dc2d48253239e07dc16882f900270bf40098b7903d22dda009d1cf2442048c00982b30a3e022405c8457031a0974a2f872f17461c0c5d592ab17590bf60f181e117610be610e80e503de0cfc13e80710d06001c01d808b16f22ddc1988a830ed209747c18ba300922dd2045c1ef000e00ec93282ed0036053404580ad18e608f47c2429583260cfc31d863f0d4601c42a3854912da25bc1e986d912e60e34355818a83270cfc2a38549058618ec31f833f0d460f1c0c94129820604a2126c1e723b9064e31d863f067e1a8c589897d04fa01c434180070b6e190c0728287049a3594168819302460a44167800b170a2e6c5e68b6d17721bfc7ef429180e220c44198291010633620c9c6430c7618fc19f86a30b6e2c4c1268d6505a225f414380e503de09f40388683000e00ec8618193056601147c18769052a07bc003803b008a3e120c9c6430c7618fc19f86a30b6e2c4c1268d6505a225f414380e503de09f40388683000e00ec4188f830ed20a5441881ef03250a561968b78849b0e240f780e516260cfc4be8287052a1a0c2a4854b236a0be45c38b51008e093426284cd251e2e0a17cd1b503de01c4003803b24ca0bb65ac853116b50a565898389000e00ec19f827d00e2))) (q (q (ReplayFast.packedGroup 6 0x52421484f91f9e4512187c4311b5a15cc5854249a0e6471c2f9824880f3053c03c90051ce901e60a7819505c6352c18783c11cce050c1948dcf091600dc0a7807901d203bc2608ce91e5e32140af9113123a24642268497092a39c449180450d5a17cc5e4855f12550c3e1948dcf05c6352c0c38e6b069a0ecc73388b30e2e1dac187434d8652373c7358e6d069a0b8c6a58177217e2452194c2e31a96053c9508c85102603a467483291cce0bfc18183c11dea39441408e6b04da06044884329829e4a84642881301d233a40428f6d0982037c194870701750ca61718d4b0646053c9508c85102603a467480851eda130483b80df208e07e43b3818f1c820c3c73583af01761c1437c82b91c7a08741c280a922ae4b8c738430f82860db419182d507aa0c3c19444c199d2115c22f8d6b1cf24adc2708aaa897f09444b38ab3182d12ee21c8d5c8973022467444afa50612f473844a9889a4f2c64242d988d64132159c0db01aa0acc64241bd9cd60b4416c81bd1bca390224fc50f1cf111f6171847c861f0c3c0c4447da2d6367a23dc50f1b9d11de0a481470276050473b8e671b220ab46a542b3a2d633a2124c0f30565001e8809293238a47042ea80068373458485782d11cd63bf412481b888db07f4639446782621a0428284ea868f19d42c4834688ab22ec6604445994631b42968ca0885f2f6c929441b8b62143480e43318d46191c7a440a7814e0cc220bce2d2072368220ac8c305e900a601487e888271a947c4441189ea40d2115c5cf07261d4c11543198d020c6213ec6d90c8218f41cf833f1b5209f47d1440587063b621f9cf950fc2145482243ef8032420a151c39d05450fb62e1935e87cf1924331939087c70e241edd0a705c623f21eccf9514510eae3398242874f32640bc8de0874b0ccc0d943958e1623ca1c9c5cf2015083e107861e872319248c6436ba4ea3a421b4c5f309090d9e8d984810bf250ba18ec1eb063902b67639129015a09521b2c44528a200ca151c2a3052211a47d643638bc6223a1aecdff00850d6e1cf908a86934d2c9d8434583d241d4197434385c619ba19ecc9b1c5100267de83dc800f001c004407b800e01ea11dc0070475000600380008677001c9c34331800e30f2196c00715110cae003919a864f001c467426f800e09ba190c0071f990c6e00386128623001c7bb4301800e33e217ec0071e5507ee00381fa85f3001c9e242f5800e49da179c0070bed0bc6003906c85df001c8a142ed800e41a2175c00720e10b96003903e85c7001c8b442df800e4192118c00704610b4e003911e859f001c46842c3800e2fda15cc0071e690ace003846c855b001c936429f800e434a14ec00708cd0a6600387a08137001c04d4295800e4d72148c007262d0a2600387c8850f001c2604285800e42b213fc00724b509f60039262822b001c08a4271800e467212cc00722d9095e0038edc84a7001c305424f800e1a5a126c0070d21092e00382ea8487001c451423d800e3ca211cc0071e0908de00385ba845b001c3224229800e2a3210dc6490435089e518926f13f9088e4018ebd10161f647b187f3071a3cea10fcf9513f5086e9dd890a841718bc7994161857e4c7a097c161025e26720f8c00708ed07be088904709ce04d20efc44326b1069e1c188ee833f0e040cf41a38bca46220cfc3791315064e15f831c831b1994091418b935e0e3c4ec4165800e055c8248692824717742b2411780860d2433740fb81f63342073c6630cd62832072c00721b1033e0038f208173001c1ae40ab8c7a442a053c2472679022e0038699223d01de75a8e1880c70dcc03140718bd62072037c4371bd901661918c28808b0114053401d8846101200dc5cf0c65004e0f3865c801703fc9184007803a05940038013001600742d785b50a8e1524908873d14ca10c423f863f09ce16bc36782990315001e25b80068027001c00980772551004e02c8007001600742da85b70b52004c12b801b0e6612dc28981ef180a106c13f8a5100e1006e2a38013003a01ba009c007001600742da80130e6612dc289841b0571004e003897d003a15242a3858d022e004c168838d003a16bc2a485470b1a16a43168ba7001618fc367818b00b201dc00385b50a26106c105848907ea18fc321863b177e2c8c5cf8baf21ce2432009c01d0a92151c2c68007019e0a7a003c07717ea001c00e8ea2800f006c00e80130e66151c2db86430b52153402c8257034651c417a82890c8615342a3947105ea068c005800707ca16d42a4863b1626144c8a7827f167a24b202cc05900ef00743cb401b80260f0c32183b10c7e0074589843b148d004e00e85490a8e163408b838d0016004ca4581f700ee16bc31f86cf031601642db85a904aa520ca53801a80b3002c04840138b5e16a431680e68017004c00e863f0c86151c2a492110b1a002c1dc83cb172e0c62005c5490a8e004c00e921100161cf4578858d0b6e190c606850f06d20ac499e823705bd002e009801d078a2bc4006873d0a92151c9088c0d077e09f44b6836d051a1454003850f12e6171c806880b0fa21d3c98e80591262069c045822d00163022045c54712da171c00e8a190b4208041018eb1128225641d3818a80b30074a4e873d0a92151c2c6921104860ab402c4013811602e4009801d0a92) (ReplayFast.packedGroup 6 0x284c4c9891d070219241c988031d7a17ac1fb838d008a27041c190a705c63dc2045c993123a286c1c08a190c921ad41c9880b0fb2173c01e89d510b2174c32d808b135617ac7588515290e297c2f98ebf088608dc0b582cf116a19fc8628a148117264c48e8a1b07022864324839310161f6401e89d50bea084c1cc82a9050615e403ac1c30fe62852036ca17007a0cac4ea404584021dfc4f3403d807a19d4022807500da01e632c8ffd03f6298203ac583007901b601e89931436173c48e837514263c4c32791350afa0e347b28a14808b270401e89931436173c2c18a131052434201ec9931436173c48e837504061a9c50c86490726202c4f3803d034a025402289c100c620a40b18a130a263afc2bc843d13ee179c50a40458c92197c87b82bf0572285450285e520a2284c199906f104500ae98d81d91d7617ec0ea8215081e2bbc76381332169005617082868017121c08e40098012382c03c8d91001639dc09f80470056352c0aa91a52552401464280d101d239d401a8ce90852005473583c11cce0114a0a81271b9e00bc07e8a9715da115c6b587210d1a06245fe404585a20ba405f40158012382c0158d4b255203a46748155200a39d406891a5190a01e46c8800b1cee04fc1b6801502f2373c25e8e710952011473c852b0996117c5b440458012382c0158d4b234a32141b6801502f211ea00ac0091c1600ac6a591a5190a4aa40748ce9010a002c73b8155200a39d4214803500f2364409f891d002a011403682e70312066c04587050df212ba036c0091c164aa40748ce902aa401473a91a5190a01e46c8941502ce373a015c0091c1641dc0058e7700f236440158e6b00da32140c0891d002a01d416882d51cce4f5477a83b501a203a46748085085e39440cd91af037a259c9678fa1245501d608c8913105e2b2427a892480db00ac73580091c1601e46c88dbb1cce03fc57682770e3900ae0048e0b00f2364407f803720ee0f041d78e6715da3ad4391871d0e421dac388818f1c8200ac03a81b9006e002470583c1075e01e475a800b1cee364407f8e6715da1c84391876b031e390401581191eda41dc64280a51cea01b467492dd08e611bc0598e7909d2057c265891a80db002470580791b2203fc7338e6d15da1c843848119010a034c217927b11e6394422b825d033612b40f5857900da46a2059c0091c1601e47b6800b1cee364496e8475260611a42378e7909d20bc4265891b1322028c4f240a58012382c1e080791cce364407f8aed0e461dac0c78e410e421c2438e8711001639dc01b813f008e10a406f8f830312066c0458ce92236373c961919f0c0209ec221829505e21564789408b810a49444798e7304ba36b2015c7090012382c7b6907700f236440058e77027e011c8028195249a39d406880e9190a10a46748f83010a494447981891ce609740cd8dac8017002470580791b2205740058e67200a065473a80e901de33a464284b71a9603fc015815f15da1c84384927b08be127a015c0091c1601e490b8d908017002470584b71a96057403c8d911eda36ec1e08c851cd6060419f91388013002c6c88009014a39da005c0091cee00ac6e7800b1cea022c92c8e790a5e2472005c0091cee002c25b8d4b0166321406d808b22be2af439840a5896e352c0598c8501b6022c1a6400b801239dc0158dcf096e352c0598c8501b6022c23b800b19d2024c98189091cf239cc0528d9101fe133c55640a58056373c0058ce901264c0c73c80091cee3ed407680c7086e04440a9885d03a221840b6400b81663214045802b1b9e002473b8477010a002c6c892590222448473c8e7308c22612005c0b3190a02140048e77096e352c24580db01162f045de84b3001644b489580a51ce21c3c2e8844b0e0602ec47985171e5a4f32059c08b0056373c9728e75123a14bc24f408b8056373c0048e7708ee12dc6a58d9f02fa143c972916b1cd639e473a8ce908be14bc4fb8d75142e02349278d91228a1c7c90c402b8566002473b84b72392352a00ac2510fb5002601584770116005464280db00122474171892509ea3644096847717f100266a580090166454423d40b3802a321406d802b08ee4a2200ac02b123a14c400a8e74811704140598dcf011645ac25c4105990a02cc6e78087011700ac48e85311cea00242788657020a246c33989070116059426184ed08d645fa082c02b123a14c473a8dcf001213140828d4b05c636442668e7308d647bc2be84a4820b00ac080872722a102ce2878008805700240c3802b0a1e2e22015c0090a1e373c586817305c639ac6c8800d002a39d46db84c5099a39cc278802b005e043c21881048057143492e80ab0056041c19680b2820f15ac23c913e805710c40158105a4c2090a00ac439000d00260c38e79002a13142658d9124e6041467f8d9f28fe002410c41059cf214b448e40159cf214b42788477140a005473984e908460ca43db84f901c6036c06a87b31cea3214674878d0492442473884571209005673c852d07ea247473c852d140a13c423b8bc1177a0ca46c883b3156e286425e84eb1ce2198433c867d084e287450a84f923d21ed400a8105020e1d041f587e10c9618da1d9c1871a9633fc6cf92e5109a39d2194c18708fa0b8c6748cff1b3e4b941948e74869b371c8af43298a5a)) (q (ReplayFast.packedGroup 6 0x7c6d04033803e00ca028c01f0101013e36d90b0809b19242e08f3110121eb440587af0fb215042ee890b1d5e19949b69365004a0254303814b087a4c143de86f504be06640e340258bba048c8c18606804719eca2383a90cf628044d3944113f6008c36c89fe8047178c32485c100da3abc79884f5101620244fa80218fb21eb48c4401f807a007c02680530041007e0bf801f00ce0194034806b004620fc428887310f21944423402380e6013402981730046120402781650049013e027802302e6014c026805119ed01ce026805302e6008c240801f0a3a23d428b88e880a3059436f4023807a014c026887300a20086813802310be008400f8851009e21940b9805300e50146413801f007a2144027886500ce0194034806b10f23e94287837906fe0e040c888428047007c01e8873009e2194029804d204e23e40b386d910d5008647c8848803f2304475801f00ce0194034806b10d621e40108843072e0142010c663104e22e441d9013057220fa00fc2b902e6209c0298021003e008c026800509ba057a012c04f0042007c011802511ce2384474919711c505fe027886482e7013c117415f99ee2122028c68102e5013e464815f009e014c02685f308861222027c15f0326014c02780511ed21472028c069037201ac033806502be129c66a819310e6209c0298051009a013c0d2884919ee22dc22a817f098a13a425984b718620cf45618ab90ede10941e1817b01fe32246ef8c7882ff019c035803d0a16209c029804d009e33ec22a8531193a3aa40bf84cd092623c20d2c06500d6057c253884900a601340d241b982be019404841a58dba33da0afc50f02bd064e56d806700d201940358878832320dc9a0883e82bf064c7a781a506da06440c982c702be2b6c439806700ca01a4035820d06b23f4443c885f10d620dc34085e50c92173c42888ab0079069685f8192832306440c9c15f15b621cc033806500d201ac0c9836d10f2217c42181a50cd2059441f8b4b0ca20af41c685988327064c0d2c15f15b621cc033806500d201ac43c885f108621ac41383790bca19a4033806500d201ac86088031d7a3e547a1885d071e20ea0c9c165104e019c010812723e61fc20c8c0510f9d061628c942907b105f62df940882f312ac35d4173858e3f420b3c6491e6620343748167001e235a0b3c4f523863abc46e416580a2013c33a83390325057e02980510bde43b208cc5e12801043e76b816b02d2110c29085f30ba608dc16f88b5042e102c1b290091601041e339917a820b50dc519409791de025a063c65f058a08b205fc38106c502ee2f0843f091e1192052c8d3045902560f4860880fb0cec17c403d812a2754163803d143a0a7c03e403d812a275450d806d0a2a00f448e80a5142a3e5440a86e712862704059c397080a0ccc83e8383034e085c17183a4814b00f450d806d0a2a24740528a05284e2054373894321ee2702052c09513aa01b47a589ab0cfe00f450d82c7123a0ae44e0800522f6284c9888a791325025650d891d06f20254036829f03e22704052827d14390296328891d06f200f42e0806d0a2a21642ef9193007e2e6495c866b0cd226ac1c6880b140a28543d7802a812b00f42e0806d0a2a247450c800521ee094c3508eb1143901f6036891d00eb094c002406d80ea26ac48e8a1b00da27541bc803d0b8200fc50e839f00da275448e8a1b06f200f42e08075135600fc50e807d229a285203ec03d00ea26ac2f1891d143601b44ea83790b82215c429803f143a422c33d8a190daa081c4fb4075943601b44ea803d0b821a9442c80751326080c1d48a1d0bbe006c1c6809513823b54031880b1006058c3d780a500fa2852052d3b100563afc98a4095807a286c1d48a1d00ea264c03689d50bbe006c1c68095211a285204ac2bf053e0ea450e8669007a286c03a899300da27542ef801b071a24741bc8a1920b228144858681287501d61d4807507120a8401e8605073a2b0485391a5255203a4967407594362704328806d13aa0af448e8379007a170435283a9274a01d450e8a1502c619a42cc8943069e200c03ed0cb25a101d650d806d13aa0af448e803d07524e9450e8a150d42250c4018ebd10161f6401e8a1b123a01b44ea83790b82116c8dc89f70916180422183f280db29e450d803d123a264c1c0806d143a0e6c845914d143228542ee8b4512160a3414981c3186e26aa036c06d06562862036c03d143624744c983810696170442c864907ce402c1c6880b101a1e6c3d7872d00da26ac83e89c113ce028c773816315d606140a08499032201f4397406d923a264c1c0803d0b821924805880b0e9e4d1c4f3403d942e00f456d8a1c807b285c01e807500d9022e6cc8e4880eb29e44ea891d00ea281433586b50dba0a8c4d586750116297c8bb82fd1381022e36e88591ad20d1a03ac2b9138229e450d891d13aa1b7415189ab11023e9c407904313cd01b601e8a1714f2275448e8a1b06f201b450c90c1143501b650d880b0fa201b44e08a7711da284c0d2931c80db200c7768ebd10161f641588a191436247453c89d506f2198c44087d313560e3410485f5274a01d4141404583861fca01eca17132600f44ea806d1432286c0458a13008a26ac48e83810c920e4c40587d11fde28542f285cb20a2270415c8a04808b) (ReplayFast.packedGroup 6 0x1d1c093401386062f0c18a830d16824294088876500262f549b9818f1725004e02e8303061a0c548528b4117862f842a1853f084e0fac3c4878b0e7e1c64009411196822f0c29f87110e72004e0098b9305ee196c11640c98a8614fc1f5405d8966017425a82d280bb2f0c25a8bd5019215142a0805d02a6015429f87430dea1d043b188a9065e2f6434184db251903260f181e7174a2e4c1868315014901760e58ba5061a0c54116405b89662f5202bd2e30062495a02ac05516f605040a4814702762d045f08bc3055a2d4a02ac05b0a8a150429f805517c2051409f814b16822d4c5e18303174a072c3a18739236a0b4417380c880ab015c02a805b0a8a150c2a0805d16a604e409e8b41178604dc5d281cb0e861ce40888b6502061b8c161c089010e0ace594916b162d04462a2853f282a1f04088413780ba2d4c09e8bc302722d0409b8305064d044616880c9835e2e4a02ec05700aa016c2a285430a820324594805d01fa04440858b65168202240a186e317861d0c18181cb1749017602e805b026e15142a185412322448478f84c517b2100c3ca874903960b0a064c05d00b604dc2a1854101d203248c891211e3e13145ec84030f2a1d2415982c3974a0c0c1868bc30586050c5a040c980ba016c09b85450a86150401390910216032412e8b4108ae050c5e18303174a07243a5877d080211b45ec42b38a8a15040e542a784e64be205ac26f01690a6617182c309d50a5e36c8062847b19fc11e420b901620641058f7a84fb029c23884a48493458c10a8248835327340d4899e84f7192427a85171fe509361cf85f0845f226ca14422b8d3a3bfa111c2bf0cbe49cc94282f4841f0ddc101822a841b06946bc418d8a323e348728f9482c32b9c70480dd18d5018e163824d154d006e0318921041a24a40b089230bbe249c117890f041e202c3d787d1031a19c42bd8fb7123e24442e5891320fa245400d838d21010636493820d12520584491820f10063af449293cf04f6083449481611246249c10788031d7a24947be838d00c624842ef822f121e173c40587af031a00ac488418d924e0584491822f121e083c40587af1f6d018e106892902c2248c2ef8927045e243c2e7820f10063af440487ad10161ebc3ec8821104a19a47ca8063124a19249b2818d26da4614814814b0c0e0a5c21184c90a561bca031c27d0ce608344948927041e200c75e8f63071a08bc487880b0fa2018c48a8fd91226172c8cc891e80c708344948927041e200c75e816112463e5428a85410bbe08bc48785cf1016080c9f9843d0446244c8d8806284fb08344948927041e200c75e827b1f29071e281815305dd05860b08927041e200c1068929038e20444904161841a24a40e38921124e083c40587d90fe6070c0b087e10cd2200c75e88090f5a0e3491582c70f9e249432491851f2a1a1c26483230632246a0e3c1611222249c117890f0b9e083c4018ebd10161f4410689290afa15e4492891f0c920fdc2e58553245643d4489416184fa071c490822f121e249c10788031d7a20243d6880b0fa20834494857d0af2249448f86490cc642ec2e5838d02c2244a13ec20d125209f448c851b007909f60e38921041a24a47ed827b923609de28c803c838f083449485f5124e083c4018ebd10161f6401e8f950a36246422183f3041a24a4493820f10063af401e8f950a32246c28d89191dae058c221822f121e173c0e3831b03fe084c48a80630572244a0e3c20d124e24a410788031d7a00f47ca85191236146c48c84a1094617d47b1838d05523b5c84485150bca071c492827704260d249a8809484ef08344948927041e200c75e8f63071a0aa440587d9008a3dca117c27b1222082413b827d12461754117427d84f62444493820f10063af4106892904fa3d8c9d2892084fb249c107880b0f5e083449485df04f6244410485c1071a4c6c49082a104ee1adc3ec901f0386116c1418601123109ee53c8915124e083c4018eed1d7a08344948881071e244c9ca866b0572246a13bc927041e200c75e820d12523e544908a79122a097c9d2891084bf17aca2642499d764c7c2068072845f00f410689290a360a5448c420f807a083c491820d1252245c4448edf2022247c4928651122608bc48d82bf020d08bea148819042f1ebc49e420f841e245c2c18edf1249083e830891e841b081c1b68927041a29e41ed890f06fa244a106c927040e0db448a837307b6244a103c67b073e4e5c48c8927041a243c10386db0db2248c49286490726202c4438916841b081c49386db0db2248c49285c10c92402c40587d9041a24441f18913040e1b6c49185e3124e476c722420d840e1b6449286db12460e8410482a111ee070c9b491631241081e8a08525040e2b6c4914207840e246c48c820d0fce3ce43fc8a811241083648c892723aa00f2103c5232281043e1028062803f007c08740c7803e031a015c01f005507ee00f841683d7007c10741d5803e0d92056c01f0159071e00f8ff8837b007c7cc41b9803e31d20d2c01f21d5066600f82a68327007c2c34191803e34220bfc01f0aa905ce00f90fc82cf007c5d04165803e4a5a008c01f0021057e00f88ae8247007c4c14095803e0a62040c01f1ddd01ce00f8ec680d7007c72a4069803e393a033c01f1f0d019600f8da280a7)))) (q (q (q (ReplayFast.packedGroup 6 0x1efc91e8d5f005e03f40898143225e3a4402580351d2e1084008803b01063252008ce7f03c607a40f380491cba39ac72680111d1d00ee06f920e806b135c1278f808017002c01a8c9501a6037c06e8cf11d2e02d4735403581060172005ce9b006a3254171850f1bba357c080807f1cfe052c04f803b1d22012c211920f03d2079c0248e6b1c9a3a3c0dd854f001500ee2878ddd02020174077807f1cfe052c04f814f254e016c272920f03ba31ca01ac07f1cfe3a6c0a5850f013e377402e814f006a3a44270805b256e49cc01780fd1abe446474b8015089a3a3c01d8049241d00d603f8e7f1d36052c21180350096019c7c187150a1e377488d82e31abd019e2878ddd010e027c03f8e7f00ba053c0f480491cd6019c0348e9680ff01fc287809f80ba0b8c6af8ddd0f86020e077881280ff01fc678805d05fe3a241818e5d04da24441e5828080ff40bc02e40678e023a3a024ce7f03ce012472640618a1e377202ec05d0035017e07180db01aa3a5c64a91cd19e10176171807e80b710a401891191d2d015606a916b19e1012673f81e303d239741758e6a8077012c272922f1d2100c621184271d220f84747401d860a234c08a824b04b24aca008c011003a0f2c73f401180223a6c07a88d303e60554085810d15ee01a46cd8ddd128a3a4474b8273099a1bec678401d80223a6c0a58323004e00bc0cd8275032246bc11f8231003a235474b401d992a357c22680150a22377200ac6fd2235004e2a1854500262d4c02a8b4101fe0124023805b17c2017443d871d0dc600ec2a0803108ae00745ec846f1652017c04480148063150c2a2801316a601545a080ff0092011c371803117aa00ec2199073162e021496e8b2880bf004c5a98055168203fc024803b008e115c2378b2901a60214030405d898a00ec0188bd500262d4c26584cd17ca0b645ec403b80762f8402dc03100b5015601884bd17a901260188bd5006e015201dc03b16f62f740188bd50092015625e8b40809300c45ea801316a6011c01b80ff00aa2f9402e84c5099a01245ec8b29209a036422b805f00c315142a185c880bf020c042928b162d017602a8be500262d4c07f80370852011c2a285430a821fa40cb871d17b21b8c041928b162e02140438b291fba2d9202ac013109a2d4a024c03117aa004c5a984c5099a48bc5ec403b97ba14c401e40318a8614fc01d80311fc62f82018c03b0a8614fc1f5805517ba10dc0248b7b02ba03dc02881dd00622d0420f805d17b21d0c0d28af70e722f0c09b8b92809300c45a0805517ba0124009921716a5015601d85430a7e3f12018c03b0a8614fc1f5805f084a107c5ee8bd900622ca4076846f148a2fa2018c15900d22ecc21d801316a600c40918d5d178609845d240318a8a15040798b1700622e941328395039100c60798b1700262d4c02a85730062128c44b869b17d100c62b9868d083200c42628dad04ba0c2c096403b80762f8403084b7168101863c1871b002648645a9403b80762dec0308be50a5a00f2030c78300c2143c5b240618e36004c5a98055025100ee3c48749007601762a08427084a107c5f08bdd17b2057407b84bb15ee2e948748b9280771e2c38c87410f4e1e0c3c6803b00262d4c02385450a86150402e8b4101fe44b4370808300c22d940338b17010a028404f8b29258603a422b840117b248dc4848be517ba1274295811b17c1019e02e878b0e32004c5a98b41225a150c01d8783008e151407f86e100c24f2c5b24061968205d404482b280bb1e0c01d801316a6011c2a2854300ba03f408686e105862d9202ec03b02aa1e2c093801316a6011c02a92a918d203445d9806103d207945e182e7172501260bd816f002b2c5c9728b648027015402e8be100262e9400a815105fe2f4c0528bd501922d0402481dd03c22ecc033806901ea03ac0788bdd16f62ca458b853102f609b47b0404981922d0401b80a517aa00540a88013174a012402e8be100aa15142a1854103961d2c37a87490efa032c0fa8111176605045ee842922b21bbc58b80d101b210ac5948bd92212115c2004141886603e441c4111802a032c0fa85450a82004c5d281cb0dea1cbc0648b41006e02945ea804900ba2f8402a930517ba10cc755883916f603cca448b16819715142a08013174a072c3a18739014a2f5400a815100ba2f8429f8b93035a0874065842917ba01a40fe8bb322aa089458b40cb8a8a15040098ba5039600540648749168200dc0528bd502a2012402a86ef01a2059a064c0a517aa005418382fb050d029600a82ff17a605440098ba500ba2f842a285430a8214fc21380a51682042c08881e117660fac3c487830e921e340e6826d165238142188bd90806131409a40a580ba2f84213801505fe2f4c0a88013174a01542a285430a8203243c487830f161d243c68719039607340f0825d04da2ecc5948e0501d610c481d8bd916ca100488d845701962c5a00ac013174a01745f085450a822f0c0f181cb0e861d0400a80a517a900565e18013174a078c2a2854103961d0c00a8b41214a1ce409b8057172504de2a2853f05ae06ba00acbc300262e940f1810b029a04445ea8127086a1d1c00a81f70aba19d494c41118a8a15040098ba503961d0c3a0805d17c202962a1853f1fc5004e1868315014a0c0c009814d0216) (ReplayFast.packedGroup 6 0x1b655d851104e101a60868e8b179d019e222803c80bf1b7c008405b8c92205c3d68684800f1b74553805b00ce016c031838b000d016e02d857d00bd016e2c18063067e19d41ce82a300920e2c85b805b201d00ee1c5803a80bf421402f40678b16175436e80630b0600dc56d9425212e0a7c02182cb1ad214a41a481eb0159001e36e833f006e0f7483b8f6d00c6057408d8165200a03446bc942d180e001a030c6dd210a09742be805f8682197c36e8675057e017c20a831c80bf19d403c40158712005202ec64b2731016e0ac832680970b2c3bb404987aa002c1eb40478a060b92021c5070a12014201bc33f0dba19d40fd400b87a20ee400580f50796065483b814f0ced002e00d83d101ea046c1e5804307722ad4a1083c5255242940029077008e0c5c0058a4912ba2534150819d006e3a8401a91570a3608d412381db1e4e2a52023d1a71d920332021c0f5102500de0ce80368077301c00840379bc205dc6b04035993206046b0403181622672014c31300350076331838f08b24e5200ac08f0666339a008c0070016004470f400b800e005467880d901a6035c74b8c951cd6002c053861704f9002e003801519e2035c73580d3192a036474b802d0016366c00e8d5f21e64a4c11f83cb200200a200ad16b000e325406e8e6b01be3a5c7b6826f25cd001e0168e9b007a001c74b852b1d3a10a40058d9b003a357c07f8139008e005426284cd09ea3a44018811d023e0b4400280371cfe00d48034037807a00b400390150016366c00e8d5f01fe04e4018811d1d363a5c2958e9d1b761f0c0304035805a007419181e303d240040558e5d1cd61fec150830e8063002c6cd801d1abe445438740158016366c00e8d5f23ce002c6cd801d1abe04e407f802d1d3600f40038e97085214ac74e811d023e0b440028683107a13ea003c00b1b3600746af800706ba485a003c007002a3a4421680f7094d0056003802d1d36002c6cd84cd017a00746af800b1b360d748954007802a002c0168e9b1b36001c74884cd08ae33c400e8d5f00620ffa003c457002a33c40168e9b0016366c00e8d5f01fe10b423590f310f61c84384927b000e3252018c03d005a3a6c00e8d5f0016366c27980312255005601e802d1d36005474e852b1d2e00dc20e8423006a4b7201bc02d1d3600f400a8e9d0a563a5c076852d1c3e002c8798d9b003a357c07f8139006e011c024845708de3a4401d89051d1e010c372871b10f500ee016800b002a43cc74d8d9b003a357c07f8139006e011c3c7878d0e221ecc08e811f09f600ec73f83250dc9012600e8d5f0016366c96191091bba1f0c89540438866012200ac02d1d36005420e842925be3a5a00ac03d005a010c74b90150a1e03a46ee916b192a005421a8015003a357c0058d9b009203fc09c804702ea483a024c1dd0092056c028404388724b7a00ac00b1b3600746af81391d1e113400a403b80b603a49ea4031805a3a6c0058d9b003a357c07f81390852109c0188e971d1e0d740d2812b0e3a1c4492b900122c100b601d8e9d00963a5c0168e1f0a5e00f2016c02d00763a740258e970016366c00e8d5f01fe04e467880d908be00f42978e1f02ba4a8408d8c9520ee03d4042927b0e0e1c1425987130df23a3c08f80a9084a11341689153106900ee287800b1b3600746af80431bba00746af815d00764a843e1405b803a45ac44140438086485a025c01d007606ac1ae403b803a357c00592171b35007600e803b05363a5a01dc03b003a002c6cd804b1bba016c06880f501d203bc0048cf1192a12dc74d813f0852017422b845d1d224134747805f0e3a1c8437c870917fa02a41478c2080bf012c6ee84b71d36002c6cd813f025101760058e9f1b35016e954801c809712dc005804b0a1e43ca025c01d097a3a3c8d28c95089a279401dc01d02aa00ec25e84b7200a3a5c9e58c950016366c74d813f1d1e13140ca80e919e2012c2878e9c8097034c295845f1aa500ee25e8e8f096e3a6c213800b1b36377401d8e9d17de12dc74d803b1d3a00740aa852b200a3a5a01dcddd00763a4426f800b1b36040c25e8e8f096e3a6c21384c5003a055403d865f064221ec11c8e4d0e420b7473f8737063d00ee6ee84bd1d1e0f7c0058d9b020612dc74d8427098a007443d91e90e3a1c843a0879107d2241422b848d017a3a5a00ec03b003a12f4747401d89e2387c025805f00aa002c6cd8427003a39ac078805b00ba39fc0ab846d02be3a4480a84cd1636445c6ee405d80aa079c726823f2679007670f80e100b607a400e8e7e80b713c402a800b1b36387c09d8047245a1c8401e901525ca37740038103085a44c4748401d83ca07847268e5d05ce0074818405580aa3a4c00d40558a1e012e70f8e9d009601b2008c0db00aa3252005c2e30022387c0058e9d007a14bc74b835d0035012e296803b896e3a6a01ac46f1d2100460088e9b00163a7412d8e970a5601b2008d2a3192a004426d8e91098a053c0058813200a03a474b8cf719e249ec383878124fa12cc7474011829e04d40fc8ddd029e002c74e810b1abe4a8c1118011005b03a408d4011992a00bc678801124f6115c230836a8023325467880d30f8600b4383870500221be473f9205079608746f2883480231c4c07e81430239002e02e814f00fe39fc287809f0016)) (q (ReplayFast.packedGroup 6 0x2ae205dc039094a300c2d2408b89e244da043c01b0bfe3bcc03ac0751d7101ee302946080a7123c21f880b10061e6c3d187af1d7a113c22980bb08c63dbc7868f9504ce23cc3868ec4809f00e401e804f141e284481180530415013e01c803d0922145c02785c1010e27cc00d91d50fca1fb43cc86e70dd201ea043d4291032014e3d791d4809f00f424885e1147627c4a1485c31e8900e6500803d0072013c02989f5010e211c501408780320a5c00d80190cf60e6c142805313ea00f40278605010e27fc50080051d5e45344fd404f809e014e15c89bd0036280483d880b0fa20064a438a7913f2172c4c7404f93fa27d401c8019007a28040278a032046006c4f180372022200c75e8f950faa27ec2f58221134d00e6500864f0c9227e44ff80390b0627f201cc019140219244ff8651137a0b041d589f50c9e27e41c3898f007a006c1c08fa51f5e280a00cca0100722b6c4fe80190ca219244de89ff05720fba00cc03915b627f401e8a011e6620243d6805313ea006489b8f8d13fd014e4e88053134e280401c8adb13fa17041cf82b9137a038c0874053940200e456d89fd007a3bcc4ff86491e6620243d68f8d274627d201cca030036274450080df137a0dcc83d880b10061ebc06489a7073a00e400380e113fa4f9428a90230b8200ac045403993a2280406f89bd06e641ec40180c9134e3af440487ad10161ebc3ec82bd0ca227fc0028663069216644f185cd01d61a0401c84670d72014c8c489fa80a70e742fd8ebb00560374218805313f903ae8119315043d037e4e88a0101be27fc00d86490cc60de4357880321ee0ae475e89fb20463e4a071c1632739037e0719453000e27f49f2801b1402170453680df0572408a071ca0100c227f42e080b313a2381c00d40df8b82202c40187af1d7a3e54360942704be27ec1c680df13e9038601e800713fa082c3d7893d13c5037e01589a6807327fc3318649232e00e44fe87ad006e037c4018ebd1f2a1aec85d89fb0bb617ac1c680dd134d037e843906120f6263c4fc8a77137903768b3931f22c60764165821515dd036e4d48fef141103667ca88150dce035e83d801a802b0054476405da01a40dc02e40258cca009206ac351102a0dcc31a8f9b1da1034e30286de819b0eb41d880088197025c2e589c8819308141c785eb0d7902fe5078a2d1402163c4f840bd810a28c204ac3790035021e27a8085034101a628d849280a3196c04a4035805e009c0998e808063067c01840158712429c00a85d515b616cc11d83891e6e0ac42d889671d16144a00ac3891eaa0e240d881b5010e429c1998015036600d40aa83bd00a24c9201ac389056202f455990a7000e175403480350a2502f60db81b5000e175417e867f04fe49242c94015a14e4c341ce91a5002902d62968d70816311242238073045902960a980a4815b173498740ab873e011e19f8aa7008e36a2054c6750cbe0ae420a9178814f12443eb40a58cea0bd2050c829144d027e1bf801a810b006c0428005013e00341ed409f803602140068005146e181402f837901662772042c01b0142021450c8a371472082c3d785df0c0a1b7c2e080a513660e74053899b07023e944038a0d0cd2027a053c39d14f20a849d289dd220628ac1bc89c90cd24b2a052ca39146e1704052899b14f2381c4ee40a59472181436f8a19146e0e0405f82931f4a017c2458009141a02340058aba810b286451b801b014a266c86e880b0f5e0e7c33d83a90daa0212052ca19146e006c8a08eb9004629e41f185db09220c4c72289c88143286451b801b0b82028451c9141073e008c1d484910a2e26cc50680bf273a0ae44cd8163139229e408789dc8143286404194771fb628ac30286b5146e006c34082b913920dfc4a1805f101602343ec90bd09cd027e0158a2a81371104019409786660afc33f839d26b5014621c80f700a1023e15e864d0fdd021e93990a6810b17144d98f3d13fd020e28c8a0c80ff146427a943480fb0cd419b805080f73bac9fd893a80db001400d4055801a006a01cc809102e415201ac0010035004601c93cb079e0044005820d076a01541e08ed30075004619f8005079e450401c941507820ed40058011097e29e402f819d00690046097801080070a040018282807336ec1e083cf0072004202ac3c1079e259c0d2932480730ed41e783c1217e00e4005805512ce3e840ce83a680ab0f0485f8c068073002c25f8c06806f00e402a800b006e000415482b1056a01ec28892f900da0f1c1e686150c4218ac55c803d013646cc11b8097214604bc6ac852f01f6347422f89bc80db0aa403d85110072015400582b1187201f43118617067601b203ec2a9001600dc000824d00f6144497c803d00aa00e461c8c77075a3d0403e82b1056e2aec69982a509e2336c22f89ff1406263c35b85cf072101f697c8a3b1b4a146c1af8a0104e20da203dc03900aa002c13487f080db185c03c827080ab01ec00584b7007a00dc00082b1025e015455d83c7154101560058037000201ec158812f00da4a4c315805500760eb4774407b85520ac401e84b7057249cc974800b006e000415482b115760f1c1dd812080db00f43138947001600dc00084b71576188c30b810d00da4684288807c80db002c01b80011576188c30b806d06c20be203ccdb105f1) (ReplayFast.packedGroup 6 0x28d483d88031d7a00641a5822914f209ac01b82271fb628a200cc01b14660ae44e3907b10121eb440587d9146a194434089db057a006476b8fdb0a42058c51480611332015c0d18a30803328cc15c89c700360dfc51a803d20f6200c4ed80c913620e7475e80190a363e541138a29067e0a7c32b9097047a15ec11593a51d7606fc09891b507164adc62740658d023c6c14c405b8fe24cf41e94057853e0b2c15c846706922adc44c8d99037207ac10c8431246a01942ab805704a9016601e805921ee07c412982fd0cc228cc5188a0b146a068402d818480b3016433d839f272e011c51889ed1466282c13d803880b3006c5198a0b138e28d41bf907b10063af40c287d50bd626c47f793a513b60e2c02f857b00b1019e2f4880680b328cc3ee90d1133220a451040499d920e8c76b816902d6110c16f86010092456c0e9803303aa102ca0e40478db2011a02ac9e1139a267c3288060801700b400540379462192433185e514b2464a005c037001614541e3836d00aa02f4013805900ce17040378b810fc901be01b86a1078e009c2e08a3c80cf28a451a8f95102a1b9c85989ec80b30f1c02a80bd004e15ec02c85c10b8e288202cc05900aa02f433883c7004e00dc01e83bf051a0db403383850542006c358806f007e26c42ef809b0a060cc2037c07713b5019e02c83c700aa02f4013828d06da019c03786b100ef202c3d7852680df018c4ed40678696015405e83c7075a02a41c54059878e015405e857b004e00dc01e83ad051a0db451a8a271596193c806880b0f5e046401c806313c201644cf820f015206a202cc24504663c9a02ac00b0d06015201bc00b06da00dc341800d040d00de56d80bd078e02aa005c3c72282002c016c0370035002e0168067204a110c289803d005a01641e3800b00dd019e0168059007a0f1c005806700df493c55f8fed1575019e1e39273001634bc00d4059875a0f1c005802d077e0c5c02c8d851c2638e409e90250886115c2899417054e31b466d927b0e0e1c7c90c812d1a62132c25b8e3680b3002c1e3803d00b2019c08b801a80cf12dc55d8bf30036019c5318c4314ea391a02cc3c7001600f402c84b711aa2aea02cc01b00160f1c01e941700b21b4c15240598036111405a8c76805b0eb401683bf0092144c9d8844900ed012601683bf075a0c5c55a8a6f0d0207b405c84ef071614441508245046615d4449402d807a00b428882b9026200b47858049012605ac1c5817f05420ac4179806f0a020904a0d860280931a0409883c700164084167838506be521c25a8abb03de03e413885d9053900b61e3800b0a2611240578343003500464568049002214a436c80aa8023012428788ad053e0b2c164804903e2149422180590cae029428a815d032a03bc07480d1200a12dc2598011090605cc2d9809c80230b2400386830016004427880a7017e0e341de83af061230ac65b802d081225344ab895b1926126c0048189200e33ca05fc00b1ba6029e003839d1f92406c18b93751d31016602c88ac813726dc4d4822f13690126456804900b3195c0528d7e809322b41ad815d032a03a4802809b26960d9c812809b269605740ca80e9200a0d9c93a81f9115a1a0c06884b7001600440f8804907920e2c10e804f00123a1402c8344809307c40088049077a00b467b8a9480931a6c024409b813622b434786570379026e456815d032a03bc80284b70016144c75f841b1996013c57a874d1469021e062809a80230ccc008801a80f7008c51d406186ee2fea018c9b913ae29344c54027954e009c016803100360dc403189de804f00c401e8027154e008c51d8503141e19ac28c8061070a006c4ef9177073a26d2030ca0f000e267401e838d004628ec5199429019a205408287710732021a018c0271396029c4da806100620e2408280cc8063006c4e58341154e00b403d8f5f017e00c425b81a6817f0aac157804280f7272c05389b500c228cc01e8027071a2a9c005815d0236401400480e901de041412881b7144a16fc5598967004628ec03d8039090a14543eb849713e1029e1ce802780c6009c4ef402f809e030c7e44027954e008c51d833f00920db42818a0f0cd6009c31e82bb014a0c5c0179105136900be0e18aa70a06283c0038a33004628ec0ec8a2d0fe63ce440b94290079009e553833f0a0619d48ca9331005e009c05380c71395029e0118a3b154e0cfc0248503232a493c04590fb141e19ac1b68675000e1b0c4da81d903a2029c8bd8a24814f153ca46408b8a2a3afc7dd4087947e277a03dc51b014d008e01187af00f628cc1fe803900eb0fb44f84023807a022c03d8a330046124401c85fd0eea006c05f8087071a210403a40bf8036277c8a4837107c6272a043c087136a277c102835302c64f7a045c07b1466008c24888450071008e04585150eea006c05f89df01ba283c28b867b007201ec51980231485037604389b50572272c1b893a7073e038a05fc08b0a2a1ff433d8285139627c403d8a33010e26d42f1839b22ea4e5c8a68a37017e00e4516864d23121f8c1f6408b810e26d403d8a330116277c33d82851396006c1cd9397007227c43a880bb94f22672045c087136a081435487c700f628cc299853909e2061c0458a3727da283c29188ff0b3e0fd44f8801b05c602ec2fe8ee115ba))) (q (q (ReplayFast.packedGroup 6 0x461200ec003007a006c0348039008a26e400e89a10c020e7434180050692110c86088090f5a198c32480af007601244e2931f017a19fc0ec804303710126001803d003601a401c80451372110c00e89a1015e26242e7802d0c020e7434180050692430440487ad10161f6432485e5115626fc3408ed7006e422402889c2808b00f4001801b218220243d6880b0fb201a401c8683000a192453c89890b9e01144d085eb115626fc0eb868123122712022c397000600f4860880b0fb201a401c8ec90c023fbc00589c5008a216a013c0db13a5008e00189f3015a26da010c5e90071005e41480a91359004605480a0800701ec0018a370cc6009c00b8f430d7614540088681007a21d415c803913963b5c7ed84430c9a058c516804913be369401180af133a080c02d877500421dca011c07b000628dc3318027002e3d0c0248da5002200f443a80391fb6110c15c802301a600ec7928076809302ec00180230092034c03d8a370cc6009c00b86bb0a2a006c00882b9139600f443a8039043a0dec02f800b003250dc0044049802201ec0138003146e198c00b86bb01ca00f443a80391fb628b415c89cb0a2a1a04055801f133a289425a85cb09ce1f341fa87930ac9005e00b89df10321f440088a79016626744e585cb290e2892017c209005d005e00d88150ee201ec00b80110572272c15e8357136a000c51b80270c9a205c3d688190fb21a041b88355040626749d28a2d000a4622017c0af014e0334063809d2212237c05888e501e5005e00881630d02000c00b853f144a196c017801b000a06f2017c2b90021005e0b188190fb201ec0178a2d0fe6070c00b89b510321ebc01380111dae27c401c83ed268a26741ce80b8802f01ec40c87d9005e28b43f087f30f46205c0138011098a000c51b86630d4e21c443681c5009200e41fd82b913e2272c01e843f091a023c28d84650212022400b40498022058c76b402f82c6004476b802f00f6206401c804913e212c40548a24809320643d78074805f00444da8f6b00723aec1fa88190f46009c03d89f11d8200f2013c01100f617ac2f485e5136a00e47b58a2c802301ec0018a37141e009c2ef85e5145a02a4512864b0022205c3d68f8d0079009e0138a0f000628dc01e84f5007201ec75389f0804f006c024807b000628dc331802f02c6009c35d881b0dd2283c75f803d08220002024c9f1141e000c51b807b00fe00f2017c02f13be004440a8771102e283c03d8003146e198c353801b0092193415e837120260d544da85a1040626749d284c714590126008881b0dd2205c3d6879f10321f64507807b000628dc331887110da272c87b8a2d0bca1f841fc8049007a13d40c686890c6240a42688179287a14da02dc2bd06de0d52017c02f145a283c0018a3700f600f40c6864d0166272a017c0b30022006c4e58fef136a20643a78a79133a00bc51280a927c627c2017c59b1031004603d8003146e198c00889df00923e5435d8a2d0bd63fbc4da401180b60044024807b000628dc33193a9136a0d2c7ca802f145a4e94603405b857a272c024802f80f6000c51b8663275226d47ca809714590046507807b000628dc33191051e9a26d401c8601002200bc1c680491f2a28b433f81d91d7610340214049941e09dc03d402f80f609dc01740438ffe01cc04c828a802301ec5078f4d0072000c51b8663004e1afc7ca838d002228b2017c07b000642ec51b40278a2a3afa008c097274a19fc1a5801b00760e2c024943f1dfe0b8c176805a8007006c07c867500f60bf44e58371000626d402080710cd6283a001c67505fa0cfc07c834b073a000c51693a51dfe0e2c0134003873a0cfc00d8003004e0c5c0e1808b0332140c00883d2804f009c17181c70cea0bf44e582430592195c01e8007067e008c26192e3086a27c424b8d3b017e01bc0614003873a19d412182c905fa195c01380f90696002c1c58209005e0b8c18681c70986000c8ad8c58805f002c1ce8007067e008c56983170386022c046802f0085022e01e807b000e177c33a90a9141e15447a9942880e303e415e803d00f6010403886690a36022c51640f98cea277c163824281173f6c01c404981f20edc1e18049133a080c4e582bd00460c8c34180fb0fee1fd43b887611d7a0d5416d8163144a034c03d80a9007a28b443a8f9500723b5c04540fb9396193403d86630d0d012602480f9867e28da024c9cb00f64f244da82091396193419183cd274a12fc516800303863d5c04e829501f100663028048802b005400c40f9a742006207ac57d0031017e302805e800f001c00c406f8c0a01ba079d3b50031007e00f801881e3160c00c40ef9ee60062016c02d003103b6a2b80188003000400c40eb99060062071c1930031038680b801881bf3c5400c40dd903e0062068c629003103367d58018818f0c4400c40c586020062061c605158102fe30292e6817b510c00c40b9a7d6006205acadb003102be148801881570a2400c40a98af20062053c5f5003102962f98018813b175400c409b8ba60062049c4a3003101de302858c80df10cc8a340358d0200d202cc66b0cd900de32581a28033016415c86811466271c00d80190a460ea41cf914d0daa26c4514803920f627b42a0880b1006173421f93d108262b644ed401994660ae44e3801b06fe) (ReplayFast.packedGroup 6 0x94014801f0ca21abc4018eed1d7a202c3e88443004e1f542d0805b02c6144c00d80f50009009e0548026803f000c32886af10063bb440587af0b82177c7d2802b13a6264415e88d9147e01844d4838d02c64c6c2dc940b0a26145400f402b80061944357880b0f5e3f6c021402980060074328803d004a1abc010802911b200d47d280370bbe000c2e088031d7a202c3d78fdb0072146c9f78053071a00ac4d24035807a000c00e802911b2009401080f5006a3f6c01c851b0926435a01ac0210006007401488d9006a00de9d289a8806b008407a803d0006007401482bd0ca2009435788031dda3af47a687d5007216841aa8163006701b475f402980060074328803d004a1abc4018ebd004200644e7802901ea2774034803908863f6c05789d3134617ac3ea4029842e202a012c003013e0072010c019004a301c01086690bca000c00e8651007a1abc40588030e9e1f643d78ebd1f2a3d8c3ea85150a3600e4221802900663b5c0b180351316268c02080370b5a01e2020c80b0f5e3edc05240379346080411b803707ea15a41318f9713ae026c9ff89ce806f1224804847e806b000c32882bd220a01844c3403393a601044d44029807a0084001801d0ca200640128c070d5e200c75e8f950a3600e428a85e50faa00a44e98991057a51140304029807a000c00e80190042009460385e50ca21abc4018ebd0faa3e5428d80390066110c28a880b0fb219a401440338886000c32886af10063af47b1838d1f2a1454776880b0fb219a42f281ff04220854289816300b6274c01980030ca21abc4018ebd1f2a1454221851325ee1a04a1984ee80671a041fa840b0ad201cc01981c327c100a630086810052139c24484ef08fe054c7cf827903a20202014c60107ea101c2b481c3010100960108003003a036401e85150a3600e475f8163007a146c01c84430a32008400c8003003a006c9a5907b1016200c3d78ebd1ec600944e98029127a273a014c38d015e03140f5868100950096001801d007a006c83d88031dda3af440580190626146c01c84430cd20af49d4835503fe16740628515007a146c01c84430f5e1f6428c8217134a27943008057004a0212010c01900060074328803d13b20dcc15e80210a32146c504803908863b5c0b1806111b21abc4cb89af101602bc3d7893d13d5008600c801d007a000c4ec80d503160e341b986510d5e202c40187af1d7a00a44cb82a10412008433086630cd600bc5158a09067e00d401b8043a3aa00e201bc2a10c023b5c844816c8043000c43e86bb018e0082014c003003a194400c89d906e600f435788090f5a0af403081630052019c43e8039000e3b5c5158f8d141100a60018651057a01840b185cf06e61abc40587af0cc619ac5158a09000e3b5c022401f8006194460386af10161f4401c8003004e007c05440279ed626442e58a06803f15ec8cb8084803329e4001801d007a006c83d880d0e5a200c75e88090f5a202c3ec874f06fe010c28a85190a3600e400c80270bca19a47b1838d1dd2058c00f89a9132200a49a389e480532644100874f00060dfc4f287df0146281c0c1809b0a5e196c7e0401f8052007c774816b08861a0407284b509ce0fd4205856900d6070c0e781c1059900a600182c70d02039410d80850f9e018c34a81c320c6139a013c00320f6202c3e887af004e1d3c1bf802900a2282401b934713d500de00f8a1f0fbe27aa013c5631fb600a40288fb70b9602a45034019807a010c28d80390a320d2c12e80190ac63f6c0134019807a007400d8043006e000c28c851b0072145483d880b0f5e1ad449e801913c900de00185190a3600e4109844305be012428a83991dd205a40b185bd20f620243d6880b0fb21f4401680dd01de026c01b806f0b9627a201bc997132226540038681006e266a037c00320f62034396880b0f360dfc05181830a5e114c22885a307ca1dfc0e98087140d012600185a10bbe179404d805113d646b450f40438006007401e801b20f6200c75e880b0f5e1e8c3a7837f1f2a010c12e82130092037405b806f00720a5404d80710b423fbc4cb8a1f261227aa038cf9506961f5435d80271fb6222a037c5e924de001c72f89ee80930e6410980030ca217042ef88672636222a021c003003a00f400d907b10063af47ca880b0f5e0dfc0218fa5009200e40148fb700a3265c7ed89908093000c74a907a8087000c00e803d003641ec4018ebd10161e6c021803924de001c4cd8f8b13dd010e0218003003a006c83d88031d7a3e5401485eb0d76198c0038003003a41ec4018ebd1f2a001450681d71455010e001801d007a006c83d88031d7a20243d686510faa17ac0038f8d136500a64d78fdb1351007600e80030052007400d8a79025d007601e8003003a272402180491386171c806880b10061f643d78ebd073a001c2ef9429137e00ac4e2817d16fe3e543f0848b007214541fa81de809300744e486550092033c4dc4049803a272401e857b138a19a400180f10bbe01244c482030b821ac47d28807100626fc28a851b1dda041c01c93611d7d0126021800301e2170410485d70d62202c3d78295008b502c01c40438006268400385c1007e26e44dd849706c629e44c4403b873a092200ec663007a000c860880b10121ebc3d6801d0b82465c2ef86070a56)) (q (ReplayFast.packedGroup 5 0xc00c816300aa4e944db810f0b9a27ca00cc0070065005e001800f00022734328803d003a255c0108a3920f220243d6801f001e00044e6801d12ae000c83c88031dda278415e801700323b5c0b1805506aa07fc06340198036008c01c8017005a1a040078001139a007400189e10a8219444f980190d6600bc4db40238072003c0108001139a00744ab800320f2200c4f082bd133e01542e791d902c610f403685128043003c00089cd003a255c00180070ca251cc40587af001e0004003803d1fce27ca00ec00f00020b1c00e829f14710076001803d001e00044e68a79133e3b5440487ad0ca2007400fcf8d14210076007800114f2267c00189cd1daa202c3e885cb290e289a00cc00f00020e341ce8022802f00f4001800f000227342ee85c10ca200562f689f2801f0054129800f002e26fa007c0b5073e011c042803d000649fc0078038802f19ec1cf93970072000c05a8047010a192401e84f50a2e508a00ac0b5002a00e401e839f008e02140078002802b0b441cf804700da4602006c03d0086000a000c0190006025400b82b9007a000c00c80010b8200fc00b86b50d4a00544d4884b109e013c00d8601057e0a7c87b808500be2824006804c802b3e940014001802e0ae400b80150032005c01e800300021f74003833321ee006c1bc8a6d1016200c406874f1d7a1cb400e85150a32408c75f899113ca00840b1905a803b000c0738f951456282427a83908003001c001801900360de452d8809100620343d68ebd0dd2007400f84bd002e0494001801906f200f404d865f0ac2038c17382e9004e03440008aa0803f005c01e80030032006c1bc8a5b10121eb44018ebd003a2034374880b0e9e197c26183f1003e061c013807d0042146487b80248043000c1bc8020804f061c01e80e901ee02a4012851501c2408a012cf950a6e28ac27a8a08803f005c32f84c3007a000c00c801b06f2296c40180c91d7a202c3a780e70002007c01286bb0bd200e4221809301be03b2012c02d007a146481189a901d6024c8ae401f8006006c1bc802d05a2024403e8a53003e1464010c99113ca39f47ae401f82c232240608c1a803b039c01e800309e202a48c280831f2a28aa00cc0170166005c01e8003057e0ae414f90f713a627744ec86490319005e010801900060074328803d004a1abc4018ebd0052007c01380070056236400b89868057268c4ee85eb10ea1f5401c8fdb13a5009e01e801d003200840128029003e009c00180a90061009e01e801d003200840128029003e000c32886af10161f4401380390a36124c00380a91336032c5114027803a000c01e80190042) (q (ReplayFast.packedGroup 4 0xf400180070012289c53b893905720a7c5088a3900b213d47254009801e000400282b91422001c51780b313c20afc01e8003053e006c51c837909ea0172003d0f7000b00040078017145e000c4e68651007a00247ed8039003641ec1bf880b10061e6c3d78eed000e0014233806513e617346818eeb14f24e944f0800b136e1acc0ba817100262d341e48b38800f0034003400b801e00044e689e1057a255c84c801c801300040078017145e27345088009007214a400589e112ae0af4008899f274a26dc102801510063bb41aa81630372003c000803d00060a7c51c827b13e50056001800f0002035c4e64011801e00044e680031daa0024000800f002e28bc4e6804f0021002e004800f0002273401e800314f2267c00d8ed510161e6c68189f28013003c0008017145e19fc4e680030012278453c88cd133e006c4db8ed510161d3c12b89f30cb61f7c5134009801e00045088017145e000c4e6865106e60064a3988090f5a00544cf801f1472017c06986670016002401d8293136d007e000800f002e28bc0018019139a0dcc3289473002a267c414857b144d005600180190b8200f40078001139a194400b8a2f274a26dc2f18014803b003c00089cd057a0d2c00b8a2f0006015408793a5136d00660078001139a0af41a58017145e) (ReplayFast.packedGroup 0 0x1e000400280b3057e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29905 : (runProg 6 (evenMask 217) (s29905,get4 s29905 0) p29905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h106 h109 h110 h116
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29905 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z5010 u15 15) u79 79) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1788,Z6654,Z1788,Z1788⟩,⟨(R u117 Z2848 117),Z7423,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4134,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,(R Z5252 u102 102),Z1176,Z1176⟩,⟨Z2025,Z6824,Z2025,Z2025⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7722 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4678,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1374 91),(R (R Z5852 u112 112) u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2270 106),Z7038,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3380⟩,⟨⟨Z669,(R (R Z4899 u78 78) u126 126),Z669,Z669⟩,⟨Z1520,Z6318,Z1520,Z1520⟩,⟨(R u116 Z2699 116),Z7192,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5043 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u4 Z1825 4),Z6732,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2900,(R Z7460 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z237,Z4219,Z237,Z237⟩,⟨(R u96 Z1210 96),(R (R Z5356 u102 102) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2062,(R Z6877 u64 64),Z2062,Z2062⟩,⟨(R u116 Z3098 116),(R Z7795 u64 64),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1393 91),Z6018,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2438 109),Z7070,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3427⟩,⟨⟨(R u65 Z849 65),(R (R Z4921 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1588 96),Z6402,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2729 53),Z7275,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4066 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1115,(R Z5061 u102 102),Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z6754,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2938 121),(R Z7511 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z310,Z4386,Z310,Z310⟩,⟨(R u121 Z1268 121),(R Z5540 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2182 106),Z6914,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z4777 u78 78) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1433 96),Z6129,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7098,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩,⟨⟨Z916,(R (R (R Z4945 u15 15) u79 79) u112 112),Z916,Z916⟩,⟨(R u96 Z1644 96),(R Z6491 u64 64),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2755 53),Z7315,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4106 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1132,(R Z5174 u112 112),Z1132,Z1132⟩,⟨Z1995,Z6784,Z1995,Z1995⟩,⟨Z2999,(R Z7622 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),Z4540,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,(R Z5704 u102 102),Z1322,Z1322⟩,⟨Z2233,Z6964,Z2233,Z2233⟩,Z3317⟩,⟨⟨Z595,(R (R (R Z4842 u78 78) u102 102) u112 112),Z595,Z595⟩,⟨Z1487,Z6246,Z1487,Z1487⟩,⟨Z2611,(R Z7144 u64 64),Z2611,Z2611⟩,Z3564⟩,⟨⟨(R u4 Z976 4),(R (R Z4978 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),Z6549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2809 53),(R Z7369 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1053 117),(R (R Z5024 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1799,(R Z6670 u64 64),Z1799,Z1799⟩,⟨(R (R Z2881 u52 52) u64 64),Z7431,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4162 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R (R Z5296 u112 112) u126 126),Z1180,Z1180⟩,⟨Z2029,Z6836,Z2029,Z2029⟩,⟨(R (R Z3077 u52 52) u64 64),(R Z7740 u64 64),(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4694,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1378 91),(R Z5862 u126 126),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2284 106),Z7053,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3386⟩,⟨⟨Z771,(R (R Z4905 u15 15) u79 79),Z771,Z771⟩,⟨(R u96 Z1537 96),Z6338,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u116 Z2709 116),Z7216,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R (R Z5047 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u4 Z1836 4),Z6736,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2904 116),Z7465,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z251,Z4258,Z251,Z251⟩,⟨(R u96 Z1217 96),(R Z5371 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2079 u102 102),Z6888,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7820,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4750 u15 15) u78 78) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6061,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7075,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3445⟩,⟨⟨Z882,(R (R Z4928 u15 15) u79 79),Z882,Z882⟩,⟨(R u91 Z1597 91),Z6418,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2738 117),Z7294,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4080 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,Z5074,Z1119,Z1119⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6767,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2947 57),Z7526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4470 u102 102),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5582 u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2194,Z6922,Z2194,Z2194⟩,Z3247⟩,⟨⟨(R u4 Z564 4),(R Z4785 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1439 96),Z6146,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7115,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505⟩,⟨⟨Z940,(R (R Z4949 u15 15) u79 79),Z940,Z940⟩,⟨(R u96 Z1648 96),Z6502,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u53 Z2759 53),(R Z7331 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4111 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1138,(R Z5192 u126 126),Z1138,Z1138⟩,⟨Z2007,Z6788,Z2007,Z2007⟩,⟨(R u57 Z3010 57),Z7646,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4552,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,(R Z5733 u112 112),Z1331,Z1331⟩,⟨(R Z2237 u105 105),(R Z6981 u64 64),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3337⟩,⟨⟨(R u109 Z644 109),(R (R Z4869 u78 78) u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1498 u125 125),Z6262,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2639,Z7155,Z2639,Z2639⟩,Z3585⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1734 u42 42),(R Z6565 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2820 53),(R Z7396 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R (R Z5028 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1808,Z6716,Z1808,Z1808⟩,⟨(R u116 Z2892 116),Z7441,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z208 65),Z4178,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1185,(R Z5308 u126 126),Z1185,Z1185⟩,⟨Z2038,Z6843,Z2038,Z2038⟩,⟨(R u116 Z3086 116),(R Z7753 u64 64),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1385 91),Z5970,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z7058,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,Z3413⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4912 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6358,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u116 Z2715 116),(R Z7237 u64 64),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4023 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z5051 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6740,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u57 Z2917 57),Z7474,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4286 u112 112),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u96 Z1223 96),(R Z5410 u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6898,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7834,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4761 u78 78) u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1420 u32 32),Z6078,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2472,(R Z7081 u64 64),Z2472,Z2472⟩,Z3470⟩,⟨⟨Z895,(R (R Z4933 u15 15) u79 79),Z895,Z895⟩,⟨(R u96 Z1636 96),Z6450,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u117 Z2744 117),Z7298,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4088 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,(R Z5108 u112 112),Z1123,Z1123⟩,⟨(R Z1946 u46 46),Z6772,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7577 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z334,(R Z4498 u102 102),Z334,Z334⟩,⟨Z1288,(R Z5660 u102 102),Z1288,Z1288⟩,⟨Z2212,Z6936,Z2212,Z2212⟩,(R Z3259 u125 125)⟩,⟨⟨(R u68 Z580 68),(R Z4794 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,Z6174,Z1469,Z1469⟩,⟨(R Z2581 u52 52),Z7123,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3533⟩,⟨⟨(R u91 Z948 91),(R (R Z4968 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1652 96),(R Z6530 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 Z2763 53),Z7343,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4115 u15 15) u79 79) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1160,(R Z5206 u126 126),Z1160,Z1160⟩,⟨Z2011,Z6798,Z2011,Z2011⟩,⟨(R u121 Z3027 121),(R Z7666 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4612,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z5742,Z1337,Z1337⟩,⟨Z2242,(R Z7000 u64 64),Z2242,Z2242⟩,Z3353⟩,⟨⟨Z654,(R (R Z4885 u78 78) u112 112),Z654,Z654⟩,⟨Z1506,(R Z6290 u64 64),Z1506,Z1506⟩,⟨(R u116 Z2648 116),(R Z7166 u64 64),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3591⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R (R (R Z5000 u15 15) u79 79) u102 102) u126 126),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u106 Z1752 106),Z6582,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2834 117),Z7401,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5039 u15 15) u79 79) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,Z6721,Z1816,Z1816⟩,⟨(R u116 Z2896 116),Z7447,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z218 65),Z4198,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),Z5336,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2046,(R Z6855 u64 64),Z2046,Z2046⟩,⟨(R u116 Z3093 116),Z7760,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z440,(R (R (R Z4740 u15 15) u78 78) u79 79),Z440,Z440⟩,⟨(R u91 Z1389 91),Z5990,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,Z7063,Z2407,Z2407⟩,Z3420⟩,⟨⟨(R u1 Z823 1),(R (R Z4917 u15 15) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1581 96),Z6370,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2721 53),Z7251,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4054 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,(R (R Z5055 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z6747 u64 64),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u121 Z2930 121),(R Z7487 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4302,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1231,(R (R Z5525 u102 102) u112 112),Z1231,Z1231⟩,⟨(R u106 Z2178 106),Z6905,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3231⟩,⟨⟨(R u4 Z548 4),(R Z4767 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1424 91),Z6109,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7087,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3489⟩,⟨⟨Z911,(R (R Z4938 u15 15) u79 79),Z911,Z911⟩,⟨(R u96 Z1640 96),Z6470,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u117 Z2751 117),Z7302,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4096 u15 15) u79 79) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1127,(R Z5134 u102 102),Z1127,Z1127⟩,⟨Z1978,Z6780,Z1978,Z1978⟩,⟨(R u121 Z2976 121),(R Z7587 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4526 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,(R (R Z5689 u102 102) u112 112),Z1305,Z1305⟩,⟨Z2223,Z6943,Z2223,Z2223⟩,(R u96 Z3297 96)⟩,⟨⟨(R u68 Z587 68),(R (R Z4819 u78 78) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,Z6210,Z1475,Z1475⟩,⟨(R u116 Z2599 116),Z7131,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3547⟩,⟨⟨(R u91 Z961 91),(R (R Z4974 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1656 96),Z6541,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2805 u102 102) u126 126),Z7356,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4120 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,Z5232,Z1165,Z1165⟩,⟨Z2020,Z6815,Z2020,Z2020⟩,⟨(R u121 Z3037 121),(R Z7686 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4658 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1368 91),(R Z5842 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2264 u42 42),(R Z7026 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3373⟩,⟨⟨Z660,(R Z4891 u78 78),Z660,Z660⟩,⟨Z1510,Z6306,Z1510,Z1510⟩,⟨(R u116 Z2693 116),(R Z7187 u64 64),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3606⟩,⟨⟨(R u68 Z1013 68),(R (R Z5006 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1773,Z6618,Z1773,Z1773⟩,⟨(R u117 Z2844 117),Z7413,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1032 53),(R (R Z5011 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1789,Z6661,Z1789,Z1789⟩,⟨Z2857,Z7424,Z2857,Z2857⟩⟩,⟨⟨Z175,(R Z4142 u102 102),Z175,Z175⟩,⟨Z1177,(R Z5261 u112 112),Z1177,Z1177⟩,⟨Z2026,Z6826,Z2026,Z2026⟩,⟨Z3052,(R Z7726 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z398 1),Z4682,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),Z5856,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2271 106),Z7042,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3382⟩,⟨⟨(R Z676 u46 46),(R (R Z4901 u78 78) u126 126),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1527 96),Z6322,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u116 Z2703 116),Z7197,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3974 u15 15) u78 78) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1087,(R (R Z5044 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u4 Z1827 4),Z6733,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2901,Z7461,Z2901,Z2901⟩⟩,⟨⟨Z248,(R Z4226 u112 112),Z248,Z248⟩,⟨Z1212,(R Z5359 u102 102),Z1212,Z1212⟩,⟨Z2066,(R Z6882 u64 64),Z2066,Z2066⟩,⟨Z3101,Z7798,Z3101,Z3101⟩⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1394,(R Z6026 u64 64),Z1394,Z1394⟩,⟨(R u109 Z2439 109),Z7071,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3428⟩,⟨⟨Z859,(R (R Z4923 u15 15) u79 79),Z859,Z859⟩,⟨(R u91 Z1590 91),Z6406,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2735 53),Z7280,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R Z5066 u112 112),Z1116,Z1116⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6763 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u121 Z2943 121),Z7512,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z317,Z4398,Z317,Z317⟩,⟨(R u121 Z1270 121),(R Z5568 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6916 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3237⟩,⟨⟨(R u4 Z560 4),(R Z4778 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1435,Z6130,Z1435,Z1435⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7106 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3500⟩,⟨⟨Z917,(R (R Z4946 u15 15) u79 79),Z917,Z917⟩,⟨(R u96 Z1645 96),Z6493,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2756 53),Z7321,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4107 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1134,(R (R Z5176 u112 112) u126 126),Z1134,Z1134⟩,⟨Z1998,Z6785,Z1998,Z1998⟩,⟨(R u57 Z3000 57),(R Z7626 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4544,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R Z5718 u112 112),Z1325,Z1325⟩,⟨Z2234,(R Z6970 u64 64),Z2234,Z2234⟩,Z3319⟩,⟨⟨Z599,(R (R Z4843 u78 78) u102 102),Z599,Z599⟩,⟨(R Z1495 u125 125),Z6250,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2613,Z7145,Z2613,Z2613⟩,Z3581⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1706 u105 105),Z6550,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2810 53),Z7377,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),(R (R Z5025 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z6678,Z1802,Z1802⟩,⟨(R Z2883 u64 64),(R Z7433 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4166,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5297 u112 112),Z1181,Z1181⟩,⟨Z2030,(R Z6838 u64 64),Z2030,Z2030⟩,⟨(R (R Z3078 u52 52) u64 64),Z7742,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4702 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1379 91),Z5867,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2293 u112 112),Z7055,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3388⟩,⟨⟨Z773,(R (R Z4907 u15 15) u79 79),Z773,Z773⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6346 u64 64),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u116 Z2710 116),Z7219,(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3987 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R (R Z5048 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u68 Z1848 68),Z6737,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2905,(R Z7467 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z254,(R Z4266 u102 102),Z254,Z254⟩,⟨(R u96 Z1219 96),(R Z5399 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6891,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7822 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4751 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1417 u27 27) u32 32),Z6062,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2459,Z7076,Z2459,Z2459⟩,Z3446⟩,⟨⟨Z885,(R (R (R Z4930 u15 15) u79 79) u112 112),Z885,Z885⟩,⟨(R u96 Z1633 96),Z6422,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u117 Z2740 117),Z7295,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4085 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1120,(R Z5086 u126 126),Z1120,Z1120⟩,⟨Z1931,Z6768,Z1931,Z1931⟩,⟨(R u57 Z2948 57),Z7528,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z330,(R (R Z4486 u102 102) u112 112),Z330,Z330⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5586 u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2196,Z6923,Z2196,Z2196⟩,Z3254⟩,⟨⟨(R u4 Z566 4),(R (R Z4787 u78 78) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z6158,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3506⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4950 u15 15) u79 79) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1649 96),Z6506,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2760 53),Z7333,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4112 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1141,Z5194,Z1141,Z1141⟩,⟨Z2008,Z6790,Z2008,Z2008⟩,⟨(R u57 Z3011 57),(R Z7651 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4598,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R Z5734 u112 112),Z1334,Z1334⟩,⟨(R Z2238 u105 105),Z6982,(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3341⟩,⟨⟨(R u109 Z645 109),(R Z4871 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1499 u125 125),Z6266,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u116 Z2645 116),(R Z7157 u64 64),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3586⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4997 u15 15) u79 79) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1736 u42 42),(R Z6566 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2821 53),Z7398,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5036 u15 15) u79 79) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1813,Z6717,Z1813,Z1813⟩,⟨Z2893,(R Z7443 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z212 65),(R Z4182 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,(R Z5328 u102 102),Z1186,Z1186⟩,⟨Z2040,Z6845,Z2040,Z2040⟩,⟨(R u116 Z3087 116),Z7754,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1386 91),Z5982,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7059,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3415⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4914 u15 15) u79 79) u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z6361,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u116 Z2716 116),Z7238,(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R (R (R Z5052 u15 15) u79 79) u126 126),Z1104,Z1104⟩,⟨(R u68 Z1857 68),Z6742,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2918 57),Z7476,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4290,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1224,(R Z5413 u126 126),Z1224,Z1224⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6900 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R Z3183 u46 46),(R Z7836 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4763 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6082,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7083,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3471⟩,⟨⟨Z899,(R (R Z4934 u15 15) u79 79),Z899,Z899⟩,⟨(R u96 Z1637 96),Z6453,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2745 117),Z7299,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4093 u15 15) u79 79) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,(R Z5113 u126 126),Z1124,Z1124⟩,⟨(R Z1948 u46 46),Z6773,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2955 57),Z7578,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4502 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,(R Z5662 u102 102),Z1299,Z1299⟩,⟨Z2220,Z6939,Z2220,Z2220⟩,(R Z3260 u125 125)⟩,⟨⟨(R u68 Z581 68),(R Z4795 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z6193,Z1471,Z1471⟩,⟨(R Z2582 u52 52),Z7125,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3534⟩,⟨⟨(R u91 Z954 91),(R (R Z4970 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1653 96),Z6533,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2780 117),(R Z7352 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4116 u15 15) u79 79) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,(R Z5223 u102 102),Z1161,Z1161⟩,⟨Z2012,Z6800,Z2012,Z2012⟩,⟨(R u121 Z3028 121),(R Z7672 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4614 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z5746,Z1338,Z1338⟩,⟨Z2247,(R Z7008 u64 64),Z2247,Z2247⟩,Z3355⟩,⟨⟨Z655,(R (R (R Z4887 u78 78) u112 112) u126 126),Z655,Z655⟩,⟨Z1507,Z6294,Z1507,Z1507⟩,⟨(R u116 Z2649 116),(R Z7171 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3593⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1761 u102 102),Z6602,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2835 117),(R Z7410 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R (R (R (R Z5040 u15 15) u79 79) u112 112) u126 126),Z1070,Z1070⟩,⟨Z1817,Z6722,Z1817,Z1817⟩,⟨(R u116 Z2897 116),Z7448,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z219 65),Z4200,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1206 u32 32),(R Z5338 u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2047,Z6860,Z2047,Z2047⟩,⟨(R u116 Z3095 116),(R Z7762 u64 64),(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩,⟨⟨Z461,(R (R (R Z4742 u15 15) u78 78) u79 79),Z461,Z461⟩,⟨(R u91 Z1390 91),Z5998,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2409,(R Z7067 u64 64),Z2409,Z2409⟩,Z3422⟩,⟨⟨(R u65 Z840 65),(R (R Z4918 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1583 96),Z6378,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2724 53),(R Z7256 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4056 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1110,(R (R (R Z5056 u15 15) u79 79) u126 126),Z1110,Z1110⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6748,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u121 Z2932 121),Z7491,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4306 u126 126),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R Z5528 u102 102),Z1235,Z1235⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6907,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4768 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6110,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7089,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3491⟩,⟨⟨Z913,(R (R (R Z4940 u15 15) u79 79) u102 102),Z913,Z913⟩,⟨(R u96 Z1641 96),Z6474,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7306 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4098 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,(R Z5135 u102 102),Z1128,Z1128⟩,⟨Z1982,Z6781,Z1982,Z1982⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7591,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4530,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1310,Z1310⟩,⟨Z2224,(R Z6945 u64 64),Z2224,Z2224⟩,(R u96 Z3299 96)⟩,⟨⟨(R u68 Z589 68),(R Z4822 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,Z6214,Z1476,Z1476⟩,⟨(R u116 Z2601 116),Z7132,(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3548⟩,⟨⟨Z966,(R (R Z4975 u15 15) u79 79),Z966,Z966⟩,⟨(R u96 Z1657 96),Z6542,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2806,Z7357,Z2806,Z2806⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4122,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1167,(R Z5233 u126 126),Z1167,Z1167⟩,⟨Z2021,(R Z6817 u64 64),Z2021,Z2021⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7691,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z384,(R Z4659 u112 112),Z384,Z384⟩,⟨(R u91 Z1370 91),(R (R Z5845 u112 112) u126 126),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2266 u42 42),Z7028,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3375⟩,⟨⟨Z663,(R Z4893 u78 78),Z663,Z663⟩,⟨Z1517,Z6309,Z1517,Z1517⟩,⟨(R u116 Z2694 116),Z7189,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3609⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5007 u15 15) u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1777,(R Z6626 u64 64),Z1777,Z1777⟩,⟨(R u117 Z2845 117),Z7414,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5022 u15 15) u79 79) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1790,Z6662,Z1790,Z1790⟩,⟨Z2859,Z7428,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z176 1),Z4146,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,Z5281,Z1178,Z1178⟩,⟨Z2027,(R Z6828 u64 64),Z2027,Z2027⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7731 u64 64),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4686 u126 126),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1376 91),Z5859,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2272 106),Z7043,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3384⟩,⟨⟨(R Z677 u46 46),(R (R Z4903 u78 78) u126 126),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1528 96),Z6326,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u116 Z2704 116),(R Z7201 u64 64),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R (R (R Z5045 u15 15) u79 79) u126 126),Z1088,Z1088⟩,⟨(R u4 Z1831 4),Z6734,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2902 116),Z7462,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z249,Z4230,Z249,Z249⟩,⟨(R u96 Z1213 96),(R Z5366 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6886,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7802 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1409,Z6042,Z1409,Z1409⟩,⟨(R u109 Z2441 109),Z7072,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3430⟩,⟨⟨Z864,(R (R (R Z4925 u15 15) u79 79) u102 102),Z864,Z864⟩,⟨(R u91 Z1592 91),Z6409,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2736 53),(R Z7282 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,Z5070,Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z6764,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7516,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z323,Z4410,Z323,Z323⟩,⟨(R u121 Z1271 121),(R (R Z5570 u112 112) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6917,Z2189,Z2189⟩,Z3243⟩,⟨⟨(R u4 Z561 4),(R Z4781 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1436,Z6134,Z1436,Z1436⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7107,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3501⟩,⟨⟨Z930,(R (R Z4947 u15 15) u79 79),Z930,Z930⟩,⟨(R u96 Z1646 96),Z6494,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2757 53),Z7322,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4108 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5177 u112 112),Z1135,Z1135⟩,⟨Z2001,Z6786,Z2001,Z2001⟩,⟨(R u57 Z3001 57),Z7633,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4546 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,Z5721,Z1326,Z1326⟩,⟨Z2235,Z6976,Z2235,Z2235⟩,Z3327⟩,⟨⟨Z605,(R (R Z4852 u78 78) u112 112),Z605,Z605⟩,⟨(R Z1496 u125 125),Z6253,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2634 u52 52),Z7149,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3582⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,Z6557,Z1712,Z1712⟩,⟨(R u53 Z2817 53),(R Z7387 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),(R (R Z5026 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,(R Z6686 u64 64),Z1803,Z1803⟩,⟨(R u116 Z2890 116),Z7434,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5300,Z1182,Z1182⟩,⟨Z2032,Z6839,Z2032,Z2032⟩,⟨(R u116 Z3083 116),Z7743,(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4714 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1381 91),Z5958,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u109 Z2323 109) 110),Z7056,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,Z3390⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4909 u15 15) u79 79) u102 102),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1553,Z6350,Z1553,Z1553⟩,⟨(R u116 Z2713 116),Z7220,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R (R (R Z5049 u15 15) u79 79) u126 126),Z1100,Z1100⟩,⟨(R u68 Z1851 68),Z6738,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2909,Z7468,Z2909,Z2909⟩⟩,⟨⟨Z257,Z4270,Z257,Z257⟩,⟨Z1221,(R (R Z5401 u112 112) u126 126),Z1221,Z1221⟩,⟨(R Z2081 u112 112),Z6892,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R Z3180 u64 64),Z7824,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4752 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1418 u27 27),Z6070,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2461,Z7077,Z2461,Z2461⟩,Z3456⟩,⟨⟨Z887,(R (R Z4931 u15 15) u79 79),Z887,Z887⟩,⟨(R u96 Z1634 96),Z6426,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u117 Z2741 117),Z7296,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4086 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,Z5087,Z1121,Z1121⟩,⟨Z1937,Z6769,Z1937,Z1937⟩,⟨(R u57 Z2950 57),(R Z7530 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4490 u102 102),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5654 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z6931 u64 64),Z2198,Z2198⟩,Z3256⟩,⟨⟨(R u68 Z574 68),(R (R Z4792 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,(R Z6165 u64 64),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7118,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3527⟩,⟨⟨(R Z943 u27 27),(R (R Z4951 u15 15) u79 79),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u96 Z1650 96),Z6510,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2761 53),Z7338,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4113 u15 15) u79 79) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z5196 u102 102),Z1146,Z1146⟩,⟨Z2009,(R Z6792 u64 64),Z2009,Z2009⟩,⟨(R u57 Z3013 57),(R Z7659 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4602,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R (R Z5736 u112 112) u126 126),Z1335,Z1335⟩,⟨(R Z2239 u105 105),Z6985,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3351⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4883 u78 78) u112 112),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨(R u116 Z2646 116),Z7160,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3587⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1738 u42 42),Z6570,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2822 53),Z7399,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5037 u15 15) u79 79) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1814,Z6718,Z1814,Z1814⟩,⟨Z2894,Z7444,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z213 65),Z4186,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1189,Z5329,Z1189,Z1189⟩,⟨Z2041,(R Z6847 u64 64),Z2041,Z2041⟩,⟨Z3090,Z7756,Z3090,Z3090⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1387 91),Z5986,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,Z3417⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4915 u15 15) u79 79),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z6362,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u116 Z2717 116),Z7243,(R u116 Z2717 116),(R u116 Z2717 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4050 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R (R Z5053 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6743,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u57 Z2922 57),(R Z7478 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4294,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u96 Z1226 96),(R Z5417 u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6902,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3211,(R Z7841 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z541 u79 79),(R Z4765 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1422 91),(R Z6098 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2476 u46 46),Z7084,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3472⟩,⟨⟨Z901,(R (R (R Z4935 u15 15) u79 79) u126 126),Z901,Z901⟩,⟨(R u96 Z1638 96),Z6454,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u117 Z2747 117),Z7300,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4094 u15 15) u79 79) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1125,Z5114,Z1125,Z1125⟩,⟨(R Z1950 u46 46),Z6774,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2974 121),Z7582,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4506 u102 102) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,(R Z5676 u102 102),Z1300,Z1300⟩,⟨Z2221,Z6940,Z2221,Z2221⟩,(R Z3263 u125 125)⟩,⟨⟨(R u68 Z583 68),(R (R Z4797 u78 78) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z6202,Z1472,Z1472⟩,⟨Z2585,(R Z7127 u64 64),Z2585,Z2585⟩,Z3545⟩,⟨⟨Z956,(R (R (R Z4972 u15 15) u79 79) u112 112),Z956,Z956⟩,⟨(R u96 Z1654 96),Z6537,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u117 Z2783 117),Z7353,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4118 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1162,(R Z5228 u112 112),Z1162,Z1162⟩,⟨Z2013,(R Z6805 u64 64),Z2013,Z2013⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7677 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4620,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,Z5749,Z1339,Z1339⟩,⟨Z2248,Z7009,Z2248,Z2248⟩,Z3357⟩,⟨⟨Z657,(R Z4889 u78 78),Z657,Z657⟩,⟨Z1508,Z6298,Z1508,Z1508⟩,⟨Z2658,Z7173,Z2658,Z2658⟩,Z3594⟩,⟨⟨(R u68 Z1010 68),(R (R Z5003 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,Z6606,Z1765,Z1765⟩,⟨(R u117 Z2836 117),Z7411,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R (R Z5041 u15 15) u79 79) u112 112),Z1076,Z1076⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,⟨(R u116 Z2898 116),Z7450,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z225,Z4210,Z225,Z225⟩,⟨(R Z1207 u32 32),Z5339,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2052,Z6871,Z2052,Z2052⟩,⟨(R u116 Z3096 116),(R Z7767 u64 64),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R (R Z4744 u15 15) u78 78) u79 79) u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1391 91),Z6006,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,Z7068,Z2418,Z2418⟩,Z3424⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4919 u15 15) u79 79) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6382,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u53 Z2725 53),Z7265,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,Z5057,Z1113,Z1113⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,⟨(R u121 Z2934 121),Z7501,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z304,Z4310,Z304,Z304⟩,⟨(R u57 Z1242 57),(R Z5535 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6909,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z4770 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6114,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2507,Z7096,Z2507,Z2507⟩,Z3493⟩,⟨⟨Z914,(R (R Z4941 u15 15) u79 79),Z914,Z914⟩,⟨(R u96 Z1642 96),(R Z6489 u64 64),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2753,Z7309,Z2753,Z2753⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4102 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R (R Z5136 u102 102) u126 126),Z1129,Z1129⟩,⟨Z1984,Z6782,Z1984,Z1984⟩,⟨(R u121 Z2981 121),(R Z7596 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4536,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R (R Z5692 u102 102) u112 112),Z1317,Z1317⟩,⟨Z2225,Z6952,Z2225,Z2225⟩,(R u96 Z3308 96)⟩,⟨⟨(R u68 Z590 68),(R Z4825 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,Z6222,Z1479,Z1479⟩,⟨(R u116 Z2602 116),Z7134,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3550⟩,⟨⟨Z970,(R (R Z4976 u15 15) u79 79),Z970,Z970⟩,⟨(R u96 Z1658 96),Z6545,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u53 Z2807 53),(R Z7361 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4126,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1169,(R Z5247 u102 102),Z1169,Z1169⟩,⟨Z2023,Z6819,Z2023,Z2023⟩,⟨(R u121 Z3039 121),Z7694,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,(R (R Z4666 u112 112) u126 126),Z387,Z387⟩,⟨(R u91 Z1372 91),(R (R Z5848 u112 112) u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2267,(R Z7030 u64 64),Z2267,Z2267⟩,Z3376⟩,⟨⟨Z664,(R Z4895 u78 78),Z664,Z664⟩,⟨Z1518,Z6310,Z1518,Z1518⟩,⟨(R u116 Z2697 116),Z7190,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3611⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5008 u15 15) u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1782,Z6634,Z1782,Z1782⟩,⟨(R u117 Z2846 117),Z7418,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1041 53),(R (R Z5023 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1796,(R Z6669 u64 64),Z1796,Z1796⟩,⟨(R (R Z2880 u52 52) u64 64),Z7429,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4154,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R Z5294 u112 112),Z1179,Z1179⟩,⟨Z2028,Z6829,Z2028,Z2028⟩,⟨(R (R Z3074 u52 52) u64 64),Z7735,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4690,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1377 91),Z5861,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2282 106),(R Z7052 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3385⟩,⟨⟨Z758,(R (R Z4904 u15 15) u79 79),Z758,Z758⟩,⟨Z1531,Z6330,Z1531,Z1531⟩,⟨(R u116 Z2705 116),Z7202,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,(R (R Z5046 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u4 Z1833 4),Z6735,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2903 116),Z7463,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z250,Z4250,Z250,Z250⟩,⟨(R u96 Z1216 96),Z5369,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6887,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7807 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z4749 u15 15) u78 78) u79 79) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1410,Z6054,Z1410,Z1410⟩,⟨Z2444,Z7073,Z2444,Z2444⟩,Z3441⟩,⟨⟨Z877,(R (R Z4926 u15 15) u79 79),Z877,Z877⟩,⟨Z1594,Z6410,Z1594,Z1594⟩,⟨(R u117 Z2737 117),(R Z7286 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4078 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,Z5072,Z1118,Z1118⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6766,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2946,Z7525,Z2946,Z2946⟩⟩,⟨⟨(R Z328 u79 79),Z4418,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5576,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2191,Z6919,Z2191,Z2191⟩,Z3245⟩,⟨⟨(R u4 Z563 4),(R (R Z4782 u78 78) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1438 96),Z6138,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7108,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3503⟩,⟨⟨(R Z938 u27 27),(R (R Z4948 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1647 96),Z6498,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2758 53),Z7323,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4110 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z5182,Z1137,Z1137⟩,⟨Z2004,Z6787,Z2004,Z2004⟩,⟨(R u57 Z3002 57),(R Z7642 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4548 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R Z5732 u112 112),Z1328,Z1328⟩,⟨(R Z2236 u105 105),Z6977,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3331⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4855 u78 78),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R Z1497 u125 125),Z6254,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2635 u52 52),Z7152,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3583⟩,⟨⟨(R u4 Z984 4),(R (R (R (R Z4995 u15 15) u79 79) u102 102) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1724,Z6558,Z1724,Z1724⟩,⟨(R u53 Z2818 53),(R Z7391 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1805,(R Z6706 u64 64),Z1805,Z1805⟩,⟨(R u116 Z2891 116),Z7439,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z207 65),Z4174,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1183,Z5302,Z1183,Z1183⟩,⟨Z2033,Z6842,Z2033,Z2033⟩,⟨Z3084,(R Z7747 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1384 91),Z5966,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z7057,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,Z3412⟩,⟨⟨(R Z780 u15 15),(R (R Z4910 u15 15) u79 79),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1568,Z6354,Z1568,Z1568⟩,⟨(R u116 Z2714 116),Z7221,(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4021 u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R (R Z5050 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u68 Z1853 68),Z6739,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2914 57),Z7471,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4278,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5402 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6894,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7831 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4756 u78 78) u102 102),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6074,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2463,Z7079,Z2463,Z2463⟩,Z3469⟩,⟨⟨Z888,(R (R Z4932 u15 15) u79 79),Z888,Z888⟩,⟨(R u96 Z1635 96),(R Z6446 u64 64),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u117 Z2742 117),Z7297,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3706⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4087 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1122,(R Z5103 u102 102),Z1122,Z1122⟩,⟨(R Z1945 u46 46),Z6770,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7556 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4494 u102 102),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5657 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6934,Z2207,Z2207⟩,(R Z3258 u125 125)⟩,⟨⟨(R u68 Z577 68),(R Z4793 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1461,(R Z6166 u64 64),Z1461,Z1461⟩,⟨Z2560,Z7122,Z2560,Z2560⟩,Z3531⟩,⟨⟨(R u91 Z945 91),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1651 96),Z6514,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2762 53),(R Z7342 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4114 u15 15) u79 79) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,Z5205,Z1158,Z1158⟩,⟨Z2010,Z6796,Z2010,Z2010⟩,⟨(R u121 Z3026 121),Z7660,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4610,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R Z5737 u112 112),Z1336,Z1336⟩,⟨(R Z2241 u105 105),Z6995,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3352⟩,⟨⟨Z653,(R (R Z4884 u78 78) u112 112),Z653,Z653⟩,⟨Z1505,Z6274,Z1505,Z1505⟩,⟨(R u116 Z2647 116),(R Z7162 u64 64),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3589⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4999 u15 15) u79 79) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z1746 106),Z6578,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2833 117),Z7400,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5038 u15 15) u79 79) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z6719,Z1815,Z1815⟩,⟨Z2895,Z7445,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z214 65),Z4190,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1198,(R Z5333 u112 112),Z1198,Z1198⟩,⟨Z2044,Z6850,Z2044,Z2044⟩,⟨(R u116 Z3092 116),(R Z7758 u64 64),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z436 u105 105),(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u91 Z1388 91),Z5989,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z7062,Z2406,Z2406⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R (R Z4916 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6366,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u116 Z2718 116),(R Z7247 u64 64),(R u116 Z2718 116),(R u116 Z2718 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4052 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,(R (R (R Z5054 u15 15) u79 79) u126 126),Z1107,Z1107⟩,⟨(R u68 Z1862 68),Z6745,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2929 57),(R Z7482 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z281,Z4298,Z281,Z281⟩,⟨(R u96 Z1228 96),(R Z5521 u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6904,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3230,(R Z7847 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z546,(R (R Z4766 u78 78) u126 126),Z546,Z546⟩,⟨(R u91 Z1423 91),Z6106,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7085,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3488⟩,⟨⟨Z908,(R (R Z4936 u15 15) u79 79),Z908,Z908⟩,⟨(R u96 Z1639 96),Z6462,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u117 Z2748 117),Z7301,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4095 u15 15) u79 79) u112 112),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1126,(R (R Z5131 u102 102) u112 112),Z1126,Z1126⟩,⟨Z1977,(R Z6778 u64 64),Z1977,Z1977⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7583,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4520,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R (R Z5687 u102 102) u112 112),Z1302,Z1302⟩,⟨Z2222,Z6941,Z2222,Z2222⟩,Z3295⟩,⟨⟨(R u68 Z586 68),(R Z4798 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z6206,Z1473,Z1473⟩,⟨(R u116 Z2598 116),Z7128,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3546⟩,⟨⟨(R u91 Z958 91),(R (R Z4973 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1655 96),Z6538,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u117 Z2786 117),Z7354,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4119 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,Z5229,Z1163,Z1163⟩,⟨Z2018,Z6809,Z2018,Z2018⟩,⟨(R u121 Z3036 121),(R Z7681 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4654 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R Z5839 u112 112),Z1340,Z1340⟩,⟨Z2259,(R Z7021 u64 64),Z2259,Z2259⟩,Z3359⟩,⟨⟨Z658,(R Z4890 u78 78),Z658,Z658⟩,⟨Z1509,Z6302,Z1509,Z1509⟩,⟨Z2665,Z7178,Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R (R Z5005 u15 15) u79 79) u112 112),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1771,Z6610,Z1771,Z1771⟩,⟨(R u117 Z2843 117),Z7412,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3971,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R (R Z5042 u15 15) u79 79),Z1077,Z1077⟩,⟨(R u4 Z1822 4),(R Z6730 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2899,(R Z7452 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z230,Z4218,Z230,Z230⟩,⟨(R Z1208 u32 32),(R Z5352 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2055,(R Z6873 u64 64),Z2055,Z2055⟩,⟨Z3097,(R Z7786 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4745 u15 15) u78 78) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1392 91),Z6010,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2423 u15 15) u45 45),Z7069,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3425⟩,⟨⟨(R u65 Z845 65),(R (R Z4920 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6398 u64 64),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u53 Z2728 53),Z7266,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4060 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,Z5059,Z1114,Z1114⟩,⟨(R u53 Z1874 53),Z6751,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2936 121),Z7502,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4374 u102 102),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5538,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6910,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4772 u78 78) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6126,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7097,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨Z915,(R (R Z4943 u15 15) u79 79),Z915,Z915⟩,⟨(R u96 Z1643 96),(R Z6490 u64 64),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2754 53),Z7310,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4104 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1130,(R Z5141 u112 112),Z1130,Z1130⟩,⟨Z1986,Z6783,Z1986,Z1986⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7604 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4538,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,(R Z5697 u102 102),Z1320,Z1320⟩,⟨Z2232,Z6961,Z2232,Z2232⟩,(R (R Z3311 u112 112) u126 126)⟩,⟨⟨(R u68 Z592 68),(R (R Z4838 u78 78) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,Z6234,Z1481,Z1481⟩,⟨Z2605,(R Z7136 u64 64),Z2605,Z2605⟩,Z3551⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4977 u15 15) u79 79) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z6546,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2808 53),Z7364,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4127,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1172,(R (R Z5251 u102 102) u112 112),Z1172,Z1172⟩,⟨Z2024,Z6823,Z2024,Z2024⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7696 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4674,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R Z5849 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2268 u42 42),(R Z7035 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3378⟩,⟨⟨Z666,(R (R Z4896 u78 78) u126 126),Z666,Z666⟩,⟨Z1519,Z6314,Z1519,Z1519⟩,⟨(R u116 Z2698 116),Z7191,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3613⟩,⟨⟨Z1023,(R (R Z5009 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1787,Z6642,Z1787,Z1787⟩,⟨(R u117 Z2847 117),(R Z7422 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29905 ok29905)
