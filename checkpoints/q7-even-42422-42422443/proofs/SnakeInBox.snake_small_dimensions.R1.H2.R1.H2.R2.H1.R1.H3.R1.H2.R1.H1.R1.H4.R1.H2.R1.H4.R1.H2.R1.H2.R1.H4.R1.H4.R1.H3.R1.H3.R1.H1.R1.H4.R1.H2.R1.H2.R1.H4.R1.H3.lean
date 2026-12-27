import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s37282 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 124809335472216) (lf 90117)) (node (lf 2214846491) (lf 98964973010996) (lf 2214846491) (lf 2214846491)) (node (lf 3825639465) (lf 837756399626174494) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 112158508220492) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1253521) (lf 3375437) (lf 6493920524759159963662) (lf 1253521)) (node (lf 88255274414891845003001860) (lf 1026938371845161046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819308721) (lf 7896044227642150830124) (lf 12819308721) (lf 12819308721)) (node (lf 7315693605) (lf 8456732756) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 3416479) (lf 6936768486617095995412) (lf 1187857)) (node (lf 1417261) (lf 94563637493788) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 8486421103894734667822) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 846754801915494414) (lf 7315693645) (lf 7315693645))) (node (node (lf 14429708439) (lf 86870478979102) (lf 990906277566218266) (lf 14429708439)) (node (lf 11879686313) (lf 981902372551442460) (lf 11879686313) (lf 11879686313)) (node (lf 5436465167) (lf 8486484157588052852788) (lf 5436465167) (lf 5436465167)) (node (lf 16443547829) (lf 1022425977802244128) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597573) (lf 3309861) (lf 5682272791614206427148) (lf 1597573)) (node (lf 4228112399) (lf 102262098051079) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550665754) (lf 927828392173748254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1035940072937799756) (lf 1794139) (lf 1794139))) (node (node (lf 10403029131) (lf 3359063) (lf 5903651735997144842254) (lf 10403029131)) (node (lf 10847144904496058220550) (lf 1035947767908483077) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 855787295642878112) (lf 927836089560449068) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1108012517094375590) (lf 8486529214475047567450) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456909) (lf 86870478536732) (lf 990899680093700116) (lf 11879456909)) (node (lf 97318390243469) (lf 1035923578652311580) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 95665968021550) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 855765299705135124) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 86870479208478) (lf 6936804522011184791584) (lf 14563877015)) (node (lf 12550824099) (lf 126452159528988) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 8412634134196832010298) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 124809335046180) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3309873) (lf 6936696424625011425292) (lf 565253)) (node (lf 855771350710796430) (lf 963883575726948357) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064438813) (lf 8412697169198452523038) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107619359) (lf 8486484171881704013902) (lf 6107619359) (lf 6107619359))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 7674638246268285353998) (lf 80999653353768227677749252)) (node (lf 3825541157) (lf 126451354222597) (lf 3825541157) (lf 3825541157)) (node (lf 55531042086981) (lf 981879285088993324) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 126452159610982) (lf 893027) (lf 893027))) (node (node (lf 12013723795) (lf 117656804573212) (lf 7305631311597431685142) (lf 12013723795)) (node (lf 34637770711055) (lf 927843783054671900) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504331) (lf 1035923580129165358) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 1022431474689376278) (lf 974899) (lf 974899))) (node (node (lf 50031738707979) (lf 1026915282100977708) (lf 990910676015448096) (lf 50031738707979)) (node (lf 103916265447589) (lf 774706005648179230) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 102262098264122) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 138003474677808) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335877) (lf 3211583) (lf 7010591487311040937996) (lf 335877)) (node (lf 2617548835) (lf 113258154016775) (lf 2617548835) (lf 2617548835)) (node (lf 69823216607263) (lf 7600842279266732589100) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832771233) (lf 1035945568885194836) (lf 14832771233) (lf 14832771233))) (node (node (lf 81604190059559036492267526) (lf 3539313) (lf 7010456383720266088468) (lf 81604190059559036492267526)) (node (lf 3020251147) (lf 810734797835190300) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 810743597954924590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 1022421578413490188) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 783713199668314117) (lf 7969714100451206758426) (lf 83572884127876)) (node (lf 8781505959783715651726) (lf 112158642372636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 7896134304032744914996) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 1022424877887946778) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 1035923578652311557) (lf 7969849220534656024624) (lf 33537319477275)) (node (lf 12819308695) (lf 7600869293167915466782) (lf 12819308695) (lf 12819308695)) (node (lf 12544308436063486623812) (lf 1026922978078392378) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293453) (lf 124809335242812) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3375389) (lf 7674485122781442850828) (lf 155655)) (node (lf 34636831121423) (lf 102263507550266) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515689) (lf 918821191039942686) (lf 1515689) (lf 1515689)) (node (lf 1108004270019068054) (lf 8486466156383682871372) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1646745) (lf 3539277) (lf 7674512145478718750734) (lf 1646745)) (node (lf 99517413531813) (lf 117655261069317) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 837764096207568940) (lf 1564849) (lf 1564849)) (node (lf 134705543946405) (lf 981902374833176662) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5435957263) (lf 3539325) (lf 990888684977258516) (lf 5435957263)) (node (lf 33538124849165) (lf 1035922479140667420) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 7896134300734210031662) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 124809334865934) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 981871586225405957) (lf 6936714450018637217824) (lf 2214797335)) (node (lf 3959857203) (lf 117656066375708) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300615) (lf 8486529193584326639668) (lf 114912858300615) (lf 114912858300615)) (node (lf 974951) (lf 1022435873407041568) (lf 974951) (lf 974951)))) (node (node (node (lf 1597575) (lf 3260711) (lf 7674521151578461880332) (lf 1597575)) (node (lf 88521357582479) (lf 927853682350473292) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559963) (lf 981871586225848350) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 963883575726997582) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 11476787339) (lf 3277145) (lf 6051252710184853962766) (lf 11476787339)) (node (lf 15503532199) (lf 119854284357639) (lf 15503532199) (lf 15503532199)) (node (lf 13356277955) (lf 1026915279752036396) (lf 13356277955) (lf 13356277955)) (node (lf 6913040457) (lf 1035947768579670106) (lf 6913040457) (lf 6913040457))) (node (node (lf 14027202705) (lf 98964972404764) (lf 5903651740395191353366) (lf 14027202705)) (node (lf 130304812884133) (lf 837768490630152220) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107553867) (lf 963865985285799982) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 972858890016981012) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458905) (lf 86870479306782) (lf 990893083829141536) (lf 12416458905)) (node (lf 31339638579221) (lf 8456732700) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716465226540220488) (lf 927843783457488954) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056411) (lf 1022425978204897318) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1613957) (lf 3178809) (lf 990879888347234316) (lf 1613957)) (node (lf 10625473221738958618640) (lf 981897977390645326) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810925) (lf 981871588641816606) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523538511) (lf 8486529207877977800782) (lf 8523538511) (lf 8523538511))) (node (node (lf 112711552835723) (lf 3457381) (lf 990900779202691086) (lf 112711552835723)) (node (lf 466985) (lf 126452763705446) (lf 466985) (lf 466985)) (node (lf 97926681115943860034904068) (lf 1026915281362780204) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909387) (lf 138001326563388) (lf 909387) (lf 909387))) (node (node (lf 7748434236364146507923) (lf 126450682527751) (lf 6936768487716607623190) (lf 7748434236364146507923)) (node (lf 97318524510351) (lf 1026922976333217820) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 95665968349230) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1022405086678351898) (lf 679987) (lf 679987))) (node (node (lf 102815008776331) (lf 94566926483500) (lf 990895283120865316) (lf 102815008776331)) (node (lf 134702591025317) (lf 7527055295275178770462) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 8486466146488078221370) (lf 5704933395) (lf 5704933395)) (node (lf 3514795) (lf 1022425979412856888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335897) (lf 3178821) (lf 7674692288364302270476) (lf 335897)) (node (lf 11208532131) (lf 119855693643860) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 8486285994806401679404) (lf 12819325103) (lf 12819325103)) (node (lf 1777825) (lf 1026940568519524436) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 3506547) (lf 6051252713483388846100) (lf 96217938927759)) (node (lf 3959775243) (lf 86867055984668) (lf 3959775243) (lf 3959775243)) (node (lf 127007486189767) (lf 837765193840148526) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859787) (lf 1022435872064864268) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 810734803271188510) (lf 6936768489915630878746) (lf 1237015)) (node (lf 62125695688749) (lf 1026933971449659420) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 927840487606960180) (lf 130306960629901) (lf 130306960629901)) (node (lf 1728691) (lf 1022435873004388378) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 95666438127662) (lf 7969849227131725791292) (lf 18143888187405)) (node (lf 12819259543) (lf 8412526032412612132894) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486509076) (lf 102262903799866) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260687) (lf 124809335259198) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3211553) (lf 6493920523659648335884) (lf 548875)) (node (lf 34636696870935) (lf 1026922978548154426) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638710399003) (lf 918821192918990878) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 8486484170782192386124) (lf 1777753) (lf 1777753))) (node (node (lf 1006739467) (lf 3244369) (lf 6493929531958414721038) (lf 1006739467)) (node (lf 6641602578041397330052) (lf 117656670666838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548473) (lf 7896125292435443646508) (lf 1548473) (lf 1548473)) (node (lf 1099004218327990436) (lf 1026938371106963542) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288604689) (lf 3441023) (lf 7010609506107596963860) (lf 3288604689)) (node (lf 90673421238059478307651596) (lf 810743593928343580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 729161) (lf 927837189072076846) (lf 729161) (lf 729161)) (node (lf 130307430383788) (lf 1022407285298987028) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3825410069) (lf 1026907585385365534) (lf 6789149504627947126816) (lf 3825410069)) (node (lf 3959840787) (lf 119854284357660) (lf 3959840787) (lf 3959840787)) (node (lf 113813078204559) (lf 1035926878798266420) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798679) (lf 1022413883442593828) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335443) (lf 3391789) (lf 6789095450437302304780) (lf 1335443)) (node (lf 105014032031895) (lf 1026932874152804428) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029082) (lf 86869740781598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020867820241050) (lf 113258019848270) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7010483402019495477262) (lf 7453250302387237781643)) (node (lf 15503581351) (lf 119855828156506) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 8412679162496524402732) (lf 14161600707) (lf 14161600707)) (node (lf 843817) (lf 119855224062042) (lf 843817) (lf 843817))) (node (node (lf 1812111379) (lf 112159112134684) (lf 7674539171474529533974) (lf 1812111379)) (node (lf 8707709976289488486540) (lf 963869282075574300) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 981880383795314734) (lf 13893214411) (lf 13893214411)) (node (lf 7584211025) (lf 1022401787874983958) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 86870479323166) (lf 990895282852429856) (lf 1269787)) (node (lf 33538661720085) (lf 7527046288075924013086) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226405969936) (lf 8486430117691059191866) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1711436586065756220) (lf 846773493613166640) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 581639) (lf 3309881) (lf 6789194529629104635916) (lf 581639)) (node (lf 1297054836638023696) (lf 1035941172919189582) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685107373) (lf 1026907584915603486) (lf 12685107373) (lf 12685107373)) (node (lf 1576309353374924830) (lf 1035941171509903438) (lf 1576309353374924830) (lf 1576309353374924830))) (node (node (lf 918828891447050372) (lf 3342697) (lf 7010438369321756573716) (lf 918828891447050372)) (node (lf 11879653541) (lf 8456634373) (lf 11879653541) (lf 11879653541)) (node (lf 8412634141899923931268) (lf 94566322405420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007659) (lf 1022401787203895308) (lf 1007659) (lf 1007659))) (node (node (lf 46731190542357) (lf 8926494748) (lf 990896381692985366) (lf 46731190542357)) (node (lf 131403519221903) (lf 102263037575196) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386380) (lf 8486340042399976734772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 1022413882771505178) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868939) (lf 918829990421299246) (lf 6936804530807277813808) (lf 120409073868939)) (node (lf 9002857885867424759972) (lf 8043564129339985739806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 8412697184591615311930) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 1130507972691607612) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3293509) (lf 7674701295563557027852) (lf 1187975)) (node (lf 1351717) (lf 8926396500) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 6862999537914772619308) (lf 12819226783) (lf 12819226783)) (node (lf 843875) (lf 119855223881812) (lf 843875) (lf 843875))) (node (node (lf 113810124955787) (lf 3408249) (lf 7010483405318030360596) (lf 113810124955787)) (node (lf 12550774955) (lf 1035914782559158300) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 8486340039101441851438) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 1022399588314824718) (lf 1663147) (lf 1663147))) (node (node (lf 10256777031044749778950) (lf 918821190502694917) (lf 990893083426488346) (lf 10256777031044749778950)) (node (lf 11216124826914795126824) (lf 113258154016796) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8707854109071898132620) (lf 98963563380788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 1022408385615937568) (lf 958549) (lf 958549))) (node (node (lf 10478020867438799962132) (lf 98964972666932) (lf 990906279847919676) (lf 10478020867438799962132)) (node (lf 16577257623) (lf 810734802801426462) (lf 16577257623) (lf 16577257623)) (node (lf 5973401623) (lf 7896134317226884448332) (lf 5973401623) (lf 5973401623)) (node (lf 3195157) (lf 1022435875822960708) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 1035930175722176519) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115739) (lf 7896134291938117009438) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691760790363645214744) (lf 8486529206778466173004) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1812062219) (lf 3375445) (lf 7231799294908138962958) (lf 1812062219)) (node (lf 8412526040113757855876) (lf 117656200593415) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12416589985) (lf 7896134299634698403884) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563297027211302) (lf 1035945570495938646) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 126452897726469) (lf 7231979442191768993812) (lf 10805715087)) (node (lf 103915460059301) (lf 95663149137948) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399365) (lf 1026916379263664174) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 1022418280415428628) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 1035914782559158279) (lf 7231916398394055458848) (lf 5973155865)) (node (lf 12148170899) (lf 125351842578460) (lf 12148170899) (lf 12148170899)) (node (lf 8781587041621250719886) (lf 7600977394952135344186) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974937) (lf 1022424878559035428) (lf 974937) (lf 974937)))) (node (node (node (lf 1089541) (lf 3522861) (lf 7969687071156861091852) (lf 1089541)) (node (lf 720663361889681550) (lf 112159112429644) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1548349) (lf 8486466131094915432478) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 8486466157483194499150) (lf 14832853197) (lf 14832853197))) (node (node (lf 24740957921293) (lf 3162463) (lf 990879888481452046) (lf 24740957921293)) (node (lf 3288670247) (lf 125353251962980) (lf 3288670247) (lf 3288670247)) (node (lf 55530505150531) (lf 963864886713696300) (lf 55530505150531) (lf 55530505150531)) (node (lf 925769) (lf 1035953267077333092) (lf 925769) (lf 925769))) (node (node (lf 10403094675) (lf 8926167068) (lf 6789122477532624715798) (lf 10403094675)) (node (lf 34637904994347) (lf 98963563118620) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893198019) (lf 1026916380069101614) (lf 13893198019) (lf 13893198019)) (node (lf 958547) (lf 846759199962005526) (lf 958547) (lf 958547))) (node (node (lf 32437539397643) (lf 927836090164428844) (lf 990899680899006496) (lf 32437539397643)) (node (lf 93091568025198314593222676) (lf 8043555122140730982430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 963872580610719802) (lf 14027448465) (lf 14027448465)) (node (lf 3162371) (lf 1022424879364341808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3473723) (lf 7674638245168773726220) (lf 1630343)) (node (lf 10805829777) (lf 113257214492679) (lf 10805829777) (lf 10805829777)) (node (lf 1564735) (lf 86869741010974) (lf 1564735) (lf 1564735)) (node (lf 14832836817) (lf 113258154295374) (lf 14832836817) (lf 14832836817))) (node (node (lf 43432789811215) (lf 3375473) (lf 5903651739295679725588) (lf 43432789811215)) (node (lf 1400875) (lf 8926511228) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 7600869301964008489006) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 1022413881831981068) (lf 1941731) (lf 1941731))) (node (node (lf 83418980732527781374738436) (lf 9060728860) (lf 6789122479731647971354) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 1026932871938015260) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849485) (lf 918833285667848244) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 1022420479841370138) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952621706) (lf 963865983540641799) (lf 7305757426680649449520) (lf 981886983952621706)) (node (lf 9002857885867424645268) (lf 783713204902936606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569875) (lf 981886981804605498) (lf 14698569875) (lf 14698569875)) (node (lf 3490059) (lf 936852083230507068) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1187973) (lf 3227975) (lf 990906276626694156) (lf 1187973)) (node (lf 55528894308389) (lf 8456404999) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 810742498443296812) (lf 12819226783) (lf 12819226783)) (node (lf 1892579) (lf 126451354222676) (lf 1892579) (lf 1892579))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 6493992585651732906004) (lf 7600770206283894702214)) (node (lf 11745452171) (lf 810742494416699420) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7600977388355065577518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 1130491476929937422) (lf 8389533805) (lf 8389533805))) (node (node (lf 14429659287) (lf 927828389891653639) (lf 990896381961420826) (lf 14429659287)) (node (lf 97318524526761) (lf 126450682986524) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465227) (lf 8486466143189543338036) (lf 5436465227) (lf 5436465227)) (node (lf 8389566517) (lf 1022420480244023328) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 1035926879268028468) (lf 7969930297422576746566) (lf 1302559)) (node (lf 1107986675349635222) (lf 7896044219945569435678) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441748167) (lf 963882476215369804) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326229) (lf 124809335324742) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 5903597691702104670220) (lf 155653)) (node (lf 18144022421519) (lf 98964502642695) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639449) (lf 837756400431480862) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 112158642438220) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1384593) (lf 3440973) (lf 6936642382528994508814) (lf 1384593)) (node (lf 99517413499043) (lf 1035945570965700694) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819308705) (lf 8043618180232095678508) (lf 12819308705) (lf 12819308705)) (node (lf 6778560549) (lf 8412697199984778100822) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973581) (lf 3441021) (lf 7010555462912068419604) (lf 1140973581)) (node (lf 24741897609229) (lf 963864884028997660) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 918829989012013102) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 1022424877082640398) (lf 7315693613) (lf 7315693613))) (node (node (lf 7895918115861830975622) (lf 963857190602063902) (lf 990910675612794906) (lf 7895918115861830975622)) (node (lf 11879686289) (lf 1026938369496236060) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 981883682330198068) (lf 5302214727) (lf 5302214727)) (node (lf 16443539636) (lf 936836690067718176) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 1138823) (lf 3162407) (lf 5903633720499123699724) (lf 1138823)) (node (lf 88521357615255) (lf 102263641997370) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550600218) (lf 927828392979054622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107586635) (lf 112158508449868) (lf 6107586635) (lf 6107586635))) (node (node (lf 11476770955) (lf 3424599) (lf 6936669404126758780942) (lf 11476770955)) (node (lf 10847144907794660253702) (lf 1035947769988956250) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1597507) (lf 927836089694666796) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1026940569324912730) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 94566925828124) (lf 7674737328758622568468) (lf 14026940557)) (node (lf 103915728511117) (lf 95665028186140) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 8043744282121173909550) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1022424877485293588) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780629) (lf 86869740339205) (lf 7010591498306157215776) (lf 10805780629)) (node (lf 12550824083) (lf 126452293746716) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 8486421110491804434490) (lf 62127843434573) (lf 62127843434573)) (node (lf 1040507) (lf 1022418281623388198) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3375413) (lf 7010483400919983849484) (lf 1155205)) (node (lf 1318945) (lf 963883578881130574) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 8486484145493424947230) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523571279) (lf 981897975981359182) (lf 8523571279) (lf 8523571279))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 7305739393590442262542) (lf 81000833945388945089052676)) (node (lf 335909) (lf 126452159528965) (lf 335909) (lf 335909)) (node (lf 97926090784102505085681668) (lf 981879285223211052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 126452293828710) (lf 893003) (lf 893003))) (node (node (lf 14161207443) (lf 119855827861532) (lf 7674566193072293806102) (lf 14161207443)) (node (lf 91277957943850287122169894) (lf 102260219002908) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1035923580263383086) (lf 1679437) (lf 1679437)) (node (lf 1007667) (lf 1022435872735952918) (lf 1007667) (lf 1007667))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667397) (lf 6789194542823244169252) (lf 85232590831888008332066826)) (node (lf 103916265447573) (lf 774706005782396958) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 102263037788218) (lf 5839167571) (lf 5839167571)) (node (lf 3326211) (lf 846777891659677752) (lf 3326211) (lf 3326211)))) (node (node (node (lf 204817) (lf 3244351) (lf 7231952416195958210572) (lf 204817)) (node (lf 2885984291) (lf 113258758389838) (lf 2885984291) (lf 2885984291)) (node (lf 1432179320012783646) (lf 783720898799976492) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1810593) (lf 117655261069396) (lf 1810593) (lf 1810593))) (node (node (lf 81605370651179753903570950) (lf 3359091) (lf 7674539170375017906196) (lf 81605370651179753903570950)) (node (lf 3154468899) (lf 837756396002066460) (lf 3154468899) (lf 3154468899)) (node (lf 98531217821735768226848774) (lf 810743598760230958) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056431) (lf 1022424876948422668) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 783713205506916382) (lf 990879889286758426) (lf 810731505810817156)) (node (lf 8781505959783715618958) (lf 113255335444508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 8043708256622689763380) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056371) (lf 1022425977399590938) (lf 2056371) (lf 2056371))) (node (node (lf 15944730714125) (lf 1035923578652311559) (lf 990906279042613296) (lf 15944730714125)) (node (lf 12416508055) (lf 810734799982854174) (lf 12416508055) (lf 12416508055)) (node (lf 12544308436063486623764) (lf 1035930176393625658) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162383) (lf 138003474776124) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3490077) (lf 990869992742436876) (lf 286727)) (node (lf 2214846479) (lf 963872583764852794) (lf 2214846479) (lf 2214846479)) (node (lf 1515673) (lf 7896125284738862252062) (lf 1515673) (lf 1515673)) (node (lf 9076770979996205891734) (lf 963882477960216652) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1646761) (lf 3457359) (lf 990873291411587086) (lf 1646761)) (node (lf 125905692598437) (lf 117656670568534) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564833) (lf 837764097012875308) (lf 1564833) (lf 1564833)) (node (lf 1099008066820260036) (lf 981902374967394390) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 2214731789) (lf 3359103) (lf 6936804515414115024916) (lf 2214731789)) (node (lf 90671650296583557193433100) (lf 94565516541980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 598085) (lf 8043708253324154880046) (lf 598085) (lf 598085)) (node (lf 15906676941) (lf 138003474399246) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 981871589111578654) (lf 7010501426313609642016) (lf 3825410071)) (node (lf 3557187619) (lf 117656200593436) (lf 3557187619) (lf 3557187619)) (node (lf 114912858300559) (lf 1026919678603984948) (lf 114912858300559) (lf 114912858300559)) (node (lf 974935) (lf 124809335013408) (lf 974935) (lf 974935)))) (node (node (node (lf 1204363) (lf 3309863) (lf 990874390789013516) (lf 1204363)) (node (lf 105014166282391) (lf 112159112200268) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399648923) (lf 1026907583170641950) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 981897974504915022) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 13624270987) (lf 3342681) (lf 6493974567954688507918) (lf 13624270987)) (node (lf 11745419427) (lf 119855828041818) (lf 11745419427) (lf 11745419427)) (node (lf 13624713411) (lf 94565516869676) (lf 13624713411) (lf 13624713411)) (node (lf 6913040425) (lf 1035947769384976474) (lf 6913040425) (lf 6913040425))) (node (node (lf 7674638256168252850316) (lf 98959536390151) (lf 6493947550754970746902) (lf 7674638256168252850316)) (node (lf 6936768500368374268044) (lf 918833285130780700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214667) (lf 963865986091106350) (lf 5302214667) (lf 5302214667)) (node (lf 16040911023) (lf 1022435872601735188) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563942553) (lf 86869874556933) (lf 7010609512704666730528) (lf 14563942553)) (node (lf 33538930286629) (lf 6420241643651337650206) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 7896134307331279798330) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056379) (lf 1022431475763118118) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3211577) (lf 6493992581253686394892) (lf 122887)) (node (lf 10625473221738958618640) (lf 981897977524863054) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810909) (lf 8486529181489698734110) (lf 68723570810909) (lf 68723570810909)) (node (lf 5839118367) (lf 1026933972255146062) (lf 5839118367) (lf 5839118367))) (node (node (lf 112711552868493) (lf 3506533) (lf 990906276760911886) (lf 112711552868493)) (node (lf 11342766245) (lf 126452293746695) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311491) (lf 1026915281496997932) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 1022395190134030348) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 7516422149) (lf 7010555464011580047382) (lf 1220629)) (node (lf 105015240155303) (lf 1035930175722176540) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531386436) (lf 7600896326860307644468) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 1130491477735243802) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407194820747) (lf 94566926499884) (lf 6789194543922755797030) (lf 120407194820747)) (node (lf 134702591025301) (lf 7600842271570151194654) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107619411) (lf 963872582355566650) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 1022435875017654328) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3195205) (lf 7969840193544191967244) (lf 598041)) (node (lf 12013838499) (lf 125353251864660) (lf 12013838499) (lf 12013838499)) (node (lf 12819325087) (lf 783720900679024684) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 1035947767908483156) (lf 1712289) (lf 1712289))) (node (node (lf 113810124972175) (lf 3539315) (lf 6493974571253223391252) (lf 113810124972175)) (node (lf 90067113590792198824411146) (lf 963857187447488540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 7896044228741662457902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 124809334849548) (lf 1859755) (lf 1859755))) (node (node (lf 10256524826167014998022) (lf 837756401035460638) (lf 990888685379911706) (lf 10256524826167014998022)) (node (lf 62125695688721) (lf 1035941170838618140) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132676) (lf 927840487741177908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056518695862450) (lf 124809334964250) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477269) (lf 837768495663366196) (lf 990896384243122236) (lf 33537319477269)) (node (lf 12013854871) (lf 8486313008707584557086) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 102263038017594) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 138003474792510) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3244321) (lf 6789068428839538032652) (lf 286739)) (node (lf 2080595991) (lf 1026922978682372154) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 918821193724297246) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401685) (lf 981896876469731404) (lf 5973401685) (lf 5973401685))) (node (node (lf 1812045835) (lf 3260753) (lf 6789077437138304417806) (lf 1812045835)) (node (lf 8412490009117514285188) (lf 117656804884566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685025441) (lf 918828889500385324) (lf 12685025441) (lf 12685025441)) (node (lf 9003074083391570215076) (lf 1026938371241181270) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436088337) (lf 3473791) (lf 7674692292762348781588) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 837765192095219740) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 927837189206294574) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1022408384810631188) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 1026907585519583262) (lf 6789194540624220913696) (lf 5972893717)) (node (lf 1482931) (lf 119855089664028) (lf 1482931) (lf 1482931)) (node (lf 131405532684431) (lf 98964368916532) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 1022418281489170468) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3440941) (lf 6936669403027247153164) (lf 1597587)) (node (lf 105014032031887) (lf 1026932874287022156) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 86869874999326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820175514) (lf 113258154065998) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 1155085) (lf 3473755) (lf 7231844330904412749838) (lf 1155085)) (node (lf 8486285992611741450374) (lf 1035953265466703877) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 8486466138791496826924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925797) (lf 119855224160346) (lf 925797) (lf 925797))) (node (node (lf 5570207763) (lf 113258623778844) (lf 990876590483390486) (lf 5570207763)) (node (lf 8707709974640019669132) (lf 981883680853491740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 981880384600621102) (lf 13758980291) (lf 13758980291)) (node (lf 7583965233) (lf 1022405086409916438) (lf 7583965233) (lf 7583965233))) (node (node (lf 32437673631771) (lf 783720902088310828) (lf 7231979448788838760480) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 7600833264370896437278) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 927843785336537146) (lf 14027448525) (lf 14027448525)) (node (lf 1711436586065690684) (lf 1022420481317765168) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1171591) (lf 3359035) (lf 6936768482219049484300) (lf 1171591)) (node (lf 1297054836503805968) (lf 1035941170838618119) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916399665325) (lf 1035914783230836766) (lf 103916399665325) (lf 103916399665325)) (node (lf 1576329144852725790) (lf 1035941172315209806) (lf 1576329144852725790) (lf 1576329144852725790))) (node (node (lf 918828891648401540) (lf 3359083) (lf 7674521155976508391444) (lf 918828891648401540)) (node (lf 12416524453) (lf 8926511216) (lf 12416524453) (lf 12416524453)) (node (lf 1026930679425286276) (lf 94566456623148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 614443) (lf 1022405085738827788) (lf 614443) (lf 614443))) (node (node (lf 46732801155093) (lf 8455946245) (lf 990900779739562006) (lf 46732801155093)) (node (lf 96218744414351) (lf 927853678659469340) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124496039062568972) (lf 837768494254080052) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 1130500273828397082) (lf 2007251) (lf 2007251))) (node (node (lf 837756402512576650) (lf 927837185984806919) (lf 7010591507102250238000) (lf 837756402512576650)) (node (lf 9002857885867424759956) (lf 8412499010814847860766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134467) (lf 8486484160886587736122) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 882808887701962812) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3342661) (lf 990896381021896716) (lf 1253511)) (node (lf 29140078338083) (lf 8926494804) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325103) (lf 7600869300864496861228) (lf 12819325103) (lf 12819325103)) (node (lf 811075) (lf 1035953265466703956) (lf 811075) (lf 811075))) (node (node (lf 113811198697611) (lf 3424633) (lf 7674566191972782178324) (lf 113811198697611)) (node (lf 11611234443) (lf 86868935032860) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 837765195719196718) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023323630321834) (lf 1022401787338113038) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777031044682629126) (lf 918821194328277022) (lf 7010609509406131847194) (lf 10256777031044682629126)) (node (lf 91882494582086001678942224) (lf 117653516222492) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854107422429315212) (lf 98964368687156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 1022413883174158368) (lf 958517) (lf 958517))) (node (node (lf 10478020867438799962124) (lf 963869285229969460) (lf 990910677894496316) (lf 10478020867438799962124)) (node (lf 855785096216887446) (lf 7527109338470707314718) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106488855) (lf 8043708269816829296716) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 124809335308356) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 7674512144379207122956) (lf 1138821)) (node (lf 34636696838159) (lf 1035930177937129530) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576050203) (lf 8043708244528061857822) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 1026932872743518284) (lf 14564384969) (lf 14564384969))) (node (node (lf 2885902347) (lf 3424597) (lf 7305586271203111387150) (lf 2885902347)) (node (lf 1368103) (lf 117656804900950) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 8043708252224643252268) (lf 1515697) (lf 1515697)) (node (lf 131407143297191) (lf 117656066588758) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456911) (lf 8926511111) (lf 7674701299961603538964) (lf 11879456911)) (node (lf 95119232770189) (lf 963865983540641820) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1035923578652622894) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 846758100450377748) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 86868935032837) (lf 7674638256163890004000) (lf 10268893333)) (node (lf 1532083) (lf 125352647884828) (lf 1532083) (lf 1532083)) (node (lf 1071971074416656526) (lf 918836584202731578) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7986683961) (lf 1022425978070679588) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 106501) (lf 3457327) (lf 990876589812301836) (lf 106501)) (node (lf 855771900802187414) (lf 112159112527948) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064504365) (lf 963857189192777758) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832845004) (lf 963883577471844430) (lf 14832845004) (lf 14832845004))) (node (node (lf 42333143965709) (lf 3244383) (lf 7305649321597894688782) (lf 42333143965709)) (node (lf 3825541159) (lf 125353252061284) (lf 3825541159) (lf 3825541159)) (node (lf 55531042021443) (lf 8412697176895033917484) (lf 55531042021443) (lf 55531042021443)) (node (lf 925737) (lf 125352647983204) (lf 925737) (lf 925737))) (node (node (lf 12013707411) (lf 117653515763717) (lf 6936696430122569564182) (lf 12013707411)) (node (lf 34637904994343) (lf 98964368424988) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698537163) (lf 1026916380874407982) (lf 14698537163) (lf 14698537163)) (node (lf 958515) (lf 1022420479572934678) (lf 958515) (lf 958515))) (node (node (lf 50029725442059) (lf 94566926155820) (lf 990900780410650656) (lf 50029725442059)) (node (lf 101716973740197) (lf 8412490003615593103390) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 981886979388637242) (lf 14027432137) (lf 14027432137)) (node (lf 3195139) (lf 1022431476434206768) (lf 3195139) (lf 3195139)))) (node (node (node (lf 139271) (lf 3506491) (lf 7969786150348663422988) (lf 139271)) (node (lf 1319071) (lf 113258758275150) (lf 1319071) (lf 1319071)) (node (lf 34638576082975) (lf 86869875228702) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810649) (lf 113258154393678) (lf 1810649) (lf 1810649))) (node (node (lf 43433863553039) (lf 3408241) (lf 6493947549655459119124) (lf 43433863553039)) (node (lf 3154485291) (lf 9060728956) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 7896017207143898185774) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 1022418279878557708) (lf 2056429) (lf 2056429))) (node (node (lf 83418980840614172431630340) (lf 774706006252159006) (lf 6936696432321592819738) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 1035940071326973980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 7896125296833490157620) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 1130506870898262042) (lf 2023635) (lf 2023635))) (node (node (lf 981886983751221386) (lf 963865986829303854) (lf 7674692308155511570480) (lf 981886983751221386)) (node (lf 12416606375) (lf 783713205037154334) (lf 12416606375) (lf 12416606375)) (node (lf 48933972369429) (lf 8486529196882861523002) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 1022431477239513148) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3260743) (lf 990910674673270796) (lf 1253509)) (node (lf 55528894341157) (lf 981902375437156438) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341489) (lf 810742499248603180) (lf 12819341489) (lf 12819341489)) (node (lf 1859779) (lf 126452293746772) (lf 1859779) (lf 1859779))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7231862348601457147924) (lf 7600842263877932630150)) (node (lf 12550758563) (lf 837764092583575580) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489704943750) (lf 918829987132964910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 1022407284896333838) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671546515) (lf 927828393717252126) (lf 990899680496353306) (lf 10671546515)) (node (lf 11879702701) (lf 7516880924) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 963869283820683316) (lf 5436465223) (lf 5436465223)) (node (lf 7852564565) (lf 1130506871300915232) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454295) (lf 98964972896308) (lf 990906280519008326) (lf 18144022454295)) (node (lf 1107989974287171734) (lf 8043618172535514284062) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441748119) (lf 1026932871938080844) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 972891875365814352) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548869) (lf 3326231) (lf 6493893502061884063756) (lf 548869)) (node (lf 34636831121431) (lf 918836587491065914) (lf 34636831121431) (lf 34636831121431)) (node (lf 1405154423310975000) (lf 837756400565698590) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1108004270019068102) (lf 8043744298613848326220) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 1646737) (lf 3457357) (lf 7010429358823966933006) (lf 1646737)) (node (lf 125905692565667) (lf 1035945568885194759) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564857) (lf 8412553061706957799468) (lf 1564857) (lf 1564857)) (node (lf 107598678076771388835266596) (lf 8486484176279750525014) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731791) (lf 3473789) (lf 7231916391796985692180) (lf 2214731791)) (node (lf 33538393350181) (lf 981879282806915100) (lf 33538393350181) (lf 33538393350181)) (node (lf 598087) (lf 918829989951537198) (lf 598087) (lf 598087)) (node (lf 8389501005) (lf 1022431474152505358) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 963857187447488519) (lf 6493992592248802672672) (lf 1253401)) (node (lf 797232803100295312) (lf 1035945568885194780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5302181903) (lf 981883683135504436) (lf 5302181903) (lf 5302181903)) (node (lf 2023543) (lf 1022431475360464928) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3211559) (lf 6936651388628737638412) (lf 1204359)) (node (lf 88521357615247) (lf 102263507877946) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178115550791936065562) (lf 927828393113272350) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107586587) (lf 112158642667596) (lf 6107586587) (lf 6107586587))) (node (node (lf 13624254603) (lf 3178841) (lf 7010456380421731205134) (lf 13624254603)) (node (lf 11342766243) (lf 1035947767908483079) (lf 11342766243) (lf 11342766243)) (node (lf 4765294659) (lf 963864884029325356) (lf 4765294659) (lf 4765294659)) (node (lf 7584145509) (lf 1026940570130219098) (lf 7584145509) (lf 7584145509))) (node (node (lf 11879587985) (lf 95666437472284) (lf 7969930269934786052116) (lf 11879587985)) (node (lf 130304007577741) (lf 95665833492508) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107537483) (lf 8412679163596036030510) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 1022425976996937748) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393365) (lf 86870345089054) (lf 7674674284960909033504) (lf 12416393365)) (node (lf 1482805) (lf 8322416668) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 918836586081779770) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007707) (lf 846767996055027750) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3424565) (lf 7674566187574735667212) (lf 1220741)) (node (lf 18144022470681) (lf 963883575726948359) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 981871587702292510) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107553823) (lf 981897976786665550) (lf 6107553823) (lf 6107553823))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 7010609502809062080526) (lf 81000834017446539126980612)) (node (lf 3825606697) (lf 126452763689062) (lf 3825606697) (lf 3825606697)) (node (lf 97926681079912863791333380) (lf 8486529189186280128556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 126452293927014) (lf 892971) (lf 892971))) (node (node (lf 12013756563) (lf 126450682527749) (lf 7969714098252183502870) (lf 12013756563)) (node (lf 91277957880799342247591950) (lf 963872580610506780) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388921869) (lf 95665834033198) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 124809334931478) (lf 811091) (lf 811091))) (node (node (lf 102815008776339) (lf 94566926385196) (lf 6936768495413189017636) (lf 102815008776339)) (node (lf 134702859493557) (lf 6641611579735509680158) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107603027) (lf 8043744288718243676218) (lf 6107603027) (lf 6107603027)) (node (lf 3416479) (lf 1022420481854636088) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3350935) (lf 990893082486964236) (lf 335889)) (node (lf 3422855203) (lf 117656670355540) (lf 3422855203) (lf 3422855203)) (node (lf 1432213954964701230) (lf 7895990184446622285868) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1777873) (lf 117656066375764) (lf 1777873) (lf 1777873))) (node (node (lf 81605370723245044590043142) (lf 3391859) (lf 7969687075554907602964) (lf 81605370723245044590043142)) (node (lf 3959808043) (lf 918821190502694940) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821735768159698950) (lf 810743598894448686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958091) (lf 1022425976460066828) (lf 1958091) (lf 1958091))) (node (node (lf 98966046916740) (lf 783713199668314119) (lf 990882088310046746) (lf 98966046916740)) (node (lf 8781505959233624260750) (lf 963883575726948380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 8486430114392524308532) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1022431474957811738) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 95666438012974) (lf 990895284463042616) (lf 33537051025429)) (node (lf 16577405095) (lf 7896017198347805163550) (lf 16577405095) (lf 16577405095)) (node (lf 102762974708232082422267924) (lf 1035930177198932026) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211535) (lf 1022424880303865918) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3522845) (lf 5682263784414951669772) (lf 548871)) (node (lf 4228128799) (lf 963872583899070522) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 8412634118803669221406) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 963882478765523020) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 7379454317793767374980) (lf 3178833) (lf 5682272792713718054926) (lf 7379454317793767374980)) (node (lf 125906229469349) (lf 117655261069319) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685090993) (lf 837764097147093036) (lf 12685090993) (lf 12685090993)) (node (lf 1099008066820260004) (lf 8486529212276024311894) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3288473613) (lf 3383707) (lf 7969822183543728963604) (lf 3288473613)) (node (lf 90673421238059478307651620) (lf 94566321848348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 8412643134799017001006) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 1022401787740766228) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 981871586225405959) (lf 7674584212968361459744) (lf 5972893719)) (node (lf 3557187603) (lf 1026940568519524380) (lf 3557187603) (lf 3557187603)) (node (lf 114912858267791) (lf 1026919679543509044) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 138003474546720) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335435) (lf 3326247) (lf 5903651734897633214476) (lf 1335435)) (node (lf 105014166282383) (lf 963882479369502796) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399583387) (lf 1035914782559600670) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 1035941170838667342) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 11476885643) (lf 3359067) (lf 6789122473134578204686) (lf 11476885643)) (node (lf 127005338427555) (lf 119855693922394) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161584323) (lf 94566456393772) (lf 14161584323) (lf 14161584323)) (node (lf 925799) (lf 1035947769519194202) (lf 925799) (lf 925799))) (node (node (lf 1204243) (lf 98965106622492) (lf 6936669408524805292054) (lf 1204243)) (node (lf 8707709976289488486564) (lf 927840484519739420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521091) (lf 963865986225324078) (lf 6107521091) (lf 6107521091)) (node (lf 16040714415) (lf 124809334915092) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139161) (lf 86870345105438) (lf 7674692299359418548256) (lf 14564139161)) (node (lf 33538930286613) (lf 6641602572536254922782) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226540220432) (lf 8043708259921224646714) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1711436586065756268) (lf 124809335062566) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 188423) (lf 3227961) (lf 7231862344203410636812) (lf 188423)) (node (lf 1297054836638056472) (lf 1026933973664432206) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 68723570745373) (lf 1026907583976079390) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523538463) (lf 1026933973060452430) (lf 8523538463) (lf 8523538463))) (node (node (lf 774698310208405636) (lf 3424615) (lf 5903633724897170210836) (lf 774698310208405636)) (node (lf 11879653543) (lf 8926494832) (lf 11879653543) (lf 11879653543)) (node (lf 125907840344261) (lf 1035922479812231212) (lf 125907840344261) (lf 125907840344261)) (node (lf 811083) (lf 1022398488668962828) (lf 811083) (lf 811083))) (node (node (lf 29139004465171) (lf 8926396444) (lf 7010609507207108591638) (lf 29139004465171)) (node (lf 97318524477583) (lf 102262098051100) (lf 97318524477583) (lf 97318524477583)) (node (lf 12248998395249496195084) (lf 7896044232040197341236) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023669) (lf 1022407285701640218) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 810743599364210734) (lf 6936768496512700645414) (lf 120409073901723)) (node (lf 103915996881045) (lf 783713202218582046) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586627) (lf 963872583160873018) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 124809335210040) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3227973) (lf 990895281510252556) (lf 598057)) (node (lf 11476983971) (lf 126450682986501) (lf 11476983971) (lf 11476983971)) (node (lf 1564847) (lf 783720901484331052) (lf 1564847) (lf 1564847)) (node (lf 120960776274080) (lf 119854284357716) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 113811198713999) (lf 3252619) (lf 6789122476433113088020) (lf 113811198713999)) (node (lf 11745468587) (lf 981871586225405980) (lf 11745468587) (lf 11745468587)) (node (lf 118211393151171) (lf 8043618181331607306286) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056395) (lf 138003474382860) (lf 2056395) (lf 2056395))) (node (node (lf 84023517438318590189256710) (lf 837756396002066439) (lf 6936804518712649908250) (lf 84023517438318590189256710)) (node (lf 62125695672337) (lf 113257214492700) (lf 62125695672337) (lf 62125695672337)) (node (lf 8117504253868195217548) (lf 981883680853753908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 138003474497562) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477261) (lf 918833288956182580) (lf 990899682778054716) (lf 33537319477261)) (node (lf 12819161239) (lf 810734801861902366) (lf 12819161239) (lf 12819161239)) (node (lf 5973401671) (lf 102263038115898) (lf 5973401671) (lf 5973401671)) (node (lf 3326223) (lf 1022425980218163268) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 6936642381429482881036) (lf 548883)) (node (lf 34636696870927) (lf 1035930175722176517) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064422427) (lf 918821193858514974) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385289) (lf 981896877275037772) (lf 5973385289) (lf 5973385289))) (node (node (lf 2885787659) (lf 3293521) (lf 6936651389728249266190) (lf 2885787659)) (node (lf 8412526037914533249156) (lf 117656200593413) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548465) (lf 918828890305691692) (lf 1548465) (lf 1548465)) (node (lf 1892455) (lf 1035945569556414550) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3539327) (lf 7969840197942238478356) (lf 5436219409)) (node (lf 90673421238059478307602444) (lf 918829986595848220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399367) (lf 963865983540953134) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 792714904921833492) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 1035914782559158277) (lf 6936768493214165762080) (lf 3825475609)) (node (lf 12550840499) (lf 119855223881756) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656582) (lf 98964503134260) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023655) (lf 846766896543399972) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 3457325) (lf 7010456379322219577356) (lf 1597603)) (node (lf 105014031999119) (lf 1035940071326973957) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224218816401005428890) (lf 8043744273325080887326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 8043744299713359953998) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 15944059559947) (lf 3490139) (lf 7674566188674247294990) (lf 15944059559947)) (node (lf 1384489) (lf 1035953267547095140) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 963864885774172204) (lf 1613893) (lf 1613893)) (node (lf 827465) (lf 1035953266137808996) (lf 827465) (lf 827465))) (node (node (lf 1812127763) (lf 113254932381703) (lf 6125039690877872898070) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 1026919677798285340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 981880384734838830) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 1022407285433204758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50029859676187) (lf 810742499852582956) (lf 7674701306558673305632) (lf 50029859676187)) (node (lf 93091568025198314593337364) (lf 774706002963824670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858316945) (lf 927843786141843514) (lf 114912858316945) (lf 114912858316945)) (node (lf 1711436585663037500) (lf 1130506872374657072) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1237127) (lf 3391803) (lf 7010555458514021908492) (lf 1237127)) (node (lf 10805829785) (lf 113257214492677) (lf 10805829785) (lf 10805829785)) (node (lf 12685058221) (lf 1035914784036143134) (lf 12685058221) (lf 12685058221)) (node (lf 1576329144852660254) (lf 1035941172449427534) (lf 1576329144852660254) (lf 1576329144852660254))) (node (node (lf 1171471) (lf 3457387) (lf 7969669061156398088212) (lf 1171471)) (node (lf 12416589993) (lf 8456634375) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878448541828) (lf 94566456721452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 109412288176133264657432618) (lf 1022407284762116108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 46732801187861) (lf 8926511132) (lf 990910675344359446) (lf 46732801187861)) (node (lf 105015105872015) (lf 112155823800348) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124497688531337228) (lf 837768495059386420) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007219) (lf 1022418280818081818) (lf 2007219) (lf 2007219))) (node (node (lf 981871590588432522) (lf 95666437783598) (lf 7010609521500759752752) (lf 981871590588432522)) (node (lf 9002839869819446395028) (lf 8486285987109820284958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 981886980865081402) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 1022424880169648188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3162439) (lf 7969876222341210996748) (lf 1384583)) (node (lf 55528894275619) (lf 8456404997) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325087) (lf 7896017206044386557996) (lf 12819325087) (lf 12819325087)) (node (lf 811043) (lf 125351842578516) (lf 811043) (lf 811043))) (node (node (lf 113811198828687) (lf 3449251) (lf 7969714097152671875092) (lf 113811198828687)) (node (lf 11745452195) (lf 86869740339228) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 837765196524503086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1130488178395004942) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 927828389891653637) (lf 7969840201240773361690) (lf 118207768879251)) (node (lf 11216124826914795094032) (lf 119852807913500) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707854109071898083468) (lf 98964502904884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566565) (lf 1022418281220735008) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020865789331144716) (lf 981883683739484212) (lf 7674737355146901635140) (lf 10478020865789331144716)) (node (lf 1107989974287270054) (lf 7600896314765679738910) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5839052823) (lf 927853680941187148) (lf 5839052823) (lf 5839052823)) (node (lf 3277077) (lf 1022431477910601798) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 7969660049559096819724) (lf 1204357)) (node (lf 2080563215) (lf 102262098051077) (lf 2080563215) (lf 2080563215)) (node (lf 32439015923739) (lf 8412643126002923978782) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 1026932873548824652) (lf 14564384921) (lf 14564384921))) (node (node (lf 80396297311661228071944203) (lf 3473749) (lf 7969669057857863204878) (lf 80396297311661228071944203)) (node (lf 10846892702916925472774) (lf 1026940570734198874) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1515681) (lf 8412643133699505373228) (lf 1515681) (lf 1515681)) (node (lf 1108016365720846534) (lf 117656200806486) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14026940559) (lf 86863432089605) (lf 7969849205141493235732) (lf 14026940559)) (node (lf 103915460059277) (lf 981880382318559260) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564335817) (lf 95665028497454) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 1022420479438716948) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780631) (lf 86870344990750) (lf 7969786161343779700768) (lf 10805780631)) (node (lf 1466531) (lf 125352782102556) (lf 1466531) (lf 1466531)) (node (lf 1071971074416623758) (lf 7896125300132025040954) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 729145) (lf 1022431475628900388) (lf 729145) (lf 729145)))) (node (node (node (lf 172037) (lf 3211569) (lf 6493974566855176880140) (lf 172037)) (node (lf 855771900802187406) (lf 112159112544332) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 33539064504349) (lf 963857189998084126) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107619407) (lf 963883578277150798) (lf 6107619407) (lf 6107619407))) (node (node (lf 42334217707533) (lf 3277151) (lf 6936768483318561112078) (lf 42334217707533)) (node (lf 335911) (lf 125353252077668) (lf 335911) (lf 335911)) (node (lf 46734412161093) (lf 8486484153190006341676) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160192310947151912) (lf 125352782200932) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 14161191059) (lf 117656670355484) (lf 7010483406417541988374) (lf 14161191059)) (node (lf 26941189316623) (lf 98964502642716) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 1026916381008625710) (lf 13893197963) (lf 13893197963)) (node (lf 974947) (lf 1022424877619511318) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 963864887183458348) (lf 7969930276531855818784) (lf 50031738724379)) (node (lf 103915996995733) (lf 8486276979910565527582) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432081) (lf 1026922976333430842) (lf 14027432081) (lf 14027432081)) (node (lf 3227907) (lf 120958091026480) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204807) (lf 3522875) (lf 990888684440387596) (lf 204807)) (node (lf 1319057) (lf 113258624155726) (lf 1319057) (lf 1319057)) (node (lf 69823216705583) (lf 86869875327006) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832836769) (lf 981902372551442516) (lf 14832836769) (lf 14832836769))) (node (node (lf 43432789794827) (lf 3457393) (lf 6789095454835348815892) (lf 43432789794827)) (node (lf 3020251171) (lf 774706000279355420) (lf 3020251171) (lf 3020251171)) (node (lf 98530627489893313900199942) (lf 8043591159733843034158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 846753702403866636) (lf 1941707) (lf 1941707))) (node (node (lf 99516071190675) (lf 774706000279355399) (lf 7010483408616565243930) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 112157702848540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 918833287546896436) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 1022421579353014298) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 981880385204600878) (lf 7969840213335401267248) (lf 18143888236565)) (node (lf 12416606359) (lf 6862999530218191224862) (lf 12416606359) (lf 12416606359)) (node (lf 64327403610181) (lf 1026922977138868282) (lf 64327403610181) (lf 64327403610181)) (node (lf 3244301) (lf 972880880249536572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3293511) (lf 5682263785514463297550) (lf 1384581)) (node (lf 88253503491431971867082756) (lf 981902375571374166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341473) (lf 810742499382820908) (lf 12819341473) (lf 12819341473)) (node (lf 1859747) (lf 8322416724) (lf 1859747) (lf 1859747))) (node (node (lf 7600842271574581174406) (lf 3375485) (lf 990882087907393556) (lf 7600842271574581174406)) (node (lf 12550758539) (lf 918828887084204060) (lf 12550758539) (lf 12550758539)) (node (lf 1646665) (lf 7896125293534955274286) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 1022413881966198798) (lf 7584194605) (lf 7584194605))) (node (node (lf 118208171532435) (lf 86870344761374) (lf 990900780007997466) (lf 118208171532435)) (node (lf 11879702697) (lf 8322187292) (lf 11879702697) (lf 11879702697)) (node (lf 44535523106831) (lf 963869284625989684) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564533) (lf 1130507970812559392) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454287) (lf 98964972994612) (lf 990910678565584966) (lf 18144022454287)) (node (lf 1107989973884518550) (lf 8412553054010376405022) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415303) (lf 1035940071327039564) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 1022435876628267088) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3277083) (lf 7010402336126691033100) (lf 90119)) (node (lf 2214846487) (lf 927843786745823290) (lf 2214846487) (lf 2214846487)) (node (lf 1515701) (lf 7600977379558972555294) (lf 1515701) (lf 1515701)) (node (lf 972895731106496662) (lf 8412679180088710447180) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1384601) (lf 3490125) (lf 7305577264003856629774) (lf 1384601)) (node (lf 125906229436579) (lf 1035945571099918422) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819243169) (lf 8486340038001930223660) (lf 12819243169) (lf 12819243169)) (node (lf 134706081079461) (lf 981902374027870294) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 3288473615) (lf 3506557) (lf 7969786154746709934100) (lf 3288473615)) (node (lf 26941055082509) (lf 1026915279751708700) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 927837186387722286) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 1022435872199081998) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 963857190736281630) (lf 6789140497428692369440) (lf 1677910037)) (node (lf 1466419) (lf 117655261069340) (lf 1466419) (lf 1466419)) (node (lf 100949364581849158054887438) (lf 981883683269722164) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1040503) (lf 972865487086747680) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335431) (lf 3227943) (lf 7010438364923710062604) (lf 1335431)) (node (lf 105014166282395) (lf 102263507894330) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124557991190806554) (lf 963857187447930910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107521051) (lf 112158642765900) (lf 6107521051) (lf 6107521051))) (node (node (lf 10403045515) (lf 3211609) (lf 990876589946519566) (lf 10403045515)) (node (lf 11745435815) (lf 119855693824090) (lf 11745435815) (lf 11745435815)) (node (lf 5033730115) (lf 981879282807242796) (lf 5033730115) (lf 5033730115)) (node (lf 843877) (lf 1026940570264436826) (lf 843877) (lf 843877))) (node (node (lf 14027071633) (lf 95666571690012) (lf 990906277163565076) (lf 14027071633)) (node (lf 103915460010125) (lf 95665967710236) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214723) (lf 8486466139891008454702) (lf 5302214723) (lf 5302214723)) (node (lf 7449731119) (lf 1022431474555158548) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877013) (lf 86869740339207) (lf 7969822190140798730272) (lf 14563877013)) (node (lf 31339638579237) (lf 8456634396) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418129) (lf 918836587021303866) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007675) (lf 1022424878693253158) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3522869) (lf 7969714092754625363980) (lf 1351813)) (node (lf 18144022470673) (lf 963883579015348302) (lf 18144022470673) (lf 18144022470673)) (node (lf 33538661785629) (lf 981871588507598878) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523571231) (lf 981897976920883278) (lf 8523571231) (lf 8523571231))) (node (node (lf 81000834017453136398098436) (lf 3424613) (lf 7674701296663068655630) (lf 81000834017453136398098436)) (node (lf 401449) (lf 126452293746693) (lf 401449) (lf 401449)) (node (lf 97926681115941660810297348) (lf 1026915280557473836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909411) (lf 8456732784) (lf 909411) (lf 909411))) (node (node (lf 14161240211) (lf 126452763508764) (lf 990879889018322966) (lf 14161240211)) (node (lf 91277957943850287122169870) (lf 981886979388424220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 95665968250926) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 138003474464790) (lf 811059) (lf 811059))) (node (node (lf 120407194820755) (lf 94565516541959) (lf 990893084097576996) (lf 120407194820755)) (node (lf 101716973625493) (lf 6862972508620426952734) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933443) (lf 8412679170193105797178) (lf 5704933443) (lf 5704933443)) (node (lf 3449251) (lf 1022424879901212728) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598033) (lf 3547567) (lf 7010609501709550452748) (lf 598033)) (node (lf 3422904355) (lf 117656804573268) (lf 3422904355) (lf 3422904355)) (node (lf 1564859) (lf 8412499018511429255212) (lf 1564859) (lf 1564859)) (node (lf 14564335777) (lf 117656200593492) (lf 14564335777) (lf 14564335777))) (node (node (lf 96216999387275) (lf 3424627) (lf 990876590349172756) (lf 96216999387275)) (node (lf 3959775267) (lf 927828389891653660) (lf 3959775267) (lf 3959775267)) (node (lf 118211393167559) (lf 7600896323561772761134) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958059) (lf 1022431474018287628) (lf 1958059) (lf 1958059))) (node (node (lf 98966248267908) (lf 783713205641134110) (lf 990883187821690906) (lf 98966248267908)) (node (lf 1450033) (lf 981897974504865820) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 927840486801653812) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 1130517866014703642) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 95666438111278) (lf 7674701321951836094524) (lf 33537051025421)) (node (lf 16577405079) (lf 8043591150937750011934) (lf 16577405079) (lf 16577405079)) (node (lf 12544308434414017740820) (lf 1035930177333149754) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 972881979761164350) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 5903624713299868942348) (lf 155659)) (node (lf 17044242358287) (lf 981886982274367546) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638710399027) (lf 8486421095098641645598) (lf 34638710399027) (lf 34638710399027)) (node (lf 1108003719927611542) (lf 963882478899740748) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1138699) (lf 3211601) (lf 5903633721598635327502) (lf 1138699)) (node (lf 125906229502117) (lf 117656804786262) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685090977) (lf 918828887621337132) (lf 12685090977) (lf 12685090977)) (node (lf 1062975421309026468) (lf 1026938370301657174) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5435957261) (lf 3408255) (lf 990893083023835156) (lf 5435957261)) (node (lf 90673421184014633310388236) (lf 94566456066076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 663625) (lf 927837188266770478) (lf 663625) (lf 663625)) (node (lf 15906480301) (lf 1022405086275698708) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 981871589245796382) (lf 990882088712699936) (lf 2214797333)) (node (lf 3959840803) (lf 1035947767908483100) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967695) (lf 1035926877858742324) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800663) (lf 1022408385884373028) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597579) (lf 3309867) (lf 6493947545257412608012) (lf 1597579)) (node (lf 87421577519247) (lf 981896877879017548) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029098) (lf 86868935475230) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020867820241098) (lf 113257214541902) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 13624369291) (lf 3391835) (lf 6936696425724523053070) (lf 13624369291)) (node (lf 15503515811) (lf 119855693938778) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 8043744281021662281772) (lf 13624729795) (lf 13624729795)) (node (lf 843849) (lf 119855089844314) (lf 843849) (lf 843849))) (node (node (lf 1543675923) (lf 102263507337244) (lf 7010456384819777716246) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 98961684070428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 8486484154289517969454) (lf 6107521035) (lf 6107521035)) (node (lf 131407076245678) (lf 138003474448404) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7969822190145161576596) (lf 86869874556935) (lf 7969840204539308245024) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 6862963501421172195358) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226540187664) (lf 8412643141396086767674) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 14020088513050675347516) (lf 1022418282294476848) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 319495) (lf 3277113) (lf 990882087370522636) (lf 319495)) (node (lf 1297054836638056464) (lf 1035941170838618117) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12685107381) (lf 1026907584781385758) (lf 12685107381) (lf 12685107381)) (node (lf 8523472927) (lf 1026933973194670158) (lf 8523472927) (lf 8523472927))) (node (node (lf 918813498284261508) (lf 3457383) (lf 6936651393026784149524) (lf 918813498284261508)) (node (lf 12416524455) (lf 9060712560) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 1035922480751755308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811051) (lf 1022399588180606988) (lf 811051) (lf 811051))) (node (node (lf 29139004497941) (lf 7516422151) (lf 990895282181341206) (lf 29139004497941)) (node (lf 105015240155279) (lf 102262903357468) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 8043618184630142189620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056437) (lf 1022408385213284378) (lf 2056437) (lf 2056437))) (node (node (lf 120409073868947) (lf 837765197128482862) (lf 990895283255083046) (lf 120409073868947)) (node (lf 6936804533563976614036) (lf 7895990176750040891422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586579) (lf 963872583295090746) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 855787289937690684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3260741) (lf 7231979437793722482700) (lf 79791760605869320014184452)) (node (lf 8338730055520019054755) (lf 126452763508820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564831) (lf 783720901618548780) (lf 1564831) (lf 1564831)) (node (lf 827491) (lf 119855089664084) (lf 827491) (lf 827491))) (node (node (lf 96217938911371) (lf 3375481) (lf 6936696429023057936404) (lf 96217938911371)) (node (lf 11611234467) (lf 1026907583170199580) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 8412553062806469427246) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056363) (lf 1022398488803180558) (lf 2056363) (lf 2056363))) (node (node (lf 10256777027746147745798) (lf 837756401169678366) (lf 7010591495007622332442) (lf 10256777027746147745798)) (node (lf 11215841098488869093392) (lf 113258019799068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707800064226900869260) (lf 1026919677798547508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1024117) (lf 1022407286104293408) (lf 1024117) (lf 1024117))) (node (node (lf 33537050976269) (lf 927840488210939956) (lf 990900782289698876) (lf 33537050976269)) (node (lf 16577454231) (lf 810734802667208734) (lf 16577454231) (lf 16577454231)) (node (lf 7986683991) (lf 927853679062138956) (lf 7986683991) (lf 7986683991)) (node (lf 3178773) (lf 1022431477776384068) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 7010429357724455305228) (lf 548899)) (node (lf 2080595983) (lf 1035930177802911802) (lf 2080595983) (lf 2080595983)) (node (lf 34638576115755) (lf 927828390294700062) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 981896877409255500) (lf 5973385241) (lf 5973385241))) (node (node (lf 5033271307) (lf 3342673) (lf 7010438366023221690382) (lf 5033271307)) (node (lf 8412526040113556504708) (lf 117656670683222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548449) (lf 918828890439909420) (lf 1548449) (lf 1548449)) (node (lf 6912794663) (lf 1035945570361720918) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956877) (lf 95666437472263) (lf 990895282047123476) (lf 9731956877)) (node (lf 97318390292621) (lf 927837185984806940) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 981880382318870574) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1022413882368851988) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 1035914784640122910) (lf 7010555469509138186272) (lf 5972959257)) (node (lf 12148170915) (lf 1035953265466703900) (lf 12148170915) (lf 12148170915)) (node (lf 936862535504150670) (lf 98964503232564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023639) (lf 1022420480512458788) (lf 2023639) (lf 2023639)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 7674539165976971395084) (lf 7158066364012550996100)) (node (lf 7010483411371519295630) (lf 1035940073407561804) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227823600260169882) (lf 8412679154799943008286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 8412679181188222074958) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 42333143932939) (lf 3539291) (lf 7969714093854136991758) (lf 42333143932939)) (node (lf 2751782949) (lf 1035953267681312868) (lf 2751782949) (lf 2751782949)) (node (lf 46734412128323) (lf 963864886579478572) (lf 46734412128323) (lf 46734412128323)) (node (lf 827433) (lf 1035953266943115364) (lf 827433) (lf 827433))) (node (node (lf 10134659219) (lf 113258757996572) (lf 6493974572352735019030) (lf 10134659219)) (node (lf 1433647) (lf 1035926877187244060) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 8486529190285791756334) (lf 13758980235) (lf 13758980235)) (node (lf 974965) (lf 1022408384944848918) (lf 974965) (lf 974965))) (node (node (lf 50029725442067) (lf 918828890909671468) (lf 990896382364074016) (lf 50029725442067)) (node (lf 93091568025196665124454420) (lf 7895981169550786134046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448521) (lf 927843786276061242) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529086) (lf 882802290632196144) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3440955) (lf 7231916387398939181068) (lf 1368199)) (node (lf 10805829785) (lf 113258624057422) (lf 10805829785) (lf 10805829785)) (node (lf 103916332548268) (lf 1035914784170360862) (lf 103916332548268) (lf 103916332548268)) (node (lf 1576329144584224798) (lf 113258020077646) (lf 1576329144584224798) (lf 1576329144584224798))) (node (node (lf 25839664226315) (lf 3285391) (lf 990874391325884436) (lf 25839664226315)) (node (lf 828759099802173604) (lf 9060728944) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026932878649892996) (lf 6862999539014284247086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958125) (lf 1022408384273760268) (lf 1958125) (lf 1958125))) (node (node (lf 83417800140907063963435012) (lf 8455946247) (lf 6493974574551758274586) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 963882476215304220) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 837768495193604148) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 846761398985261082) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952621714) (lf 963865986695086126) (lf 7231970450385677025328) (lf 981886983952621714)) (node (lf 9002857884217955877012) (lf 783713204097630238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569923) (lf 981886981670387770) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 891816086956720188) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3211591) (lf 990899679556829196) (lf 1646727)) (node (lf 29140078370853) (lf 8926511188) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911243935) (lf 8043591158634331406380) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876195) (lf 125352782102612) (lf 1876195) (lf 1876195))) (node (node (lf 6420178585566483398790) (lf 3506553) (lf 990879888884105236) (lf 6420178585566483398790)) (node (lf 12550791339) (lf 86869874556956) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 837765196658720814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 1022405085873045518) (lf 7584194661) (lf 7584194661))) (node (node (lf 10671562903) (lf 927828393583034398) (lf 990895282449776666) (lf 10671562903)) (node (lf 11216124826914660876304) (lf 125351037141020) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1695823) (lf 8043744285419708792884) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 846764697520144416) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478020867438799912972) (lf 1035926877187244037) (lf 7969930296323065118788) (lf 10478020867438799912972)) (node (lf 1107989974287270038) (lf 837756397747126302) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511405016791359471638) (lf 927853681880711244) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293461) (lf 1022435875957178438) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 990873291277369356) (lf 1335429)) (node (lf 4228112407) (lf 102263507779642) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665770) (lf 8486430102297896402974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311374549144) (lf 1035940071998275660) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 9597722763) (lf 3490133) (lf 990874390923231246) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 1026940570868416602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1450145) (lf 927836088755142700) (lf 1450145) (lf 1450145)) (node (lf 1108016365720846502) (lf 117656200904790) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715085) (lf 86863432089607) (lf 990896381558767636) (lf 10805715085)) (node (lf 103915728511141) (lf 1026916379263352860) (lf 103915728511141) (lf 103915728511141)) (node (lf 972891882211819716) (lf 95665833803822) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927759) (lf 1130506870495608852) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 86868935032839) (lf 990888685782564896) (lf 12416393367)) (node (lf 1466515) (lf 126451354222620) (lf 1466515) (lf 1466515)) (node (lf 1071970524325265550) (lf 8043699252721969889338) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1693418338862694456) (lf 1022435873675477028) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 303109) (lf 3244337) (lf 6789122472035066576908) (lf 303109)) (node (lf 855771900802154638) (lf 113258623828046) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860085) (lf 963857190132301854) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523571287) (lf 963883578411368526) (lf 8523571287) (lf 8523571287))) (node (node (lf 42334217805837) (lf 3318163) (lf 7010555459613533536270) (lf 42334217805837)) (node (lf 3288670245) (lf 125353386295396) (lf 3288670245) (lf 3288670245)) (node (lf 55530505183301) (lf 981879284283686956) (lf 55530505183301) (lf 55530505183301)) (node (lf 909421) (lf 125352782299236) (lf 909421) (lf 909421))) (node (node (lf 10403111059) (lf 117653515763719) (lf 7231844335302459260950) (lf 10403111059)) (node (lf 34637904994319) (lf 918836583665713180) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504387) (lf 1035923579323858990) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 1022425977131155478) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 981879285692973100) (lf 990906277968871456) (lf 50031738740763)) (node (lf 99517816152213) (lf 774706004842872862) (lf 99517816152213) (lf 99517816152213)) (node (lf 941365585509941392) (lf 1035930175722389562) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260675) (lf 124809335144496) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204805) (lf 3162431) (lf 6936804511016068513804) (lf 204805)) (node (lf 1335331) (lf 113258624172110) (lf 1335331) (lf 1335331)) (node (lf 69823216705567) (lf 6641611587432091074604) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810641) (lf 1026938369496236116) (lf 1810641) (lf 1810641))) (node (node (lf 43433863667727) (lf 3482023) (lf 6936669407425293664276) (lf 43433863667727)) (node (lf 3959791659) (lf 783713199668314140) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 8486313017503677579310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 1022420478901846028) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 774706006386376734) (lf 7674566195271317061658) (lf 810731505810817156)) (node (lf 8781442908838841073806) (lf 112158508154908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 918833288486420532) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 1130507970409906202) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 1026916381478387758) (lf 990895283926171696) (lf 18143888236557)) (node (lf 12819308711) (lf 7527082316872943042590) (lf 12819308711) (lf 12819308711)) (node (lf 48933972254741) (lf 1026922977944174650) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 120958896332860) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3342663) (lf 5903624714399380570126) (lf 1646725)) (node (lf 88255274378863047984037892) (lf 1026938371710943318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564861) (lf 7600896322462261133356) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 8456634452) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 6789194534027151147028) (lf 7600842271574514024582)) (node (lf 6862972516324592599178) (lf 927836086473162780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528773) (lf 8412634127599762243630) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 1022418280012775438) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 86867055984647) (lf 7969930273233320935450) (lf 14429642899)) (node (lf 11879702673) (lf 8456405020) (lf 11879702673) (lf 11879702673)) (node (lf 7449747535) (lf 963869284760207412) (lf 7449747535) (lf 7449747535)) (node (lf 7852433461) (lf 1022424878290599968) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636831121435) (lf 98964502642693) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515577) (lf 8486340030305348829214) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 112157702914124) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 124809335406672) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p37282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7637582fd05f61dac9adc5d30baa00da058c6eb0dd202c49614589823a162c9ac44af8b1212bc27b5359815603e29abd3570c92193c61e535798464d563268e3ca6a71c0c13d830ca6a30e6c23a92d2a69f1e943d18eb2a69b0164303534b8cfa1bac14a832ea6931e343c78e96a68f1c9438e8d40a68b46e4341918ea68741cc88f81e9236d4d0628b851b09654cfe0ee81e920754cde98d8031027e0acc1fe402780ea009c14a485d90ba219c99b47cb8f421f2a99ec45d0e4a46ce3d091b2a6771dd437f87af8f421eba41ac8df10694ce60f18f48a513455c87581e320791ec63d087b0a4330b9490c51b38f5e242e944890a9117237c4455041808a010c0249119236607a4837503390a641040f1915a90a707740f490328f971f2c4295337922a4b3a99ac1e912a14cce85683af20fd4936926874aa6434c84037533186920d3c21b532f80de4c8406348c991be2322996c5af04a2224c46b88148fa323b43e8806ea657225c1258865102d4c462d7931100dd231e46388f512054ca60cf808c86970d2c1595327914a1fee47c87faa62f06a498b48e5920223943a5532584964c6698c87fea647229c3f8c8fb0fe14c863ed87cea63f204c129531d825e05b298dc05500ae0ff2473c8f511ce1d2a3f1c8f90fc54c664768812a6174c649858e88a63318fc3248e448fb723ec3ed5317824a023298ac12701194c4e44c85e28fa701bc3e988a8a6231f444768890903b23b440e530f957a2afc046530d823a02320ecc1ad0119075e0ec802b03ad4c2e3218e3ca6130b7c2218422a60f174425884f4a60b0ff41fa813f033e060a981c85d10ce22da451c8f511454c06094808ca49f1e9c0de924ea5ff219c42e52fd86f60d82467c8df119d242e48588530f6f1e8c3db8741083d4bee92088fca53b19c494e52f9823603e297bc6e90eca18d297ac2f725814bce05f84c10aa54bc688f81eb236d4a661cd9298a40b14c42b552038f56480c21a920507420e8c96452ef902a4bb63e9806ea4071eac37882fb05fa480a46ac813109b23b44264851917e214236ac8d50da94b163d5876907420e8c962863691ff175c01b47c58f8a23fa975c5a30e694ba61cd92a88f971f2c47e87aea5cf1eac17b846908654b9607a859a915b243445652e38f560bf40e88434a5c313cc93b52178f56485a96fc13f03a94b7617e81c925b711d495f52978f560e6c94b52d988d648463d59210a5af060411d52d58f2e183a953c7ab254d4b4e3cb818107f918360c086078c1a1d6c303453d8a7a14e401b47ad8f461eb4968d2a5259f1e8c3c6871d0f6d1a663388698a4cf14c493352cd8e0a1ed63bb87b4a5970b2c34648d38cf219f415948b58f96234c36a4837910e230c41b47c98f9222d2457c901115d4b262a092c4a58f02bc0e792c58a7e00da915c2f10a6f1eac1cd922a8a6714dc2998036a58719ec33e8036a583119c95fc7ab073610da95ed2b925772414442c8df11094ae637e85a30a4602fc2a852b791fe240446d52678e1e499a958c6dd0cf24ac434684e90e9a1a7295ac71725671e8c3db52b18dba14c429c84cf0d1d4abe07a82f708ee0d82956c2f706c14aae33b870d24cd4aa63cb818107ed4a9e0e6920ca54b4a2448552a38ed2183a466c8f511994a861728342a53f0b6c1b48342a53b136c34c529b8daa22cc46f88d4a5331b9c371922aa52f11d421752958df24a4e3d087aca52317443cb81810c1d4a3e32e823ea51b06c4111842308721282945c8ad2513243447e483b91be20ea943c0ff01fa00ac04081828fa7235c3e95285873e1dac0a183f6a50712a427b43d9808e0b2c1348294879f0f3c3aa83d8819b010c19180cca5031fc447d8810a4ff1744318413b827a04ec3b5406180ca018404980c0a4fb0e54217527b8f2e060a93cc39307ed49de3ca91fea4eb0b1c1649192a4e709a4149829124e31e041e9526f84d20a4a936c059095e14c427a526b859a0b2c19642ff9f0214047c2426d84da0bfa934c5130a2a15aa933c7ab05e21bca932c72924c714c4379526180ae0b3c046415f8272057a92fc2c50809497609c81a502bd496e021925982720f1c0af5257a4a6033c387832ca4ab10a40e952538086033240dc8fb1035120e2418499091e4752000c011000e000403784dd0f9a21d647c8874a4a316ec046524f884a1d2431447c784f6111c3e3524d91ce23d442b524b839a11ac91e5249826e0592912c7a924491f1e260877b017e19bc34288c70f8e20cc4419247a4361b4c2a952458e5a167a921c1c7039600da907c5d10f52483c31b853f09ed49064868852854b0e7420482a507e9095612a8177047d48fe0c08240a403480431b523d8f560bc42288432a4371c2490d523b88aa128290ac66f0efa1c0c90a52398b8a05542f152378302182291ac39507ad1a2e33b868aa4671e5c3b552318f5214d431a522f837e109a916c39b0ed548ae233842ea453132c01b52278f521744912c53b0c5d488e3d4920ea4431de438384490f5d487e3d5839b085d487648788559202215290dc0bf062548661c4841ea42f0e6c17b842ea42b09ec34252138fc623e44465211873610c2907c53b241b174431b520b8ede1c143d752098f4a06fc2115207921a242a902c6350ed210d2901c6352403175c2ec8036a3ff19e439582b10d45) (ReplayFast.packedGroup 6 0xe4c9385411887e238a9d8c4512761503e3bb87b0a81b1e2447348ed88b60b94476540b8d8a1092a04c6c50f5d501e1768360a80b1e043b5540385da1bcaa00c1bf08494ffe24e83f699271c1464953fd8dfe1c1c66353fb89821a129fcc28f07ad4fde1ca935d24f94dae3c0936a912b210444a53f5a6ba10d29f9c7930ed54fc62d993ef8a624e8e39493a2a7db1c2c9f5c7810d154fa604f8036a7cf1de43bb8d70a7cb1c9469f53d788d24f5a9bfc77926fd4f8e30985e0a7c31c1c226830ca7bf0a3c3464c938e0e324a9eec49506c14f6e17e8432a7b30b6c45a53d785ee4e829eac44b27a71de43d8434781be1c9c1a353d18faa23f2977d2ef04914f3e3e887e6a79b1bc419853cba796364c21e8de8a797112c2228d52a7934f24225844719a14f266c9844d18f14f1e04284d0a78b13bc01b53c3836610829e0c39507a54e562259394a77f0a3c9dec70d0d254eee3619292a7730e2421253b785be108a9dac72d0de54ece2e185e0a7630bc421753af872a1daa1d4c89b1172239c2f183a90f3d4eb648787c525254eae37f877525254ea605480fea74f0bc49d052b18a6a4ac29d2c907101607ca9d1c4f30b294e86227927ca73f12b4267539d88d24dca9cdc77f11cd4e664338890a72f136434e539582aa07c29c9d2a50f5d4e461358290a71f055422585e7271b1ebc9c5c89f120d4e2621f9384a70f12a427a53858f5e4bec21040e785f2039c1b053838112174491184e70c3618143039381827e49ea9bfc44b0f5d4df63bb931ca6f7130c439806ea6f31c2c266868aa6ef029c07b537590821f3a9b9c2f7085d4dc605380fea6df1b5c345536d8276058a1bac7cf10820dd29b5c28f07a14da694587aea6cf1c1c3d753658f761f929b1c16f26c31fec3e1535f814e03e29a5c13f03a54cde2d985310b290dfe1bf837d0119109e1c48426a6631784997c89f11954c763829292a62f0b9422287af26134bec2115305823a03f2958c6390c5d0e061c1838101194a7e44d88b0a51b1f3c4208376a50f1744317527385ca109a92cc11b01f9165e3728596a4af12a427c52558f721f0a927c7a7251948de01d932ea45f014c9af52198cee4d2a907c39f266d4806292924e921b4c6c98249018f52480247dc04724e523e6021925691eb1ca495848f380b2483a476c7a7245d23ae3cb923691d31eac998485383d6214a471c7a72431237e026931c8697015c1a548dd85aa4c5a46bc7a72611234638d929e9187015494348c1834a4962450c0a124a90956237825488471e9c2114157807a055a13fc03f04fd0a0601f828084fb00fc13e44c580821312261c0410985131e02084c6818b00ec06240c180760302061c03b0185031e01d80c682df01340b7416d809a05b20b9c04d02e505c6026817082d701340b5415b807a056a070c04b01c1038e02580e281cb012c072429f809e0a7a150c04f05410a76027829c8993010426442a3809e0a8a0acc03d02b1137e02884de89c3014427044dd80a21372272c05109c9138e02884e29063240441847d5921a1f52449c90d11411efe46b87be90df235c437482991ae20a240fc8d7103d1f7e46b87de8fd3235c3f4487b91ae224a43cc8d710f51ef647687bc90db23b4436482791da209a3ffc8ed0ffd1fce47687f290cf23b443c484790ce211a41cc86710712036433880c813b230c04e489f9186227a443c8c3110d202e461880a8dab237c36a48bf91be237245cc8f511e5211647a8844913723d444d486590ca2302439c86510e522ae43288d0912f2194455487f90ca225a435c86510fd0bae45f82ea908322fc420482b917e20aa410c8bf10411eee47d87ba90bf23ec43547b991f21ee2417c8f91171208e47c885e8fb323e4411474b91d61d2a3ebc8e90e951f56471874a85d720bc175409d8fb20272037c7d700dd1f3e3ea806e8f9b1f3c03747c38f9a01ba00cc7c300311efe3df80188f831f0400c47bd8f7a00623ddc7bb0031107e3d3841e884f1e9c21344218f4e1082212c7a708491ece3d087b2a4171e8490546298f4a18a2342c66f0d091f1e38487c6895f0164257535980a64d629a0c67b26814be602992f8a60f0164983527b80aa49ea066c12101994b2e33b92caa507016494152af8e5a4aba906c7a9241949fe3d4927ea4fb1eac93e526f859649ba92ec04524b9057e022815ea4b7069492d42b380ae0aca27cc05909f113ee02c84fa89ef016427b44f580b213d2149c047052518ce3d486328c631ea431844378f5610da31bc7a90c6d18be3d4862e8c6b1ea431a40d180860342067c043019d09be33e826e896719ec2594165808a05920b0c04502c103ee02980fa81ff014c07f46a38cf21a8a924c0452491060e02a818281fb014c07e40f780a603da07cc05301f1034e02180d282c701140b14167808a059a346c6770d191a4633b86908d4319e4350469f8cf21a7a34ec6790d390a4602382908533011c14c4295808e0a5214bc047052d134602484d0899f012426744d580921352269c04909a5135e02484d6885f1eac21744318f5610c2219c7ab086510d63d58434a4431e84910468f8cee1a3a349c6770d2516260298588a69f1e849a74027808e009a97bc7a925ed234e02b88d28f731ee400c535f81ee02a405586f2896313e433d84b10ed502c63b581490161)) (q (ReplayFast.packedGroup 6 0x55d67bf85df1f1155ce33b867b09a50dce19e8372925b24a4496808c924b2494493808caae3156c28c84d0aabf0114aaf556f834a059aab6c2a705ad5586ab08b2eaad7243c42a8420aad33bac0f48f2caa8f1f44aa35375a6ea0dbaab3c3d906b955960e581c72585558e1698294aac33dd47b783af1e1d557e09c80a12585557638b878725654f7e3c093de8fa71f4c30c555b8dae1b7c1b048a990f222a2aacc3d92a8a555e386868aa5b3113c96c55558342554e2ff95518a2e187aaa7c4a909a5553629d859aaa971804301876aaa9320443f88156aa8f204c128554584d20a42aa1c12124a555061cd879507ed54fe1d082fb085d54f67ab8edd03c6077c78d8f770346058aa9dc70b09961a4aa9cc70f066554de08c9376aa6b01540298240a54f4a9c591553388d654be0e692c52a5d23fe37882fb11fe18baa98c5350c7218caa97c1cd2a5210da962c769258954a637882fb05fa2402a93c79327ed4a9e9538b26aa3f06740c1550fa51618a2962c6370a824b12953c717164a1be4a8792a72a3e2c7429d87872a521da4a93552b8ba21812a94c53b164a53f4a9484390f5e23f490392b308b254bca93c6372a4e0744a958b1aaa5f249449385d10bae176458d864d15be073421b82fb05fa00daa94c53b25c654aca948b1aaa5b0a0c915552b924a249c2e89223039e4b0ca275529a5c6249449395270bae176401b82fb0a6d549e31b81cd0c9a2b7aa8fd51f0c7e2c6ca0b92a6aa4b13cca91c7930c09548615783f8a54f2c9437c950f254e2c5a98fc7d1263d4a9e59294fd124a249c3d586490c86193c58d8b1d15be174495381cd0de21ba42a092c5086e1dac22c87930f5a2c82a87c7872a1e2c7431f86432a422c6aa87cb250e2e53f437c8753252623f490392b308b21d54a878b1b2a3a2b7c3279521962e505ca8fc6ad1641543e324864d162e543c56f551da54e07343788436a75b1be49d6551b814210caa8cc1cd0861545e1578036a4cb19e49325515887214da916c7ab2459544e17884510a6d54463c0828f08aa0f42a87c1cd28ed543615983f4aa170e4c3cb83f6907b04341b780c10fb620f2a84d2b30d96107aa83c8451172239c1da85db0f3d5416367841d11c9540e3ce85e0a8af515c9595501910e232aa7fc2df083d53f63b88b18a9f71e543b554f9851e53de19683330706033a902c5b32409318e37c8c630f664a4c222877719d1318e37c8c6308721eca915c395246a0f440d2816098c71be43d99293089a1ddc9158c62a9eb0a3c386832ca9e7481c95948e190722382a78c779087e1eba9efc70d27bd4fde3d593f6a9df1ddc94954a9a952133aa76c031005605d4a2e54eb86820a72a74c3af04f9539e27c84f524da50f2a72c13f030608c43ca839d055e0fd20a0c14302821daaa71c09f022e494c067948301ee5386298872d2805537e43587eca9bb0bd4156c2ad29b71cac1ae54d983a64f5c07b54d7a9821f0aa6ac1a10bfe060aa69c5df0aeb04bc0ad456d8dae1b942b745698aea1b742b645598ad21564379532b82264cac2d554d187420bec21a54cf82ae101442887f6a99b068c0b054cb8d2e0a7aa64c2850e1a1a32a63c1131026224412585ab03f215dca4154c58d2e0a82a61c697053e138c435882ca4c7134c267870b24c553063fd87d902d60a740fc833701ed52fe01d810f0f8552f609881dd02b152ee1e38162a97321ac402459d8bbe129426145978b2e16721b9c7cf10820dcaa5bc6d70dca15c2a01c70f280552d628287d0a5471e5c0c092a325a552ce3ca872b05621a7a2abc5570ac21bca1fdc2c1007e01340c592ec87e70fec3ae83f2a963064c09785f302dd52be3538280a95b28fc3218a68a9570514050842b03b552a62d984f4a94f05143b554a58e521e5434f54a3825e0562a50c3930ed509ae1358294a93f055c00780c0a93b04e40b0549b8f2e1822a4cc55b099d525e09881e302b1525605080cea92702b40ea54918502523e15087d91031523641087f6a9171fec0b747e58122038c06187db0fc9522638686f306361a32a1fc157287e05b2a43c39f006d43ee87d87e6a90b20ac1515483813e045c07c47b7a40e49043db54818ece1d641fc48598f4e51fc36a885912261edaa3fc73d0e8e51f6959947ba43a107aa3cc0a30246033aa3bc53b0c6d51d61688294a8e70b4c1494015a5da01bc400886b02de005426e54718d7e4acaa37c13502d551b60838105233551ae04c80e2a8d3044c08490aaa1f71ffc0b545ad807a010401f90fa8b5316a403385aca8cf1e5435154658e4a0b948d9546384c20a82a30c5cb0b8639c2a2fc7710ee635d2a2ed35b0c114e3e3bc938ea8b71da430452578a26495aa2cc2ef0de5515e45c8910a8ab098413e545386420a4aa28c6ff0e0e32c2a27c7ab073648caa26c1a702cd512e1788432a89302fc0fb5447871609cc1db5445896a18442f45443823203f2a20c157287f1fc43fe543d8e521bcaa1dc0a103a950e608b80d285d70bac3e05437841e42c2a1ac155076950ce3b787b0a8630e6c2338430a85f1134a16c77726cd4fee38093faa85714942a9542982aa179aa13c1f102aa359aa12c2b107f9508e09f8182a8430b6c1a3541f85ca4822a0ec0bf03e9506e05f941982aa07d2a0bc7290f265056279869ca82705545d35271880e) (q (ReplayFast.packedGroup 6 0x131433f86832cde47148a48295027e0e948b481dd02ad59be02880610a0a01b4880803d02264bb43fa87c30ff604b4018867f0d06471414a83a52cde055a402c06100da440401e9669232a044ca5a8813010a5a2c4029148ad1759a48ca806d2202224c1295689a0a6237c85e81f929c55a1e2a184ce80db44040c891d1031e01b2b42c3e323995a0e2b291dea8f3048c2af947911f15a062ef96410aca475ab3fc061025a59f6976880102d50cd60808113292a157c8ed432b86561b7c19a4893804a04fc8b481dd03c64654829819d112559ee01e806100563ecc7da813f22d2078c8299611019e42f42a1810926f559e62ef9677acd24772b3ac11303ba063c09685df2503080494056738bbe477432c91deace317ac0b7566f83d2414cb16816aa9a7043c8ed40d98be6061c026803d00c204b40158031094a177cb3794d3074a0a5433f84c710d2217c43a87fb01b21f32b37c5f3009a0184096802b0fde1fd443a87fb25da036626e9601020215dc06c81f92c9159b62af91deacd752e4270406180c20b248e856578af61372b26d35b2935560e2ef84a52962560c26354fb80620acc1cf94faaa930c6c2ac80cea6330894a714897aa92094a402c25304a207a4b1690528d1356141ddd31904a1018603082c3238904f60f1963a80c301841f2965680db12748ca40619f6a3ecc1cf80610ed60eecb26914900d204b409e91dd2cb200c415a82950d12475c40288972c9a45240368069201a44042ef96658be2186209ec65b23bd018615e91cd07be4754b26914900d20ad409680310ea604f42ea8147220245a4108816b0ffa1fc403091dd2cca599c1d2815703ba4654b34c65d23bd599e1489557052959960d6965f8a36187a030c0692c9a4524096816b0ffa1fc40158061074a534c0ab91d703ba4654b3191de80c301a4b269149025a05ac3fd880f0ffa1f6c03282b5005600c4148829506021c3434591df00c246540ee824a80c3598c030965eacc7078cb2fd65f20a5598682991df2cbf047cb2ec565019d596eb299052acb317c40b75657857a4732b2ac025003a146498a56538a86594608f80ceac9f047c929564d857a0b24b25d1cd07c64742b24c0f92179591e2a185492c8b033c8295643840607f48a4813f22d159062ef84cf23ad50161c99404ac7f12a428984ceac7b043c2a480c2ac731e74b1c563b8126030ab1cc49d23a158de28084dca64b06240fd932502d958d64288802ac67088ca1156318122040c07141418282060ab17c3e123a90fbe1f483ef0ed558b67d98fb503f2080ca7190bcac57027c08b80ceac5308bcb0356278bea1372b12c137046a060ab11c1f90402081c8a4960722d126c631780af03a526b64d889ad0119588605088f8abe304e4af854b580a252d2b0fc01d004a02321e4c01b0046023209dc13b02c10eee1e483bb0ed5527e3ed949eac3b1594267537b80a212949bd561b840e5612b0cc7290d3d52f60c794bcac2f028c05286f286830d04070554585965512b0ac57d01c5584e107946aaba300f4ae856118452538ab07cb49166a10fc5cd560d894a1a5c26f560b84664ddab04c0910a920312b03c1a1284558165738aed0c862bdab01c11724a5224e021811f0119162e2c5858f0de512b63c585c30ee21e7c47788930bed0d4625684d486930d241a886f28b3b13f404288690b3a150c06756018be605b2affc131075e055a18ac30701890c2e18586c5062957f602795fb8f9e57e64288404abef20ac150532382b24c8c30c55f585821012af9c02f01f557c60d38160abdf0adc1308280800b21e4976800509b957b60889546a503092c9408158abd7010428492ecabd31464a4c500d879655ba429c853201a078480a55e795ee2b8c22e8adea4d749ac1a583f6abc7029c9614fc58dd6578a78ecf1d1f263f141d88f18abcb041478255e3866651d419855e18e663e12aefcf0f03263e22aeec87509bd576e3568e72abb3061c097816a9b171d643b3822d04520ff26c4c6770cf236243568d8aabaf004c13e55d587625152ae9c197031e3caaae8d2ed2b9f1fd40ac55cd822e027c07b55cb8cee19f4add8294ab93011c0218332ab8f3f140f08f54ab8b042cae1c093018151d633b867d28e957060b083d2ab7f0f4c1fb95bd833604dc0b04f1dab7a3c741d58f10ab7b0eb41d78f96ab77021c1448166ab73157c06755b785860af47c755b58a1e142c7f755b3ab6607ac0f08f0cab673c740ee8f58ab63042c0898ee6a93f1fc4a4f55af96b61a9c5ac55ad8aca1352ad1d5a31dbe07a478e55a383d6568aad5c02300e2033a789c6e10dd21654789559b8eb21d9430286e10dd216547878f851f023e24aba959aab530f1cab155a7880e558aad2c09f01f5568e0f68ecc86e71ccc1b94f138cf23c9c78b8f130e663c942bd86971ca156867bf81dd1ec1567e7c281dd1ec9567633b86791d1a1acc74a557b8cee19e4abd559b8af617b47145599844e088c1fb55978346059aacacdfd0d4e37ea993c16d264e1862ac9c13902c955eeabd95918d5a1acc5cb55638cee19f4ab1558f9f9a1e74800558d8056033aac5c58d09ed56263418f7eab0f0f64a405585831205b2ac1c86f10015606028804d1e7d55fe33b86791cc21a9c72f557d8eb21d94304557b8cee19e4abccb9f0d4e2e62abbc0eb0b35) (ReplayFast.packedGroup 6 0x134b3e4011a8d605b42bb85eb09e90036b1c9676800f0184096802b004a0074880803d00da031c8ee8511002204fc8b480d91022067400391db024e595404691d70a2a177c8ec805126f657442a181e32c89001e0088811033a031c8ee9101000e177c8eb800d00a2012c8ec90bd0a260464b0f400d80564404008813f22d2204406391dd000e177c8eb91df2cc60364288806d007a018401987cd0fb60034042811f2c82414c2a1963a801b4404096802b002204fc8b48811018e477400385df23ae477cb31806d0a22018406c803d25da1fd40ab83a50f9a1f6c3e187d90fc60674012801d00620234b2e851320a6476404980c106020a448e283af04e64744b17800d217a08a407b833729965a12006c2152c29001e40880d9002204fc8b480c723ba14440369101007a0184096802b00623ecc7da80071126078c042905323be5944b08965d0a8642f48eb804b25da1f343fa885f2c8e056a003c0111022067406c80c723ba1444036910100c204b40158025003a57440ac80510096001c00687f523b242f43ef886f0232023428991d72c7a596c261481181b2004409f9169018e4774288806d22020184096919503ba20448eb85df2ba21e74027964a902304fc8b481dd025a4a0409f916903ba144401e80611022144c8ec93cf80a24c7a408d1df027e45a40ee80332c825a042a190530126030c3ed88110b3b080412540d98022031c8ee9101006603642ef91d723be16748ca81130216476c82985192d011676080802b033a5954b2e949881b3040400880c723ba009400e948b00224f3c06c91d9002204fc8b480c723ba14440369101005614648eb84a5292e414c2ce8875297a138434b91cd07c6588aa5ec0c723ba0364a58c5ed23b1525e080810b0206525c8ca90bd0fde08a407c88750aee17b426e53cf9f663ed48ed8113021e04248ca90532c2242f206cc1010022031c8ee9101005600cc2ad80d902ea05f4b0f851509ce476c07c93ce8ab7177c8eb91df0a2658fcb40855b2933534c82940d9802204fc8b4806d220204b47d98fb501b20564a5e94971126465482996110a2a526206cc1010022031c8ee8025003a03648eb8513291702340cf962281b3004409f9169018e4774880803301b24654b3a810523b642f4264c5150b1a13d206cc7f510de21ec0088101018e4774288802b033a587c28a91db021e042482990bd2ca608a4a4184c90aee1acc2d44011818e47740369101025a452406c801123ae177c2f88159066b522c3f7401181b2452406391dd00da440409685f1066a465400881590fde1fec10388de80231444ac185f1009a0044a5855838be2013401e8061025a14648ed811326c500468ef8511007a018401996412d02150c2ad905323b6042ca5f94b510ea1f7444880c30b62004435684e0a963477c28885f1009a0184096803323b2144cb1f96810ab6414cb2191da866b00acb3094b123b2144c06c9149009a031c8ee851100da440401e8061025a00cc3ce91d10352587c08081190f9a574485e87db066952c606c9149009a031c8ee851100da4404030812d005600ccac194b10ffa1fec3f8815923be597482994bf23b614642ad9640ac5b21ac03755838a2200f4030812d00660214080811f023252d4ae89053217a1f7419ad6410122150c06140d9a292013406391dd0a2201b4880803d00c204b4b1691d90be60cd48ca80d923ae5934080936281b3031c8ee8511220203648e286832b055936b269687a3b619848ef566f8aba033ab26c02b2c9a59a68299659acba477ab26c0c723ba0134288806d00c204b4b21d48b297d0cd68ee8511005607a4b0e833520a6477c28f80852cb958b68a480c723ba1444036910100c258b428a851323b6475c2ef85f12c85591e26483a50cfe1a0c14a91c4ac87013401e8fb31f6a18643e988a5021e04243fd9688ac5b031c0158025003a00c4b26962c866b00f4030803303ba07a48b4905323be0cd4b4087d2ac5b4524b1680c723ba01b40969658ac5b00cc27a804d018e4774288806d220200f4030802b004a007440092ed02020234b1691db0b1a42f408190532cda033ab16c113232a06a4b11c79d23a152668ed93cf821242f2063c06d220200f4030812d2cd2465406391d90a2e52648ed81130a1e4f3c44981e92292414c026962d2cf94f3ea4c91db0a1e59a48ca8113018e476428b806d220200f403080332cde13d42bb9647229204fc0d091692c3e588c85e804b2c864f3ca355647807a01840899646acdf044c2ff96472291588e8ca8113220200f403080eb2c8e45242ff9623123e4bbab23c04d040e4bbaa4cc0c723b2145c0158033293204742c684f7296603eaa4cd669018e47640369195217a0414b21804b006600ac880961d0a2e01848ef96470a1652648eb5647807a4bba063c0c70cca476ab0ec1e920a6477c402c1232b71031e02880610a0a01b4880803d2cd2465408992ed0fea52d43ee8033100a022404081a1035a45248e8964723ae5874b4380c6ac3b07a4b0e40c7acd24654089806d220204b4018803302ae0e941d791c505220c04063961da0a658748ef5647a20200f4028850500c201b408987cd10be00ac25296472cde1312402d101007a0144282806100da59a48ca81130f9a217c97687f5025a00ac01888052c3e146c8eb84a52c8e)))) (q (q (ReplayFast.packedGroup 6 0x477400b91d9090600740069149026e440401e813f22d2001c045806100664714408855b2c82150c8ef856520a604f43ee87f30fa257fc02791d1059e4732408c4e323ae164415191dd002e4764241801d001a452409b9101025a4c8a2c8c00d229204dc880813f22d2001c041802b03c659a2271c00d229205fc15191dd001a452409b91010bbe12d400b91d9000e022c01984e306361d343ce91d105a6471434886831cbd138e15191dd000e0b3cb1142a3802e0a8c8ec4483801a4524003808b0066143c8ed85110a1647748eb85ff29510a8e00695552291005e282801d001a452409b9101027e45a400380830056120c8e682cb002e07740f1919523be414cb31947923ae476cb3c967a802f00348a481372202001c24191cd059e474416591c5075e007409f916900c257fc3f787f510ea207c00b8051000e020c01585770b0a42f415180f8802f138c26e8017295d120e24190bd000e020c0158051054603e407b83370aee018434b84e30acf521443e42a3803a00348a48137220200f409f916900c207e4114919503ba477c9779195000e020c015811302160a8c8ed44838b0a00348a48051003a04dc880803d00c2120c00b84dd10ea1f0c08281092d0e4652241c4830d2e138a241c00d229204fc8b4809900a2007409b9101007a001c0418061025a00ac43b88750f761f0c25281090206475c8ed966f20a500760069149026e440409f9169000e021c041808b00c200ac0358063032606448ee91d1059e554c16991cd23b2471434b82610c3e17ac0be801d217a085c04c858501c6537c271401d81f203dc2bb8337298500360068007011617ac043801d0797187c8ee431b89ea586427c415b828e529a00ec5f100190046048815a801b00448ca800d003a4742006c00d0f3a4772006c011232a199c00642a3ab72414a0adc103018500762418007059e473416991c504c20034045806100660074401882b05425314a75869523b2562c85e401d825a05bc0b981870422440409c9168801b476c00681872202062c8e88011232a007409c9169025a05cc1088482803b001c16991c5059e473404580331006208400e91d70d0657bc1d29596803b565c26784d307961c2c346400d809a001c0418061025a00ac0069101027245a4287815b003a0a8c0b688010ff64bb4a5f803f20a6494cadd91c48547001c041802b03f2083cb24401d82b60034880850f027245a4026800701060184096802b1f663ed42bb801d23ae0a8c0b688010ff61fa49768005297e584c01f91d920a6494c06790bd238a164c2c8856706361bca151c139042645a200ec15b009a0184096801d0985056e287800701060184096802b1f663ed4087810920a642f4a7192532c5607e4180854302da200c3fe882110be056c8e682cb238a477cb2e91d70d06131400b827e82b704b47da8109217a043c8298fb3001a4404a7181f902da200443c8803104220ac00380830056494c180808700c2056c2bb91df2cba475c15191d90b2655248e29455074a059a151c4a52c6d056e00380830116018401995a5066e0a8c34a84f702b500360089195000e020c0458061025a00cc408800d021e042482990bd290656940fc833702da200c400882b10f221bc8e682a3053a1a5400b84f723b205662bd9636801b01340ac8801007a01840064811807a01340308811001a042485e810f20a6019c408881f10f200448ca8007010600ac8ef965d23ae224c43791cc9127001c041802b24a60c042bb8fb31f6a224c8e295490b2658348ec489380c20984341827e90df001c16791d10f3a59da408c80102b304b40b74011809a01840968189002245a409c9101007a05648ed81130a1e4d8a261c80102dd05660089169027244040c4812d0056081cb0e95850ffa1fc40ac9673098500460c4804d025a07ecac288010ff6203c00888108987130c8eb4811831209323efc2610539056e34b91d8803b010428392ec8023001c04180610056077c82991df2cb2033c8eb855f0082476c089800d8a1e4bb2003c00d232a001c09c916902b6476c00891dd003a048c82981df034e21bc40890bd026e452409687df0bd6187a3efc10526490046437800d232a204485e810502b6476c00381372292062409c916903f60134030812d00661f7c8ec91df2bd2475c02085092bd61f0c40087e300211f7e0069195102242f40828007026e45240c4813922d207ec0268061025a580440095eb0fbe475a437c00d232a204485e810502b6476c00381372292062409c916903f60134030812d0a2a147428c91d923ba475cb0095eb100120460ad91db023a2044829966d2c5520460038137229200348ca8189027245a40fd810b03be2044125401d804a00740d3851d011920463ef91d70082001c09b9149001a46540c4804d00c2204c40a87d12bd613f48ee81a72c3d1f7e0ad91db098700ccaf491de82b700348ca8007026e452409c916900c204b4015850f00da414c0ad804123ae130c08b96588987001c0069195022604dc8a48189027245a40fd812d217a130c8ec90fb018d130e0ad804123ae00cc28984cf02b601048eb812d00c2001c09c9169026e452400691950a1e01b4b41905282b7001c287800d232a044c09b9149031204e48b481fb009a59fa06cc5170119031e04c961480db00ec089818903f6) (ReplayFast.packedGroup 6 0x1c2c34746578cae20bc44656ed99ce33aca0b8cf090cb219440b56bd8ce25af2137c39d04dd5bae29d8632add3152439a56e78b4645a2b72c53b25c94cbe9978684adc7130433785250df6221436a87310a955b8623c9424aa035404a1556df8ce21c7c36a48fb91f60f3ab6ec5d10ed55b6e456968aadb3132c34556d78c521b4c211567b8ee259ea9f1c5c327c559363b8964cadab1b4c21256d38e5a14ec37956d18142076ab67c2b107e95b360de968a91c3238439a56cbaa62494492156c9a3ca55bc88b54c3a9865a2ab63c6650cd64702b62c1bd18915b0eac995bd04755b0626c8586ad7f078c2f356bd8f22239ab5dc83b06860a6c34f56b98d5a3adab26c6710f125932b5bc6130bc5541e3b89506ad6b17142948628ad2314c4b4856b3808e010c19556b1836606fc5c956af8a8a1cd2b56c02f0066074ab55c20b217d5aa62d985310ae14fe63c093f8ad4f202c0fa56a5817e1c2418856a38a46154ab50d11720da07a48d8569f8c263a7a89fc7090da942ce859821d227d42de8a2821d216d5a76857821d22755a6e0f791b0a27342e410e9146a15b081c1059094a127424c89c821d2159424e103820b21255a660d2949cad2f07948ac569585e20e542298434a5d71c64975569384164242b48c5b30b355a3ea9492c5086948a63c09228ad1b3aec3538ec0ad171714b4451a9a2e246a40ef9064ad1314943145617ac2e033ab43c53125c95a1609080d2ad071b5c372856a895712ac26a52298e161a2c914868cad030a1c01b567f88e6485ab3ec06f10fe16aa254c68d0d22144c254870b099d59ee3c586130f3d59e60d38162acef01642788036aceb0b3c1595673aaa21a7294dd29b0c5159be1ae835b0e5a4d7ab36c1a10305536e15894daa84b1e54a125669810a13dab31c6ad1d7159862e28628acb70154029823ea827504c6ca56598c2635fab2bc35d25f20d92a8dc3a12a3610dab2ac61f034206b41f952cba5960acab29c2b307e559363d285c511c9592e04382cf02c20f52b24d529258a10dab23c0f5047948a61439228a6df4dbc34e564587364bd42e881d10bae24341558036a5cb1cb4972564385ee11dc21b564181420342ae0c3952b8204e491a947307a557061ca922b0526021c16995c0ac7b067c0c156398e561a7ab1bc2f724f958be075859681ff4dc407f80a908694b2609b818284df0bd4155826e87331da41cc92c90c6d589631886330bb2588e2a08036ac3b0abc13752518bae14fc31745bd8b7a4942a68d51b29a1531647e86cb298958562e888eaac1b0bc490f56098ba24ac2a8dc02d00620752a7bc02d05de53da051c0d10146546ab01c44905b60da49109601a6a657fe41c8908a7274e4c95955f5a9e24beca0853c3871210f49e154ff871210eca7f55db8d66576a927c231249d00160268004a7eb1eac9fa40158a060052af7c2c12bf10036289800c91ff0bf447f54cf8322533aa44c67729114d763d5935c8963016425854df8f02537a9bdc50d26f54d8e2889362a7671ddc9d95325826a4c92a82c1892be953ee46994fa80db04d403644ad8c2612b2a76c07b29d91b463689504a8ff1b1ca3f52198db2486247dc2cb11f5529e0c694a6a3b301548ec55e9832257fa2b0c55f0ac1031e08480c6862b043418a55d58a165832a02c677280957460849608ab8b0adcaea47e582061f92a65c2bd299553a616094e8ab77066cb125455856e51527e2c6d91f8956e60ef95c4a9770694a5d545385a2514aa36c10928d951a608a946899271be464953fd8df24ff246fc18711bd0d2e166834a918301144604b13a54e2c4aa51c1172945569604f9602ab07068ca4e554f8a26553aaa9c1172b49552628d9572a77f1e049df53878a264e1a257c515095d4a0e2899282a4df011c93755178e5a03d41b252638732498aa75c1e92215537e14793bf0aca54e2a69d2ff12121ec2a62d241083d530e9818424a97b1afc362947c83b30b540ec54b185a20a42806c1a5201952be28681150f8552a609180d2a01b403409d54a78be604d40b754a3813e520ca4cc72d01ed525e3969376915317b4a4b88a90c31525e2f6965689871e4c350401580a217cc002c015000a000c261548b809a06343e853eb85224fac149548584c209faa3cc0572a2d03962c0821d01c94ebe36e859aa6f716042d55363859206643e853238242120a98ac11b26ed4bde37386f10b3d4ade091855f29294a0608e80fa815f02bc05686f2a4db048cb375263872e00da8eec90123b7073c01b51d9833a4c528e8c7ab275d0d261a491cd823648ba8b4c5230a95452695b8734a1f7145427b436386c630fc612863d18910d8e1b18e3f0c8a3a2a1b1c64b0c82391a1adc3630dce0d6a85ec2ed06f6556c19845618f52158405092f72c2d0a8e151856a9f6b122c1fb4e5f920a232434244d38cf619dc04484d2912704649af48778eb60fda437c39b2761204620392788fe71d541fb4591887a10822adc39b092e4e72271c11f0907028492943cb8df253c2151c70f24a615a2030c507094a15ecb13401d830e528a00bc59724ae58fc93687290b3500369c384a924c5001e003808b010e00342f583cb001a52c40068033000e022c2f584f90552001c0458033001a17ac27c87950635003600382a323ba00341699622801b138c8eb85910546)) (q (ReplayFast.packedGroup 6 0x1dec9fd57818f1a5e02b9bc6eb2e6d58761ce961ca9af013ca6b43a98ee60ea2afec03f2bf9604e3c092510c621a341439242b02330d4b5e8c42916f22c445b88e725fe1b3c21254df88aa537ab7bc1112ded603e028804d0bed603644d9738b01717142e18e8ab01331643598c4ea747174429d92272a4a19649d15807a682135c259580581ea4912c01ceb9199e4f7c6c858018d662e72bffcc550d5a3162a9dc5292a7550fe097943ea5d71bec97557fd81d604aabfdc6fb19295fb6a0b8c36ad1b5a34b5cc6b32d714c9e0c693268b2306f42c8570f8e0a5c3abe7c7a70e4a0b9436a553b8f4e0b7c37e86d4a9bf537c14797cf05e654ec24d97ecaff306cc622447181ea11c41bd94078e5a501abfbc64d1d11591e12d9646afeb06f4b4457f3a0be46840ef916cafe310f467156398f2658e2bf7c239047611c4aa957eda4c64daabf5cbcb282e2f52bf4cbf5282e2ffabc5d35b0a665e2c01b542186d25082befc70b0a665f7c01b564788e2591abf3c4d90bed5f96ade8608afc719246da57e18c922d021cbc5d10f521e4c9f983970c095f7e265856aae731dc4b9c57dd888e5f6e16d97d986d25a92984c4452ee206cc98444138f8a4eec20987b0afaf06d4b4557d5a97a4e4abe9c5c511c95f4616d8369061d4fce33c93f2af9f0a3c9df856506555f3635c86bb2bd94a9695293aaa9e7055421e83b491cb239436086c729e64a4a351d6770d455f2ebbf92cead6f1dc4b5b57c981020e12be3c66f27a24eaabe2c4ed09655f0e02a8053046d5f0602480430ae553d61bd94f4ae231484b8854ffa9fe55721cbc397073213c492153f38ba24fcabdfc03103a55ef605f824f82aa405a126c24d00c6093abddc44927255e7e172979ea9eb0bb4a7a5471ab2605941d18430a27f1e9c16f8523227d3f9e2e186131fce239a962c1cd258a5472472c7a111ca239c487890328e15ee690e955caf6f1e54b9157398b865ce2b28c0a12ca15ed61c483b6a597119c96557b388ba5572bd8c46125655c460d88636a6271e2c98945e58c26170c3b8889b2e221792bd7c3890f0e51f622e872505ca51f2bd6c5d1289d02be05781d2aad706cc22f956b25654c4e3b885c30c261f5498957ab88de4aa2bd4d2e50de20d82bd3c393080e0fd2bd2c2f906c95e8e10590c4a9ff243c42a94feaf43203c128579f8e4e148c45a579d8f7221a4262579b8886235ca165209837e482442d92ff0f922424bcd570d8a525c32bcdc7af0d865982bb9c74d29f549362e281550ee20e240de843d2ee618a436986cd249a1092bccc0f5047d5e5e3df8814af2b1b9c198458382aa5e3a293c71d0ce21174467841707220e3c36a852b0a4e160c3dd9781104a0af414e579385560fd2bc8c769290e14fc31b578f9206226c2f15471a8e24a4abc6c1552efd4b2e9d3839b11f6113c20393d727421d343ca953f0862570436f83d3259656f41f9578bacee132c25957898ee2185c201879eaf0f0dec1975623a4a2588c31757858592533abc1c37b0662520ca0357818e3a1a62bbfc20d03e14cf622182df0e0e4cf29ddc8af0f8a4eecb30577d88ba5d62bbdd67f2a7e0aca47dd5130736113c203881107ea56f447d5719810e1024b8c5779a6121ec2bbbc3892eeb0b94212577387121dc445888b70f92226c42292ff0bc60ed4212879b0d9e1f5abb8c4450f615dbe195870d05295db6221942c91c710fc471576b87124f44a78576985da0deca6d5401a4825002bb3c45b2be95d9608c80f8ab930b341c253fda7fa4a4a1a3c2df08b60da41a3541f88b6507aa43c39d290d0d4625583510c6d4bee378853f0a82572401b48d7a5f6235ab40d7472d015d8e44d890326395d8604284ceaebf077488a52c9808e01141eb48598e46148c42c514b83364b2285fd1972296080c85f575d81a2590417e92daa47f11e491f575b81ea0d6ab21c1cd2c851d2e3d1874aaeb31c949595757a40e5572baac2cb05655d4e38b86f9272553cea7988fc8e9751fc3a588e725fe2444a84564da59e5934487547f8d9e51faa69c23f0476029c07d48e3a9a6238aba8c1d1039e4b0aba7c5310add5d360df968aa88304bc0c39440ae9707bc81657498d4e314aba3c049008e1a4ab40d6810d195d1608c922eae8709c41db56b78b865adaba0d65705564b1ab9fc2ab06b95cf60bf85d50291540e2609502ae771e541fa540d8ce25032b9cc6132e221782423c84712115cde3ac839b08ea4b6c0e4931b038a4b0ab9ac79726b95cce138868ead7f23f4456968b0b8a240c44d8905110a5afca155731a492443ab97d2412e3d5cb6374876aae570734a9857298c725b2a1ccc39707315c9e0de8628ae4b34d41588eacae471ca434e5721a4c61daab5ec7770f42170cb5e571f8d9e1d1c20f571d837e06cc5ca571b8e1615bab8cc18307ed5c5e0f19048a2d313048b4571582aa2802b89c72d0b355c4625a868aad0f143c2d544778b665a1a219c2f708ee10cab87c5230da95c3639386d4ae17490445685c5037a5b5ab84c05700b21a8a414c29d10522002b83cb5d2c122e1ab82c7050a4a1542b81c78123a15c060d892f4adff17b434c56fd84d20acab7dc70d0d1d5be62918586adef169c08587350d921542b7acddb27da3542b79c70b0d155106a20816aade300f402085e6addf224443684c4911b) (q (ReplayFast.packedGroup 6 0x33fe678869b26fa35443c08753256236845ac872119fd23962378810878b11ccb3f83c511c935465cb8418981b5b9432f9224972f101c23688e48d371a6c22c8cf10f021db4237846708da31446f08d3d05ca354255bd68b25164df2518c2f729b523963aa874d2d9d1a6e3c0874d0d3623ec6f0469b8f022e7434d8c51083233c43b6874d081a2394bd3930905620b9469e48e591ca3782485d4252aaa49da34dc781259610646f08a3103023a4c30985c312161ca472786e5157e2af4678876d0ea61d345ce97712f4e240c157869b1136178431e84b51d4e12cc921863694631d34408490b883233c43c087550e9a2e749658de12ee2240c451840710224aa40b48e930b86184c3c593970bed239622d97a7056234f2390c72505ca1174222890b2ee1106620c8cf10f024b2c3908b968e9f014402797808e43239496584190f0228c43c0872108ba1d3a50bca1725251c86390878919e21e043a992b3121e1f149be86ad181a3772472d2cb083233c43c088e51ba23a8475387890e4211746d192b291cb1db43c08cf108324b2c47286ad1d7a2adc6ee4db188d6546247dc46711f52e5e75c8ddb0f0e1c9422e92b3121e1f14bb88b969b47243c5c687c52ee12ade22e8ab691cb171475c8ddb0f0e1c9422e88e50827104c9594d51a6122e72606d77125622d6255bc7892fa64b3c209c413121d28ce2278430883310643c08eb914631ab475e40a5814a18da20ccda308da1062509c639246110666d18cf10f02106450993d70eda376c3d68a178df23772509ccf10f02284c48787c52ee2285c3568b98942f1e045cb4a13aaba4b3c75a44199b461e0420c8ab7156a284c75086430c8e18fc6a84a1399e2284c9eb8a1694271e045cb878719e21d3422f97711896240c40888a302d2060474685c30c2619242fb8e4909b2286a20ccda308324f5c3c08a130d5a313422f8ddc94271e043aa840725521ab43248e8e88331e0420c86ad1c9510666d187810832117c9eb874f8d5a377220ccda308321e043a9874f256211dc620474f8f02368c20c93d714621d4c3a6874f05f20bb450986371466074c09f8810946733c43c0876d0e9a601426c93fd120a233cbc0829b2f4d1d3e3c0841914621cb43a8874f0de61e046e484710e2128c629d8a138d5a3a8a20cccf10f021db43aa86470c7e106417b9373086e10e40d887b111fa22b4b458dd3146630347038a31024d106631f86470f0210645088a1317fa049c6e344198f0e33c431f86470b8a19c43d087810eda1d546df890311fa503445684192d16374c6068db11c0d374e23b8dc98d5a31326dfc5c50f424a4c3d886c3081e10443eb87c92cc1368e3c08da31a6d36c620392a89b471e043568d389aa3392462581271d1934ee20397aa99e31e046788c4f2596377c75f87550ea61d3423784072f4e2044954829b1d2218fc75286491c9a14ec91294771d761c5c69d82e508ba5574489890f107621549508367249d34ee7268c4f1aa234ea678c7811d7e33c43238ea499e31e0475f8cf11d761ab475b93a30c9a3a42678c7811c9a193c75f4bff97b20da45e04b4b9cea1a9c73c43038606154a50ccde5142f2d2c50b8dc919e2368c50c8dbe942f33c46d196091ba6285c6d88bfe99e3285c5ff8cf11ba636c63238de699e3379cba18dbf26fa23f490397a91b62489c32d92230ba2285c5ff865f1bc655742308cf10e5a526a9a5c0a726955ea650b8bff0c9e379aba1cdc91bce285c3268bfeaaa3145c27c549baa9a029c0e9813f29354b9605381d2a5470b1c1ba4a1b8a76601250bcde51bce17546e48a170c7e374a50bcb4b2546368c6df937d1206226c47e920704b6285c2ea8dc90c9236c429d8a1b19e2354632f92e4943736fc9be89031136241441a85d51b92286c6ed84c10c264eca50dc5d51b92286c6a88c8782aa5ada50dd3df190e113416d96a506d2378a50bc5d51b9219246d8853b1b7e1e3c50b8a1b2dd6489492892430ea61da43ad96e919e21c949598459054a5bd4ba185b70cda55446f186b30b2a376c36b9738ae8713e404685b92c5d5bd60bb840b07ed5ba607a92e5248a16dc27c52a3969636fc2ea8dc91433378c30987770b861be494989031136178c2f086b302aa12d4b7a48dd8f8a4eaa306c65b2c2917566f185d51bc9049e0c087970e5a03d423c923f047e049c50c82ab054e4a8ca2e860d0c1202b4273876906c223741fb52a38356023428b851d0b2d286623c92a325a6545c27682f9290d049e07a872d024e0494bd445d58df211bc2ea4a1582aa5d0a2eacde504b6378c6f387a30f0e1dbc3cb818110224b5c11f8d510362029c6df9293120623f44568a151ba61714b3086cd0752184447585d503b528566df876f2526240c45c9789120e202c44d8905117e60940fc8a19142a5824b0a8da31696184422581550bd207c40fa86bb0d7257b4b7458259bc61c5c6f35823805a00c40ed40e181220382c10c3232645607e3b5815b0c56076ac0ec31f2a89606e28d804900a6046c0ec58198346057a454c50311514ed617b93b4814b02940685321a64256e2c0bc5250da95dc63bb9770ad8f197cb63569b83d25a6ab6cc70b2db1546e17d951aada71ea4b69537b82124dea072c10901c953b603994eca9eb1154a7a58158f524fcab81c6772e055da62369768a7f7) (ReplayFast.packedGroup 6 0x2214464932d0c6e1bfc958864f0c9a0e943b684c10d664fec35386b50d6e00fc760949b13a6091c2aa854b017e02ec36492ed2566213c22c845f080a5bb43cf93a70c223ad4632952518c1091e0fc93110202091c05d8109292a4ddcb86c6632005274e4ec89d32746278aa81c247017607caa4dc61702a217a2760cb1716364e8c5904cef881e2e5c327864d08261a9c3598cee9c27117c9594dd3ac2a4a4428b88f299df3a6c72b93a31d812e5e5cb8dd30f0e104c677949b2a061c8c324970d275623f490392b308ba1acc7098d28ae1b1924b9155039ba6104ca8186b31cad540e2078753265a540c95886131ba6104c9d986b31be9540e6e98cef29365c3471e549b8eaa103c67f9503265a104c3a992b12936184c32493b31b31526e20784130eaa33fca4d5503afc637326e9c7551a76540c20987550e9a11bc203931b2dea23946e997112e1b4cb420986b3170e39cc3908e952a0352cc6944dd38ea6103c99684130cde184c35392b12a021bfc9d586b3276624145ae8e1f1ba652cc6815501881e1d4ca3b84130d662b34760950129ca490aa81c4130d66540c3aa840f19fe4cb4209875319de372c30993b325623692a81c40f0eaa33fc20986b31bd15406394874d09de1a726f3c45920ed2e5e2098de72a021d3447d8b972a0611743598c00aa07104c3598bd6a54b11745ec4de79bce5404207932d0826540cb8692a50dfe17ac31087872746194460388bd09824df4359887b120a23f4442920725661ad436485530a96043c2d752a588265c343c3872325495c3620986b318b1540e35f840e9bcf103c3a9970d2a065c3461e95010d2a4cb43c3937d11fa481c95987230e4a2e5c6f3570d881e4cb420987810ea64ac4b8686b318215c3630993b33011540e9588c0aaa03540420953fd88be110c9c94cf18c264eca207d3fd081e33c420986430d66191c6104cf188264ff473986b30c7e191c2078c5319e230eaa80ce730d66314a9fec40f082654049fe8bd1172e1a9c62153fda5964ff4a80841319da2e5c9cb53fd8c9e1934a808e7327fa348c6858cf11a5d4ff622f8e7308264ff437f876d172e3aa438b8d19171d4ff6a808d33172e4ff2a80d501081e540c623864d0c9e3a24a0b8e44aa071e1c2099415081e540c9658bfaaa07103ca81932caa03103c996841325964ff4a808bfb2a071c8457655018f0e50529fec4130d4e3aaa207c7551a76104c207950127fa190c3598e3aa7fb4ff42079501265a5c34ba18d23172e3a143568e86aa035c349fe932d0c7e1924a808d0b0e422d9aa80c63f0c92104c5cb86a71c814ece260937d27164eca207d5010826103c3598e13882652cc3538e94881f11dcb8693fd265a104c3b6863f081e384c22186b308e232fa709d70d08261bfc3c3876d27261c7438b94b31d51103e3d187872f52170c207933b1206226c45c86b32cf6540c70957a98b865f1aa80d70d27fa4cb420995010c7e5ea43598d30af531c843598b90aa035c349fe932d0826540422e86b31a515406a808d232e871c845c05501aa024eac364872511fa22b4b3081bd16355c36b868cef0c7e5c8e20997118d663a6ab86c4130d663abaafcc6b7080954660b497e6aa031e1c95253fda596104c9fe84130eaa34eca4dc6b31b9551963598db2a7fb18fc3598dd4a78b1d4c3a695bd02c2187430452a5a54a4aca996d2cb08264cb49fe8413278a51943598d1ca8cb1e1c39292a508ba4acaa0ad2a528131c94bd853fd88261acc73e53c588262e5c73986b31cf14e5e3538a18a65b1acc6e0529fa53e30a431f8c26a53f191c3268e5ca52f0c4c086830ca51705ac927d5f9100541de3b687550ea64aa41ff879f1d7f18444754ebb832e044c9964eb79a524f5c6e54eb5a7ae31a2752c4ed0b2939de6d296091b9539d63a9874d0c0939ce353841291ab23542024e4f889a110c5a14e4da7ae4a9a703d4b31a55379ebf58bce9bcb1bfca774de388b6108a181c6d30605377e09094949bb7130437f942b2d7e1ebc0f381ef2d164a7c6d74dd388ba1db43a993172e225f3a6e4c0bf20ed36fe172970c9b630bc422992969b5f171426085e69b4704c41c892729b431d4c3a6860e9aa31304a8093fa9a3311140d993930e824e12686c36b0b4e1cd267fc44f1b6133be3aa8d3a8def1bdc2608cef26f933c6394874d282933be95d96e6963f1e84337970d120a4eaa46bc729055e166c2ca80f127891a6e42a87c52812108a20cd42f0366235a209c4130f0210646d08dbc88332c7c20987810d363464678876d1cee117420c9464963f104c3c08b1f19e11a6e3c08413172e1a6c7394b1f8df239d234dc6ad1ce910662228b768827104c47e92071aa21a6c3c08da3163e35443c08da308324b2c677441988b2104c48188a31aa21a6c3c384190f021d543a6845f17a6101c40892a902d234942e186130c9217dc67f8d0c9b47104c47e92071206228c34d878708321e043aa874d0e4a4acc22c846108ba4b2c5fe840710224aa40b48dc70b86184c32485f71b5e33fe26c9722963f557469c441388261e04678876d27f91afe3a992b08827354434d878719e21e043b68cff0d7e104cbb88a1688272d2458f8b8d0e4a117420997d28d7f33c43c0876d274e5a5422c81b125261afc37c92b3121e4eec7514cffa59633fa6d0c74d11f5))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec05981f1120621143bb862104be0a14197837b2c3a1cbc2bb8651117620bc40e880f04a201a40ca827f077100366f48a23143e37ac928800d1b66193c3248c011b9639dc94385d124fe2d3436e86f10362490c2558dc13026354c9e5959302aa294c88b890708ae202c14281f50166125419744aba4fe582494392511bba17445118a1f1b8212ac26086bf27361e4c9cb46bf9b822d346a99593224100369288de91446287c6f59225244e5bac6e085c11b9619346009243169a00346a993cb2b26055488b84570d7e377437f938f096a13046d287118e1e481235fd2250ea65322006cde91b825bac5a68a23143e494492181cb0eee06c491287650eb61da43a987a9001a0a1c35f84390e221bd4385870d0f5e36946448907017e202c0fa814b09220f52388d2250bb21d4c9288a232d0100366e096eb169a288c50f92512486072c91392250eca1d6c3b4853b0f523774006871119125b749028da52c823722388c7a92dd900363b2875b0ed2003438896ed8506115435f400d8dbe1b5c2d985b50b2a00341514dc989823722b6ec4d52a9e16ccb5495a50b2d5a9e3828dfeaa5b4b0c3d4809d0ed6175ca968036ad13544cb20564b9bd6316c56b8ad32a5d1f962c087e481b3016406c53b78de21b7cbe04a33872a28ca2c8c3890b2147ce22093b6a3db47b488b85df23e557e622182df08ba55de39291b2a817502c9bf55278e0e5eeaa84c707089a1ebaa62c155017e5a9c483512182aa4482a5ec75b0ed251ee23796f487f30fd411883f8a8cb07a4833541581ee4ddc9ed53f991fa22b4b4453b98a625c4a470c6fb0e360da447096a49ba7374cc0a920d0a825e429d2c51509f11c7e3c8871ea73702743d486e90a825c829a2c7a92e5a18da3a5c5c30f1e1d2a996c5c527354c5e21e81bd27714bce1b492ea9bc71e9c3d7890511fa5cbc6df47cb8f9610922aac2e51bc515362aa86c30a9946ce8d992f30e7651ea979d2b30e6e46ca94ec6f90f5d28563bf8a14a2d30e24a844ec188861c1c16f885b120e06f43d7873b08493ad638087750f5d39ce39d87ae87430e8417d84369bcb0e6c04e8407089e0f4269dc779088e50bc0aa8903108a0ee2677d3a524412e5e40589068e3f1c7c94e4b1f8efe05541db4a538e0a4dfa4e9c4532d2a0e549fc969926d525260508036926b1ea4b6e48dda97a5f54a6287ae912f08ec053823e91270274023804507a916d62da95768f0302741ca92c92a4d1afe04e83d1201a0f5a35bc3931a751956165964a8a571114b8544d7836222b4b5a44bb890a0f3a209c20d03e5103e3d3979e878b020c07b42658c8a396a123c6451d65035eaa78594813b104c359824704ca027471286a71d8639fc6788e9d282e035c72c409d881e104c3598247078a334c12384130d6652cc6a395131bd60b9404e43c5848e104c359840f2966351c16d809d848e104c3598e7f2966351c35f8eb104ca1bfc04e8b1f078a3a72207c4130d4e091c3598ec2878b505c72c426588261acc1238ec68373089444940d78a46104c26085430dfe0e943b693ab0d6633c448289031192221444d93fb0aa645a4138810f01ae06e4308865b0cd217842f493450b9207a40c788968373148c12384130982154c0598ba725e6091c3a9874d1d3a334c3048455065656f424d83ce81af091c3c087532a9e12ac26a84d7268239d474e409d813a091c209874d11f61acc6f5409d8826099435b86b52cf60b941d286ff0f42170c3c58613048e1db41e293ab2f8e240c4838391071e226c45185e12d6e5bc4c0784bb032257e4424884f105e1ee497681b901ae02d498b809d08b614bc2958654878b1adc3c5967b0f42170c6f297c712060e4444d94cf2d6d099620988dd11e1091e12394b3048e4f5c5cb826508be39cc50c426584ca33bc20986ff081e1d4c958876d078a4eac3d688fd240e557470f43c584ca103c3a98b972562193c49a8b53126a09941238cef081e1d4c5cb92b10c9e1e1c209876d275623f490392b30d964c241e28d98926b09941238cef081e1d4c5cb92b10c9a1e1c209876d27462d5c9d588fd240e4acc3659309078a3672132ccef08261bfc9968b970c9e19342078787074a1db4260937d0d66241448188fd1192221444d88b9240e4fec35386b50d6e00fc4e98265126a4acc36485530a96043c2d793111122002c40e827d25e625249d1893e926b2e5c20986a7048e117c9eb85dba9662862132c76d0f0e4cb4677841309824df4481889b1172274c48288c927f600fc35b86b50d4e241c40588fd240e221435982470dfe103c3a98b972562193c0fc87a30cde0e943aa89350a421b243178637256606c422c845f041a08845298eb50aaa3b0497687cd109e206c202879f282a02fc13e826511ce176c0f8843926e65192a0ad3d716813b0605d80bd16824e9c57f4eb58a8a4c44080949526be5c32529d4b314a524d601f85530a96043c2d78891103a4c44005827d017e24d24e9c6170f3e06442f4424799de104c9968b970c9e103c3c382470a76274c9be86b311fa481ca048d0e93a7103c123853b19de104c3a98b972562193c3c3941519f1091e6778413081e1d4c5cb92b10c9e19343c393ab11fa481ca04824719fa33e49d18e731a01091e3c38b9719de104c3a9840f0c5e4eac47e92072812240c45c889b120a) (ReplayFast.packedGroup 6 0x488c2168451049f58247118ba519a2590405f93a11cfa2e94ac9824f1b25114e62c8acd159e54ca14cc45905322b3462c8acf25890a6622c864f041a0e6c3cb931b159a59240e781d125865eb404e93c510de5824b208e5719a22e947118e7d1b26489c133c0bf02aa198c807425f801a114c2d4960904be193c1338459043208342308299008e28e44a68de52a2627ec4e293c90d0f02fc6774299ac121e5c2e885e92c92073c0e892c32f5a0a64b11803710de02743b6960919264a4c483880b0d0e13b45b68d6708961afa343c65b1ce90a6604e876d2a7e10e43d8890710161afc14c81f3105e37fc05f951319550a6617d809d1626544c152826f2da61a1c14c482f83e207cc0aa8d5d017e544c63c46bf9c5e509c5b642678f2e23ec13345e980aa01643074267ac12193c13393a316da359c71781551bea295c52d951308ce327cb2480bf2b26590480b42678c9e58242f582672e0e357470f92d127a9099e9f38705263a1eb44838e79173e363c728880b0896055491181b103ea02fca898ccc84bf097c4ce89a10b521744006839b0f2e099cbd697512689099e006825f08a616a42f48c530f1a2bccb048c11133a26844cf899b013a2fb4617844b14a6055448189071172202cbc48267036207c40fa86af0d62042caa345e987362bccb048c1127466054610876d013a1c8c5f68c2f0896294c0aa890710161c144ce89a10f0e4e4c22c9649036207d405f9513177d16a612f800d0b52114c965864d15e62fb42258c2f02aa1ddc2ea87b08b53003412f85e9039e30ec5c38e63143a16a40b28d7b02aa112c88b8429223e087c10690d72a3e43da2d4c25f001a114c45d853b143a18bc3ad87690ea617a40e7882f0d7e074492885771446288470585b3089e382c01b8e630eee2e1c915952d23e209c41348287196a16a48e794511d1e5424448890510ce232434284b52baa0a8c8f7808506352886006825f08a61afc41785e9117614ec50e862f0ed21d6c5118c3b0f0e2882511cb8703a2073c21c844d2a5a32d2510ca2108c23ada510ceb70e4a288250ec25f001a17a40d88639143a382a510c7051cc61ddc9c94a1d8e0a398c3bb8b872a264b2c9e48cb51af653143d745e988a620bc35f85e8917722ec3268649184122ee61d864f1c7520be4ce864d15151afe4d0864d151d17a6a9492c088a7114c74e92cb1b2a39fc3bb8ba702aa544c66995090bab240c255c89b2d6d114e5698ad72c122e9c7128453013a36542258a531cfe241c0aa880b08ce544cb248cd303625072229cad315ae1744233944f2ea259221cbc6390b6615a212fc00d03f2097c23a964a84bf00340e683972a6a54bc12f8a8b0736547212fc1cd2a6a54bc2f5825f28ee5cac3a9876914e228e44a684370dbe0bc4ba389c5157228cc3e389fa872f11d400640e3a6ca038a133d68f2c9210e422c92cf121e1f143d887b30ef21c1464984531ab9097e545864914ad00366f48deb001a18e45a6825f180219343278dcb1b664e8c9118a190362099c22693cb19124f7c3538ddc84cf37043bb8da50e0a1ebc483880b04ce354c0aa81f1041a1eb2133cda50e0a37043bb87af120e202c35387ad1bba08349ef81f3017e322212fcde9001a370431c8da5169a37ac12f809d04ce372c324878f0eee1c145108a1d0c264df49d98905120637744428835113622e4b5b93e32e721e7c0a884b5097a1c341648c890d22113405f827106260c2c3698551022a4c42133c25f001a37ac2e88ebf0ba202746f48dc10eee18e46d28a23143e1e1c9be89051206241c41a88b910161e7c1ff82670c5a12ac2f493df1bba1a9c2ea839709e2601a2f4c1b105920ffc6f481f9169a288450e8c89089a02fc0f981f5031e052c1c9809d302a0f5450c82710d5e57b418544ab839602745118a1f2486498cc0a8a190d4e377414383d5095256f4af8860684cf02745118a1f1ba5097e6f4800d1b821ddc31c8da5169a354c9e5815514a6240c44d884504be099c6e5920d0dba14fcb0a86110c36178c2f484cf0e9213041db97331bb9099e6f4800d0c7236945a68d5314a6240c44d8c871b81097e6f4800d0c7236945a68d5314a6240c44d8dc102aa097cb5b8dca84bf003431c8da5169a37046a98155279637a45298907101606c40fa80bf1912287451082eb1bba1c34315862d1bd6099c12f42eb82aa294c483880b03ea02dc05d81f11206226c48288c90eee1c1426093fb271e17a4161851104ea171c2e482ea84cf02fc64481cb038e294c48287050f46288c50f82d905da0bbc67992430e4a099c25a854709661b54b3b86711431099e5298903113605543bb85e90c22585212fc5eb001a18e46d28b4d1b82354c0aa93cb1bd2294c483880b036207d405b80bb03e2287c51195650c5a240c44d8905119207e43bb8705144228743d486f304ce490c12f84ab1bba13049fd938f0bd20b0c2e385c90a220bae0cb925484cf003431687a9143e288cab286f30c7236945a68dc11aa605549e58de914a6241c40581b103ea02fc64480b7016618ac4818845113624143bb87051bd61e8c5108a1d09461afc6d9852304ce1e4c278952b288a12ca133ca190e5e5b7c19b978704e20edc133838d05d51afe2769290895719fc00686391b4a2d346e08d5302aa4f2c6f48a53120e202c0fa80bf1912)) (q (ReplayFast.packedGroup 6 0x5bc7dc82c7093a3dfc088818f2bc200f43ff87d127ce569a0b7c16f2d8a06a60d482cf03d23b8c16ad2b71fe505be0d4816f0fe219dc33e82d51dc6010c050945330423e647ea83b109323dfc0c78157025a04bc96180551e790b560b787db091a0b54781809101820c0488f848f1f310b56246848102de0b547cc84991efe063ca4f848f86125a02246c10b2d8912061d295631f320ec4b404305869e582a0d4c3051efe05bc3ed8f6103523b8c0f1848109323ee2240c10d1dfa570a182cf6103523b8c0b787db031e56e41828efd091a3f520d4cf61026257840b787f103523dfcad0818f02ae0e94ab18f99091e0b0c240448f859e19e433d84fd00ce4f9c2828f3d2b4e3fb440084f70fd215dc2c696131e0506a624c8fb9035251cc182c13102de1fc40f28157074a0ec4ab18f98835306a41678123008605bc40d8193030e3fc479e851d24c247647d382d31f32123c7ea83052b8912067b0813102de1fc47bf95a1031e055c1d295631f320ec47ea8481091b12347dc4481807a3dfc0c781110fa2204c7b095a10b390b3e0b7881b029600f43b287670cfa19ec7f795b5059e3e9c027954709023ee415c849d1efe063cb318fe52dba0cdc19e8f0300a65bb470f8043022e027c01b94d301ed387eb76849d059e3e9c2408fb90572013cada803d1dc63bf470f56ed89023ee41678fa7007a013c0b7881b2a8e0ae424e8f7f031e3fbcada96631fca5b7419e8f03066e1ccc3e8889104664dc42bb85aeadbb3fbc39995b506e9598e15c804f06761ccc1ba5473891e3f5277ec6770cfa0c0418394731f311206b6296631e065b74771809102de206c1678fa72a8e013cada87db007a063c77e81e91f320adc3e88813049608242408fe4adbb123433e867728a63e641678fa702de206c3f88fd507625714180954301423d8409881e502ae063cb62c4991efd598e0b7881b059e3e9caa387f100a60b547cc84991efe063cb318043013e4b0c09680cd1faa0ec40f58156acc70b3c7d3816f1036551c16a8f991dc6598cb40c48d1fa90b5602982d502de1f6c33b867d008e558c149945307820e941808ee31faa07bca4f95c3030e3d846ee8f3cacc70c24ae255479fde19dc33e81150212043c7dc8f031dc60334a2995471faa3e6418095c4859f56d47f782cf11a6598c08a81091f720d347815663acc60f8c79e818707be3f94af0803d25da2004aec8205093a3dfab31c2cf11a60cdc1ef8fe507c63cf433b867d2cc620043f482c71f720d34781821b01c23b8ca2982c31f3105be3fe816f2cc70f8c1ef8f3d1fca087caec55a79e7a19e433d84fd2b6a14147f684f709f216342f58f03043a237a0b7cfa7104a05bc1f082bd2cc60a7413095a71f31598e7f2833b09363ee2b25c22f26ed05be3fe8f3d030e04bc0b796258bd619e433d85f10bea3fc4aa88fecabc7013c15e87ccabc3013c0268fa707c63cf29f3c4fd27ce1414ac4d30d1fd951d63b38751063e0f4ca3a557590921012ab8c3272b49551e04f9542a9030ffc14d81692901033604f80cc9dfb0c7c88f8fd5060207b40604ef1820a044477e420f841e07ec0fe8ef0841f3ccc1078ef6aa5b011433e867b014e04e401b55298df21bfc75e54f7ae3a5b1457b54d3846a0522a62c1e91da95146a228d971aae111459e5445a88a112c21e8deca88b2ea421f8b50a84f3cdc34b8f3ea83b4c8458753f7a7ee3e02a0ac5110a1e3ff2a09c6770cf655c29fbc6971ee1397e37f87751cbe4eaa9f3c50b0a223fc29e2d5751e1d4ece1e1956ea75f07140e492c2a73711146465321a64237b42268b50a643110c2208ba89e1b4c840f481df1e19447e33b867d223d4e5e76f8fd50a923f6a9b2ced31ee60c1c7b7535185260f0419853399e623bcc1018f48a6434ce4787531b859a234a2aec2c1058a3e42268c55d09a14c3633c867b0bfe13e27c7cf8f0d063e9a974c7590ece19e433e83f7069652028e4d5891edd374e8e48dd2a5ab4d1431d52d1875e3e7a962c455052548ce38a87191ca948ae23f83f6a3df3fd47f685491dc9473e1c4843f0765472635986770cf2598a890c7590ece0d3c1a683f4863f19dc33e831f223f0b441494eb7abc23dca73ed26f290139e637486770db219ec28c8e778ae2135270fcf7f1dc63d84085818f264137d67cd86831fd9377609f95e29ba719dc75e86790d4e3b0a6e4c3ad075e47226e0d71512a93686a098e7e9abb2e743538ba29aa7365c5d481551d0133fe04e92c927ed333662d8cab8d5a315a63ccba30d5a2e9a55cc10b031e07a4124486fa5ba0e6c23a92e910de2ae40e28a392e6e4d441578797073611d498d935b289e0604b3b8da0959f14749864ab9a6a211d497482cf09225dea52dc0b303e9295e36b93ae947311d447d967f09224ba2511c25b29a528864a8844713f92876224844d125923ee23a92e9093a4d4423a92e9059e007c15980790302505ca69486f830210c4247823a90cf521c91948478e9a1d4c2f4482f8b66165a35fc5d125a9114e92892432c490a66225929c84bf112c9ea8847076d093e1ca8cfe801b003412f824f1d8e3a6c5668acf0c9a54cc62c424f9d8e0a64229864f159a395c233824e8b531c3414294f6849f488c0e881cf08a607e429d8acf0b5254fc01b84ed2c1a093c37382f725ee165408e94148b53) (q (ReplayFast.packedGroup 6 0x3b4c78681e72a923de47c493b30b3b1e747ba4027804e1aaa063c6772a9d009e06a80090dc21ba433c82ff004e166c941402781ca002417f859d0cee19ec3fb95492b5a3dac0638543004d031e3b287590c0a031c7fa8ff70fc2484c9bd40c79ffe085c06387ed10fe4dec80047f78cc63dac79681e5092e3f823f0c10928d6584c0fc914b1e89167617f86770cf61674ad68ffe8b3b19e42bb92830afa13442b28ff889a319dc33d84d485ff19dc33d851909a1039606a80090dc21ba433c859d05fe1aac050926d0b364a0c05887590d560cf43b2867900121b8437480d5014249b42cd92830c1e1f8402480e50cf2002494195490d511fa67fc85f51e89039637086e901aa166c5238f2d1ffe3d1410e88df1832200411393af0fd23fa46d580e50fdf11746e946ab8012198c73c95728d531aa42f685f11e7d1aa67fb85f51e8506760ce963285ff167402580d500121d6437086e90eca19dc33c8f0f007a1aa42cd8f85250604242c08f8105fe55247c48605032617b471b8e390d4a1aac98847e18cee19ec0508565278e597219ec055027e0cf2354d4131f151a2628c95728b3b00240b7c1392ae602240b040b18b0216147fa40278cf6002433b84d48027145c98640099fe602c4004865f1fdd002600480131ec100260048f232b7a08040138f3d02de1fec407865f1fde044c12840278012009c791448f80a64fa2246c1372585120633b86792b5d0dce1d2924886bf1d643b393fe85ab00aca6642cf80a654b20d4c6790cf64e920b7c1352c4a05b2013c1892b7a3cf2009c11300123c8c09c95f11fe2065c0138251102621340b783a500265a647e3416f80120594791402780123c8c022820704163cf478180551bb9004e0cb82ce801305bc7e381910026009c7dc82d51dc606a41af8f7f022200247f2820d046323541284009802600241af8f7f03d63f540138fb9022205bc7e395a105aa3b8c0c88231114204b409f8f3d040e58943444231804e3ee41af8f7f022205bc7e38013001256840c881f90462094479e880f025e58943fd961a86bf198c7f942d5802600247f981e90163198c7bf4027802600240138ee303d207bc7bf84931fa9009e24f801300123dfcad081eb30423f52009c16f1f8e052c16282c11f7251d47cc4009804e3fbc0b78fc70322002479e812f01623b8c0d48157002604549748fb8835305bc7e386770cfa0e941d783ad1f323f5419382968163002479e812f004e3fbc0b78fc7032219dc087801302ae0e941d795871f31004e097804d1fde05bc7e38191007a19e433d87ef0fea1fec97684fd0a023fb4b3884f88013009c7f7816f1f8e06440a5803d0ece19e43a882d503521fd424080091e06012c3e6881b01623e641ea83af02ae004c14086a7166d0cf633e867b00862522058c0271fde120401e82d502de3f1c0c880091e06012c3e687db03521fd402a814b0dc21bac33b867d0cf6011ca3a8fb901620e940ab812d001e04c401b8f6101423b8c060830124de3e9c1af8733067a2c8a058c16f029651d47dc804b1f8e064401e86770cfa0f6414b8fa706020dca004c0271fde12040d487f505aa01540b78fc7032200f433b867d091a3ee40048f99008e37747b0813102ae0e941d683d9052e3f547d38301064e578c77187db016100260d487f5091a3ee40138fef09020b5402a816f1f8e064401e83af2bd2055c7b08009002637743e6804310363b8c183827c891b05bc7e3814b28ea3e64af48f61045e448498a4481822a044c7dc849f1efd06a60138fef103e06a408a81092a8e3ee47818fa708fb0b3419ac34d11a506a601e80271fde0b540b78fc703224bb40278fa7001205bc7e3867703520f647cc83af12550b5627e850d0a0256247f841a9874a533a013c1a91ec204c40b78fc7004e0e94bc2402783523d84098816f1f8e064401381570fee2144167c2c9080902c6049810d0181009e0d48f6102de3f1c1648191029600f43ac87650ece1d7c33b86790cfa19ec3a883af075a3e647ea804728ea0a54013829707b20c9c7dc808b06023e9c771810d009e570c3ee87d1296a4f9c7f6958b016106a60b78fc703523dfc16783ad092e3f52167c16f02961d9c3a882d51dc60b3c7cc83d5066a3f547e2830915f10cd60b7814b0ece1d4416783d505aa06a47bf84931f323b8c37586d91f720cbc1838af8859f06a47bf82d51dc60b3c0b78fc70592064401e86770cf219f419a829707b20c047d3949f009e1f3459b86a916690cd60d48f7f02de1d643b39599066a3c0c0b7876702961d441e981a91efe1ba42408f3d08fa5102240c13f2a3e113c330928703ad11f610d847d1fc90cd60b780471f8e064402980a71bba4b0c79e812d2c4a0cd40ab42cf821a127c7dc41a982de3f1c0c8814b0352044408581051f723b8c7819475008660840298ddd1e3a3cf4b128207287d06a60b78fc7059219dc33e82cf074a0ebc1d68f991faa011c013829707b20c9c1808fa71dc606a4060808f258604fca408f3c83531f743f0884103510b3e0b78fc7032200f420294cf109e002409792ed27ce3cf20d4c16f1f8e052ca3a8fb9058a064401e86770cf219f433d829707b20a541808fa7011652d41b78fed067a13dc2c68f0282df05bc7dc849d1efe063c0d48481059e204a240c111049212141068fe4859f) (ReplayFast.packedGroup 6 0x4495b8053067a010c04f92c3025a009c7a28207001d009e3ac833d00121d9c04f847d25f208cc1fe401180a6010c04f92c3001211f433e867728a6016c08087670022030c97c80fb066e23a4063817b025a000437487650cf23cc479a8f371e7e509c4028261094a532c50c8635004e2092063c6790cf643ea061c67d001219dca29809f002215dc2c68101018e080406140c788fa000437587670cf23d3c7a68f311ec6575413080e50d2e21f421b8f5d143220ac6e9845d2995030e33e80090cee514c04f80110aee16343b387510eb21d949a2847d00ca040400084b5018e03940618dd301ee0cdc09e8f8f1bea575434b8566827b16340298043013e4b0c3ac87650cee310431f8c370c0a05d42d98acf06f250e2072c235069e03da063c8051e89030e04f805300864b0c121817b0475009e00080410cee19e413086830f76070475040118012027c0298043258619f433b9453025a2014004847d00c601940808fa11f5a3dac13081fb001e03ec19b882902d5003e0b4806300ce00042bb858d0fd23fe40b684a5100221e426e40098222044c77888a11f76027c4028fbe80030024aa4800901ca19dc33d95ad004e004400082c3001e0ad416380c32af6568c18f94c51e21030e37586770db219f47c893512ac501b608d830480230004007800901ca009c33b867b2b5a56a40d2954f293a0044ad495b707c601941618ed505fe3cd47a681df264900461618f9e8003003c00480e52826505401386770cf600047fe80112b5a0694774949d1ed201b4ade8f42802300042698ff7004e002407294131ffa044c33b867b2ba63cac01e94b5102613542b280111dd1000600486770cf6213c00480e52826009c06380e50012504ca0a800f09a600040b78027032e0ffc1b984d1027a030c3e6806f0fb621fc14985b11e4a5a647b145b1a8261a240d2860b293a16c4399849b1ea11a262bd8f26818705bc013819707fe04f4037887f018513463f0800886e703940049413282a003c269816f004e065c33b867b007a01bc3e8887f10260044ad680c38012504c77385b10e66126c76c4011804e07a4129400182de009c0cb83ff0012504c02486770cf655cc26a807701121594ad8813d0f9a01bc3ed887f0b563fd477382930c163d940f480c30022000478285f31bba3d02149c1df2c7504f601e803f007604f4766416f8d560f8cac040c782020d7cad8809f2cb9003e00480e5018e003c33b867b09aa1594774879d1db5031e3ac86eb0ece19dc36c86790cfa0ad416382c905860af47d78f931f460a4c18f94752b7a49aa007c0270012003c06381e903be3c640b78f54818f00240729413001e009c085803b06e6505406393cf1f91003e013810b00760dcc00486770cf6003c3ce8f2b2ae61354aa780890a863fdca4e94b51ed21f740ef84d08c173c9ca4e8f64801f009c1b9800901ca504ca0a80c70f3a3fdc164802703d2042c01d800900a252d43ee803b0f9a1fc433b867d0cf655cc26a808b0a86030c91b800f0602055c14992d089a7031c00440e580121a2407244d1818600440498f07059e3da217fd5a92b6e3e6c2f983e31e6904f676a95a91db5039600486770cf61b6407286e91ced0396013800905fe03940898ffe81cb235433b80090eca553c3ac8ff9027a3dac19e860b01ca252209ec6770012134caa78ff900a23cb401e900105fe3ffc46a84d10a86009cae99415125604f478494c7296a4d8c15e8fcd07c63eb209ec1fd0279252633b8679170a1a9c5c1492b9e8a039499248d589a6009c79681eb1fc21244ac744d389a6527426981672b1e009c1e1957b1ed607847f0448d80aa1232269c4d300112286088810b1db121460cb81891e851f4e2f987d28d5701440278fa886e7065c0ca8fca86bf044caf2413d8afa4caa06bc7590ece19e433e82b306aa0fda013c009027a009c1b986e10dd219dc1af866b01ae1ba436c94830d550d7e116822906bd167623e8d8a8783567435686a71d1d0dce331813c866b19e46c486a70d66363a013c13d004e0024aa48f07093a1e7477f413d804e002477b8689066a3dbc161803f00a601247c2850f027a55247c483c11ee6167408a8851103a522c79981372586027c9b283e31ee20dcca2a4851859e3d243ee8f8b0cee19ecad684d51da6150c0498314878304f47c28053009219f433d83c1021e3b4c04f8037026e1fde24d92e887830cd423e813d1ee2013c7c2850f1ede0b0c01f83c10f9e20ac7b882c30cee553c9fb9462878355247c4818d2b7a3cca09ecf850a1e3c3c1e08ed3021e1fdc09e819103263dd4c0d8f88827b0cd47b7847d1ee2098402782c3007e012433b867b0f9a1f6c4288f49109e04f2428c47d1ee2046c029867d0cf6029c6ee80371e6604b4a6b47f79f0a0f04769810f1e1e143c19a8f6f058600fc02980490dd61b647b98eb726ca0cbc4e387f71bba3ccc0c3928c909f150c26a47f79da63c3458547ed88fa1d643b383fc878358ac2b28f8a866b0cd47ba95490f3a3e2219ac6891f0a19dc33e82d32ac656a414983a507823c3caa48f8903263e2c19a85652c550cd601e8f790602143c37586d91da60cc408781ef293e578c19a8f70804f009cabd47eb90561faa355c57109a1039680085f31e89009e00480e5004e1aac7c587e18cee19ecad646ab9e92)))) (q (q (ReplayFast.packedGroup 6 0x193c5329223147d066e0e0808d0792587c11b819b063e191c3228a5f25c22b243568ad286bf19a48c1431f83820234b0f83c9046e066c4d6864312ee0d7c18f896a86bf25f497089970f1a19c44d287a50b8a1dc44ce86f92526240c473838707120c8c4b4434f8df21eb20cdc19b0c8e190454b4237955e262c326864f14f608dc524434b87260c8e2038892846f2abc9708aa30e3a1e344c58049155a1dbc18f8a0f018e0c144df89f5277e08da18fc1d525e90c1622f8389087e5f5211bc6a71539076604e83932591070602a805300b207640e08a63248a14ec29886dd04662ac423c89ad0c822a6c3cb860f108e4e7c3458ad70d662afa0e0c1d900ae014c02a81c1046e26b217fc05700aa1da43ad83fc8467015c02986f10dca0d920ecc05700a601540ec8233046a08de23c835b07e6126411f4235846a261c324897a846b19343278a468467016402b80550f2e183c3b485d107fa11e411986470c9e292a119c97b0c86263a0ecc05900ae014c02a872d248a14ec29892f70dba0d9423c81d90f2e183c423939f04661a2c4d086b3132508ce42386470d162aac3598a9e83b30764326864714f907664c3863f131d070602c80550c8a192c55886bf1535066e4d6898b0c7e260a0bac11b2b91055e08e815682df022c27482b282af14542c685be827b047428a858d2be613da07dd4e9291a57a2072c7330a1e0dd206dd44d013a04ea063c70727f9016e91381812c2a03d4947402796a22d0c0138b4500b62d045a680678d5a505c50c405b969e009c5a287870eda1c8c3218b472c122cfc98e890311fa22e4903864f2566379c57140278c26170c3c387a3013a2ca43b687550ea61d345a7863f168e4ac459f931d120623f445188b90752481cb3d86710d8e192495983ff14322d0422c8019af6e54641fb400f8012003c79987590ece12747da400f8032003c3ac87671f69006624e800f801e00243b287670cee19f407d8f49026a019c00480fb1e9204d4063800f01ca00247a4800f0086040433b867d00223bdc08380991ee6514c7b7805b003201640d48515004e55f202dc67d0cee514c00084b523923d24008820f00861b8433c867b00ae4c6c1a5803725ea08dc5fe8aef088a06f47bc8c4106461584a544019800200247c084a500b601940208f7127ee098400c87bb10d62094aea80db053d03ee004800f027a03ec7c2413d801204040ab40c780120404063813d1f0a055e08481151dee3dcc18287ec827b003c063800901f74adc7c540c7801e002400084b50cee19f406380111dee041c7b9945323923d2410786770472313a063c0c70012003c072c02b100a3e2a063c0091e9204d400787650ece19dc33e80679f0a042408a8ef71ee6027c00895a528a60524180806700123dbc23e8f7104c2018c0328101074a5154a60881880cf55bc9744011808619f433d848e801f003c004801100ce199c32c8f8a80cf043c00486691f0900463ac87650c12003c00480c70022039407d80671e6619847a240fb9f12198480040e5800212d437486d90cbe15ca033c10d020600240318067000219dc33c866b1dee3dcc7c0847d094a17cc9fb84e11c123a3443a84c1114a1862008c0c7001e0434081810f0012000425a86e10dd21b642b78f851e823c147dd8ffd08fa362c2ca8067020200449af8f64818f003c0868103021e00240338001096a1ba436c81a90ade3e147a08f051f763ff42f8859d00223d941678f270bbe55fa008c5f1000219dc09a8213264e30dc2608c0a801f003c77381151db2002424f8ed2801f002476986611dd50026033800102160414004800f2b623b2c23e8ed700223b942528697018e3b3c0728ed1026a07ec07d84e12972561207dc0110bea3b92072c00100223b9425282cf1d9a081c2fa80cdacd6237a063c10b001e0024ad881051d9611f476b80111dca1a5c06680531bba031a066c0010cee19e402380e51569031e007810b00120414765847d1dae56c40088ee50d2e014c00087590eca1bac3b386770cf23b4406380450336033476f84351432104477082352b761814567820105a2312c072c6831da903360638045091a003c0858009020a3b2c23e8ed72b620044772869700020c7c76a868308f63b4437587670cee19e4770843703fe286462580ef0fde34da063c10b001e3b4400481051d9611f476b95b100223b9434b80530202000433b8679018e0c7c76a8683019a2ad407292c31dc207fc0bd8c4a819b003c0858009020a3b2c23e8ed71daa098400095b11d9a04c40ee80111dca1a5c252805b00ce010404780cd1dc207fc00c87bf10d6201caea84e10c7a070a066c0011daa1a0c76687670cee1d4411a83e11db60f5410083af17d1031e7688ecd03ba11f476b86eb0ece1d4476f8435019a031c770823507c251d41e88f1d04022b82063c679082207fc50c8ae30d2e03c40638ee4819b11f476b80530cf20394770841103fe24bc50c8ae325861a5c0be81a91dc9003e089800f0012000433e867728a63e7434181130cfa002433b9453001e3e741af847d1f5609840298043013e4b0c09680cd1fb6018c07d8819103e1fd409e8f41067a1234ad98f270762055a09ec06300ca0404a6040fb84c2019413f83012a85030e13080652bed003e082800f0cbe3c22013c1d925d100462c680c6801f) (q (ReplayFast.packedGroup 6 0x275ca8e8962803f066c03d8079003e01f403f81d913a227544e7877726fa240c47e889b108a22b41a589cd0712186422c845f12c624940aa94f32d9a5adc1ff89dd13ae060451183f327460aca30cc5f303361a4c4ea41d98be61be41a581d908ba1a1cafa8445125107661a581d913d61a5c22c846112d618645058a0926fa240c44d8c87125d186612d8a0926fa240c45c877725ae06c455b8a0f0f0e186234bc5f314121a4e9be975711f91a1e22e868683b317cc37c8a0508ba1a1cafa843903b11a26228832a8be717cc538468785ca55da31ac443236518660cd8079003e01f40c085d11d7e1e7c51193a307fe594a2f9c34b13f617cc47e9241240e066c4f2860b143e1e1ca04800d133a2a9c47d863f1515182e22e94108be7066c4f287770c1617cc4e2460b83362794023933d2442287c6f289fa8be7544c50f8721129916c60228047013a113c91a459d8c8e25a22a3c5470da915ce498815513d913d626084f48acf011c024870b0d2515865488a2510de269227ad221118e485226ec6b511720b7c3c3827b26a65e243599297254507660ec89ec89ab28e453f44d3817e055480f44d195761acc566449985ee4bd41cd92e105621e54a8b890c891f43d482381e322c1123637c87b288f7084c847442ba30e0ec48d04379a2ba50dc89e4323a1ee5c5c8b1431f808a010c4aa8dc1046f405487781df21bd07060ca910c833701f403d807900fe00860e0808d046e29dc18f8237033607040468323004229a431f8a64804300841bc432383360c7c07a8479038202341e4961f247e016c23d431f846e0704046831f295a0704046802103360c8c18f82370382023451f864914c90c7e11b81c114ee023211bc19b038202341e4961f046e0c7c23c81811472096c11d842b03b511ee51c81da88570084191d291296613da18fc1c1011a066c11b8a3908f20f24b0f80f5247e016c0ed4267808e01244464237838202340cd823704ce0c7c0108323147a18fc3248a2f14520de650d94b309f10c8e0e0808d04ce0c7c19194b306f210ac324848c88572b4c3528ac886f34c3c3248a4c864711dc0cd431fa9660de2133c23703820234023804904ce223451642678382023411b819b04ce1924a59804700920c7c347870b1451099e0238049111a28f211bc19b038202340108267085608dc29d94b32dd108dea59823715061ab45454237804213d4a598543008a0c8c52f8ac909b616fc56982370b46448c2ef861f23f10c8e3248a5114ba4df448196bd070e590c5038389064627ba215c47b08562abc53d8649149110ae215863f0c7a297a215c42b152d11eea59831f8042011c02496e90dba1a3a133c1c1011a52cc133831f06f218fc54e8aa30d4a2a9a215c64314850c7e0e0808d033652cc01084f914360c7c1bcca8314fe1a94545431f83820234a5982670c92123a133c47b159108de52f8543009216fc56985a323e9066e0e0808d033608dca598996846f1ab44ce419b8336070404683c92c3e08dc13380f906f2582418f8a290c9e28f21bcc3790c9e192c54b437994be1934521431f8ba20de4327893314ba0c7c0e98a070c6e117c0d986e908fa0e5c4f7431f86f2193c52e87050eee24cc2e887970f52011497a967f085610e43d7890710160c7c0aa89ef013a50149f9848f949a12363538a5088fb0e243bf870527110de66e9839706f22b621cbc797013a0e4c49a437992aa01145008dc114a6112c47e89072482202c18f92f5144e0dce0d9977f27850c7e0d881d303e211cc105820d2109099eb0f83c9038202340cd823700721cb429d8379063e1e5c2e8922304ce06c40e989551ba6246c56c967f245a1ddc3828439013a1ebc5008dc1120e0bac405930f03ea4aac05f89ca863f0de40cd853b2c3e0f240e0808d046e060c18f8a970b860dcc56c87770e0a0e5c31b81d32cfe11cc2158439284a1ebc564890512061e44467889b15a61c5423e874d013a24346e0829b2dfe178a23ec047009211f21cbd61f030614ec3d487530ed21d6c1cb872d0962197c2ca447d8d2211ee3538abc86e714ec02380490c6618bc3a9876915a60dcc56486910d4a2af21b9c37328490e5e236942486f30704046819b06ea28f4326826714590dd60218049072d0c7e326893d063e2a2c54886f90eee1eb4a598a8286e711cc0e9431f8c9a0864106845f1416544c9eb967f137a27cc21c86871521099e0cd853b0e5a587c1e481c1011a08dc02280432c12174491192e1244e06c40e9967f08e60dcc18f895106ea083422893d71392099c4fe437592a21e5c022804306ea130455d9703255627f4bde89c886eb254402280430092000488c906f289e055405f809d08a231ea18fc1c1011a066c11b961f07924b8491181d306ea0c7c4a34375acfe10e43bb92270f2e5824970922303620dcc38287af120e202c239804506ea07c40fa82430416083482090850a92446c32c858d2a550dd6b0492e1244606c41b9967f02aa0dd422789f886eb055421c87770e0a1ebc483880b081a488c0d88375017e07cc106834f00190dd622893d713690dceb3f8439147628dc498940f06e6055422789ec86e723f4483920710165f2a11bc1c1011a08dc53b864f147d08de0e0808d033608dc1e4961f14ee193453292e114de074c18fc40d0d5a003211bca770c9a) (ReplayFast.packedGroup 6 0x5b9a355c3cd30391a4e16295ec8d130c8499142938a920a4a2f9c44d08922cf22d8c4452ef116763e28855071253c4362841e82870ff41fa81432c79166600d81d10dca14ecba04555836615522b9c6d70dba16622b6c2090436450a2b0c197032a1e7a28ad2b12a6214d4b049387260e145428b92690ad219b438784e28a8f16cc99b8597294652da2a2c01b05f6476a1eac09d07a9135600d948725a5134601d810f0f9d0f3e01d81030f850f2e2c680f8869719243278c34863f54c4b15429382160a4a06dc1a701b50a6600d97511269099e37e82db06d20c320ecc02f0066076a0cdc45b08ba315a03fc18d02d901f642d92ff0f92242431486c30f6501ee24293b080f3006c02a932880931ddc9b4966080370d2c00d4047906a24143d94045a00a07a484040438de215ba00dc01b15a6010c52f8045120a22fc00d819b13d2011c02486b3157a099c3478a3d0e1a4bac1b489ca808b006c5698ad9008a1de414c89548087011400d8ad915a6076451383cb003629dc00d819b13d2076451382e50086011403f807d00f601e456c88fd2482504422d89ad087e0e2421281b104b6115c18f4043803625540cd89e903b2289c1728ad9008a10fc1c48043147a0f3c48188fd113622b49209201084a2abc0d8922314ee2a5c6e096b6879f006c56c8a5312a9010e02180490b6614c41e741d980362b4c0ec801b033627a41b3836909a2272a0ecc01b15b2066c4f4804500f601e4021804900fa01fc26a8a3d0b6614c40ec856f13961c2c22482db2442580498744d580362b4c02284d52a26006c5698ad90df21e840cd89e90e36011403c8043009201f41c289cb08920b6c9108fb123ae414c2a3890489ab006c56c819b13d211444e586ab12a9134602180470d1112ee37c9766874f082410d9136808b006c500403983d20774817401fa20641540f4919680370d2c00d89fd003e00e40cd8079008e01f41d389c9070a011451091c4874f006c5668047009212ea022c043008e412c02290f90036125c99a9184803f00e400d8acd003e1c941b3836913925acc21c845112a2289422e82e507120dd43db873710860e9c1db403980362b340cd8079008e012403e8039070a12ee35996fb15750f3e387856e8073006c566801f079e0da44e496b308a200e21e7c3cf00362b3400f87870976236c46c8831240e5574a04845d134a0d2c512856113fa544c31f895113922ab4bee972b147512ee26a801b159a007c39287a3008e012439a84d104ce1a3c25d8a3b0e1a15242a289c91f6e4f6226ac01b159a1bec37e8a3b13925acc0ec80398072289225dc4bb14e61db444c87350d5a099c5628a3b0a924bac52e93e3282e2a4225dc04700921a421e7c01b12a2006c566801f008a010c02384bb09aa125424d83cf13fa0ec41d7905e89ab006c02184d506d22724b59845108aa124423f8a2513fa11741d7906089ab006c0228043008e13541959053139211045108a250acf027491a44d58036010c2489051075e0d2c4fe44bb80362b3400f801b008a010c26a9015097628942d889fd14420eac4e4901309365aca25dc043008a405400d804708ba10f480b84bb13f9135600d80450086125423f9011202e0da422e89c908a228921d3c15514e50dd61c4947c80731e1c21c801f003651f41c4845513f9007e0cd89e70037066c2f9801f00361acc13389de803700e42d88039003e17cc1ba85732c06159c00d8267153a264431f84d48037159c00f8049008617cc37c871706ea0da41d39295120a22fc39a85a10ada066c03c801b03f2193c07b86472d2229222b3c3750be61c5c1b4801f074e00e431c85668ae717cc38b837506d2007c1d380390ace15cc31c89f48ae700e40cd863f13e623ec2ce45678df2010c0248569276e168439a88db0f8a545494e4375803e00e40ec8567137e15cc4de864906ea26e22b9c01f007207642b39609137d159e00f803903b2066c31f89bd11f6191c4ad40398be615cc37c80390ace13743598a108acf00e41a5807b00f201f403f89eb13e21c8449644dd887e1a1a01cc039003e066c023804913661c3c26e868f13bd137635985f2807317cc37c819b0072159c48b89d5139e110cbb68905120620d41a589cd0ae613744ef457384ce007a2b3c01f074e17cc0238049267a0d2c4f59603111a28421d3c76d0eee1dd42b38a6a83b3010c02382f108a254e200fc5f3003e076434984610d6a1ddc3d1819b00f601e4022804700fa01fc36386bf12e627b4a898a39136e0e14516857306d22874910878f0b86440478a90f91206124447383a721fd1b1e2d8801e8d7f17cc00f81d90d6a4df448288bf106a1be438b87a3033601ec03c804900fa01fc35f9513070a248c16d8369143a1cd418885450a923edc36a46bf8be6007c0ec86b526fa241441a807b00f201f403f86bf2a2626d416d8369143a5a9235fc5f3003e076434984610d6a4df4482883502aa5f7435f951312b51afe2f9801f03b21ad49be8903113628e4a8996b713791ad60238a2b1bca544c4f889bb12721aae9108697abfe5f72349c5f30c331dbc0fbd3ad2ab907662f9819b13a227549be88fd240e557400f85b1003e0e6c0cd89d113aa4df44e68459120e202c481889b00f601e4022804300fa01fca8989b3124a287405f8155203e07dcb5b863b041a))) (q (ReplayFast.packedGroup 6 0x50ea524c5012c4d290e0c98197033243b251fc02b02f603da51ec0a7015a0d8251dc565292928e628396ef0b5528de09f963c946b1e84bb54a2f810e5f22516d2cf1d2928ae870915d03d240d2514c1bd1801289ea7b8c04944b078c0ef90f09447288c80d8113201d288e087810b21e5288602a805707e50906a9a8241047604640464a1f910a4ae2349c1950d2528762dc85b70119167e36e86d700a601642cf4a1b8ef61dfc6c64a11ac0a191c3278b6693eb18fc3218b649383270482191ab03de43c24e0c9c103d627d21c2c08501160e12507c041007e00ec8264a0ba7462862504d1a323160ebc8784a0799ae11845ee4a0588b63392500c45d08be2f324fbc43d06e90a666658299190a2c1c6648ca90e4227da4e0d46522210a6666589c1053232c431f8cbb130619345dd49f798ce27dc66349fd88ba1f824fdd26f07a927e6172845d084527de35694b319890a664378bbb0f2e0e6c4e086470c9e32ec64e92230f060a62218c3a3038a10c24fad0f103da405a4f9c4c126624fea470c7a525351d2e16d88e089331dfc1c4874a86cb1cac17b847305624bd424c9657014e0d924f8d6e908f21bc429e82ab2a2d279615889e493df1c7438b93e493db00ec08692ec93d70134a53850326c127a637d88bf2d5e1b522cec43f0b39166617b92f508e608cc2cc49e787260f42072c2c701c92796394946709de03d423c836505f20bd44ce803702f65b824f0c1bd23e5277e3a4842093bb553c2a345b1837a16c24ebc5252a1e4c724eac14b07fe0f4a12cc0eb04b208fa4e8c2cb2df9273ea3d825501e226724e6c897133903be23c818124ee0ac4395942509e2267407797a4808f1c14226804724351c263848835110a02fc92349cb8f4a605a4e4c03b0082418c3ce9074938f1c2c3d586f305fa5b6401b425f8ef2097a4a2c779128920e637e8838938b1ddc463938b2529270e05081d2937f14642df4739807e00f439c48898e0a22244ded2bb0f5d1c9e37f87272675153e01d80410a461bec2d1854e932b11142aa4945807e00f421f97b4861f0c3c5614919807e01043be8684918f1714b78430f861e270c3838945089a00ec01f89cb0f5e241441a831305b6278416f8a19120e202c01e970103e91ce644d88452de21d241db4727918e1ce2187c9452a262864187803f008200f472f8ab329ea27dc3bc838904bd0c3e5638919146a1c144ca830f149e278439386431542492c50c82e5137925ae387896a937b11744e391b292330c3c3978ac70e1e265448c8041000226f4550896b8f5214d431c945912d526564ca830f149e193c56349bd861e190c527488980760104b514739807e01043ba8684861f2b0418789bd0e710c3e4a28889146a0c3c55086f90076010401e87b31206241c44d880b03ea06c4a3b8a6d0b821ddc2f349bd911228d41878aa1007e010421c89c714320bc44a2844b13ee397c1ca8ab325c61c34a7c4889911228644e380410002222450c89c515421ea437c89bd138653844df89e0937b00ec01f84431391222644489cd120a272c4de929c939b272c41a88c90a621be40208001007e1a14559870b1142278441c8889aa26270a41cc03b007e5f4239cc9bd13850c3e4e28a190df200ec01f80410a4a154c4408889110a22b441c8905139a4c7421c87390ef218a44fb81b1072a5a5421a89c305b20bdc187836913c127164e389c4939b1ebc4e5c77714d9271e2228944938b2b0437c803b007e27144f089c71386272616f8313106a2414a168a6c938f2b1c32384711329271637c89bf8d0e2b1a4dec44d128926ee108818b124658d492f401b8036377206cc01b01b1219e00d88669373006cb2444538036114a46bc01b11ad26de00d978a8d47006c35149b580365f7a4d9c01b2d1d269600d94de933b006ca4349978036490a4c9c01b2c45264600d97349317006cb944983803654ca4bec01b2ced25de00d922892e7006cb22496b80365b2a4b4c01b2a5d16f600d85bc8733006c1cc4963803647624adc01b28f1255600d926292a3006c8ee48ff803623fa4a6c01b2ac9252600d93f4928f006ca2e493d80364d6a1bfc01b06fd24e600d935c926b006c90c438180360e02499c01b240514f600d853c9263006c9634533803614ca47ac01b11e924be00d92c29203006c480492d8036498201bc01b006d023600d808c92571eac3d481d68fa706343e9492988ce074a492c33105e60bc40e941278036049a28ec01b0a3a4c02491c18b02d5246e2258cee922f143475d490d8ef6376a47dc777261123a637d96f69033027440c48e38f4a4cb202dc47900b5237e1ca8cfe91ab1dc4a4d43038d8a0c0a452c7a51b7d195604e86548a8b02b42a247618ec2036a450c7ab2769224e3bc91ce911b1dc49f145b58a6216d243cc77b1b5d213e3808d508fdb1dfc3f648478eee4eea1e5c11d079505d61a68174893311cc24c47df856e1f7a2e9c5d32f89038608180e0873f0e7cb9e4831813a4f02414c09d23a10f4604e83d087af02741eb43d3813a0f4a3c1c09d0f051d0e112953686fb11b41be82a706b5149e3a18526903f0bb4bc14819872656fa402c09d2b811fd615f95fc8fe31ddc90447ef8f425c3a3f6c38929e51fa63bf94348fc31de447147158f4a4932363c6dd25f51afe3d296e2802b063400a46b58df6) (q (ReplayFast.packedGroup 6 0x3cc679891389e971be48a4848c9e87085c85840cd8a02033277cc2a907e52b660f490568eff129427f84e088f71dfc23d820715b13bd677a8f4b042e3be277ac20104163bd279dc2c305922a441ec91c293333cec7a582191ef91d3e4d7874f13313d0609f943a9bbb41146ee919a9e7f26741fb41438ed2050a537d0ad2d3907060c781c08eff06c453747398efe1ce228ac6390a290f3e02583ce8697190c1a54f3d856e518a136c0a904d915d60c385749db3047c76c4197831e065a68cc2b729091d863ad87608037014c00d45d38a72174a293c7410a4d1c9e38d96ba85d71c9c175497388be3462239c47312e5039608a80e4860b1de418249a5813a2692351c7930d453cee100820d1ebd3cd67c682011ed93bf67978efd1f19066e0cd8a18874f42fc1d39091040a42aa798c2070416427a795c1df1dd53c9e10590a69e4b5aac8cb4f238222044c8f14f198f661ddcbc7460fa73e58fc3074f1588fe4b5a788c46f047d379e37486e10b352b3e5678de68007000cac2431d8eb21d5c18e92529e1b14c41514bfd8ec61d9c06d426d86a609b25e9cc4f18a22ff426e8bd293eb3c344fa8b670c922e02786cb8b172a18f45b84711ac561c44ad24ef19de24602784c99d2e753c0e8ab873322bd3bf60ee8f6c958f2b1c8d24e199dfa386487b81e121cd386677e81eb1c313bf688b91b103ba45da2b9cfe303c23db22b5c5310ae615aa778c73322d53ba62448a2107013b9e9918cfe8757445c88783ab21f93b962188a3302c539e673c82989dc73b8c100820722653b8e8b18213228d3b86816821320453b7e13882669db704749bb4ed9ab1a533273bce7723f53b5637c86fb16bd29262bd8a4895673b545594ed78a4a012276ac2072d253b4689c82071b1d39de2c290ca9bb7376c0ef81dd2025332e66590e31cee457a665cccb1cee077c80d4ccb999643ca538c001263e29c427f8ff49d6f47c40f591268de73adc8da431d8e1e0c743794bbb97de2eb42218bdc807300e4944420f841e4ce204fc05329c6027c5dd4ecf83c607948364aa78e1e0cc21bcc379154d3b362d18b6e9b7f56ac1c096849b5f36fc6d791b09d9700bcaa84a7783be41e2191ca7706453afeacf8f269d770d341f94eb7a0e207a488d4dd39d6e374c80881ed22013ade8ca903d03de43aa73cc6a516113776183918c9ba707a40f5905280871b7c0214dbf9b7e41b40ef91769b7f07846df48539ba6214c56449fb93f65e9a01ccddd0072077c8084e7783ba07a481b4cc99992422a739c6d90dd215aa53fd53f086229fa72fc9bb23bd38de1c983d29c3f55149c883f497771d9c3b28bba9c3307948b1421bac56086a56bc08b15ad37d604280810c3d2b5e043861e956b2ad41038ad69bcf0b2416382c323852c1e58391be94ef4cfc87381df203d214e0f79044846f214c11b8a772e9643626eec03921b5376e81881e921b9374e0f581ed203537063998c669b7f07b481d4dafa092079c8b14d8fa05607a486b4333a28e46dc1089162864b1b643758332862f0c5c19286f29b1b1b6437583309b17465439991ac9b131b749e64d518dae5e5267fcd5119fe43da6a8d6a103da07ac80f4cffad364122677c6b30d5a3862665c1e3208933260f4900a998f0e4c1ea4cc587e655146584cbb8e2e48ca658ca212ada0232654cbaf087e2f02215c42b21d243b41d590ee993b083410590c6990b1be437e97fa94132824110933321512b4e3bc929c91a700f4020803b203109aeb33826b15a50f6e1ed876b0dd6234a55fcc8502222afa642cabf022a04348224c67a32e087c89b4ab58e662ad2539c2071e7525c635986ad1895234e1b088d2843729cc10d454f92e2153c4ba4be9858a0ae48c84bbb829224ba55ac20115692c1e399919e95b3082c8464acd8226143c98f4ab5840e44c2538c04102262b321bcc1111569086e1bc8a712142086c8944ac9959243ca553caa715692b5e100912a954f04545534ad38cfa1daa567c2b52ab22a42566c507263d2b2639990ea958f1ccc8c94ac580ae0b34046442b88560eb41d791888383290c0e04ac3a23608148694ac180ae0232539ca7114e60824102908c957f2afc085811320b12afe81e810f2335040e55f8ac102052af655e90b49583043c08490028207411408190b4957f042c089810520112af62b691b49577014c08b808c956b51b4a3490c0956742ac10e9136956343cc869820321112abe076812a955b1cacb844aab8ede275a551c18f15452a9e08390b48a270164289808c8493063c12447d3809a1f4a551c193030e45120cbc189032e4352550caa121ea19ac8924aa18cd2199487949bb826a26ea54fc49124552a763b1875707ed15be36c86e90add2a5e82381e722c12a4616382c9057a472a425c2c12a0a212442587fb1036575c0b54a8b9a9a35fc22e8cda9507061c92795d894ff4f6c01b499187362642429c23703da214a53dd53f08d6534253bc1e503ce403a11bd033046d29ce897915d04064292538ca71042a07fc108908e94e30de40fe81fb212d29be100847b94de085c23d4a6fa14208748944a6da54e05545e64a6b8fa21f9cb184a69a82e2dc220fc44305be1c1c739841e94cb0abc34f4a5f8efe50a252ec09d0cf21e54a504a5185da293e33b870d0de518d616f8634949b1c1cafc4a4b8272) (ReplayFast.packedGroup 6 0x23f4903955d120621144828795141a36ac19c86951b390ce645f88850e2e1bdc35a92b925d6371c25a8c8127be5da4b7d8a8b19d609c42258339163e1d1c3f7413b8f2a096c237965b02761a564c58515055e1a8209dc4450df21a1c34a87b511fa481c48188b9120a22fc44287771106287c37b86b525724bac44484bd058e52cc4ec8c651a4a04ec9ef87872aba5e245454a1fa96633f2441c6f9088a1a1ca598d088d2b1be468a8e290ede5da493b87af194a14544828a1f1bf1011e237804686d736144fb8d3282771be429185a325d64ae42a880bb26e9011e12d8679008e0dac04e86951cb62b6c763879507265e9c203947b055e0ac46a4863d1d661ea452e813b08a6404c3158cd5047a0da418f8ca900711a56bf1878f04b6192472b87952f4e101c38b829b0562344422e92b3122620ec95088d106ce48ec650436b808e096c1b58e5b1bda354c6cb8ec7288a3a043c587151d66184c1c484ab10ae220c34a97752966352234ac1b12a6208ec71395bd0a461bec2d1855103be2a821b5c0472fc6011c324878f1ad210f41c494b31b79011e1b58c61008e36dc6f5863d02ea3762023c09d0d2a39fc3ca839311ca5e9c20397712b7a0ac4809890307aa351c669889b04e249bc1729739008e1c2c712469598fe1a5431e879507262394bd3840702ea56f48098e712e4a330c1ea87b505ca0da41388905106a4f820bac25b2cb61ea43ca88e52f4e101c52e95bd055e0ac480985d708a6265c11e955302ea00e432f8733199531fe2228e331cb21e541c988e52f4e101c3da95bd0562404c48283d51a26328c41a8ede98c3318463f86490c7e36b263fc64904b6596c3ca839311ca5e9c20395bd055e0ac480983d51316339c63f82711b320b6c0234c6199f218fc3248e431c5e1c846304cf9888a1be4343863f0c92318480c904c98c3096cb2d879507262394bd384072b7a0abc158901307aa262c630827119f236ce16f80469907320c1478dd09a1f32fc9ef8ea286d7343c1b58d571b8637ac225905686d7343c2228d4b06d636a673f85a59b421754bb8436b888a1be431e836b28c2361c82a8e7086d711143b7929d120622e438c86f91b5227fc5018d750c26170cb3d8f190d761ae40a894b32bf633942d2836b1e9536a6222876f253a23f4920890311360e24643825b29663484bba81b1047608f4a9895bd2aa6380c19185a30cbe332a6a5cd6b1c66415c72c4d0f9a1e352c324904a9a9719246a58da920ae36ca687c78f0c7e343c82894b32099415e37c85c320ab05543098f189a1f415432484450f1e359c7178d0f0b86055430992772ed23c6428a8c92a0ab11143b786f9253a1a1c4818649113652cc6838c8719b1414e0aa93129a1f359c4fb8d0ea0a311144fb86870df2360a826c6491a1536f672d947d1a211dd63bb87751b79412e22584451a95411e2259041888a353a470c52511c140f62f885ed22a5277e4ef96d690c31eec43049cd88ba273281bc4b5271d40d695c8885120a1232819c0b904a140beb3a83fc88eb11d44b4c1cd2a6a25a245bc3890ee622da816c2df243522de3d388b6a037172cbfa50198f2a405e15897a693f31174bdc89f8946b1de451a50158f421ddc2e193d12ee1404e22a8818a0175864bdb82af09de265a6edcddb201540461388046a01f49bc6634a77a37e29dc8c04a2bab663de23dac4450df21ed2512ca2b144a410c0ee9016a00b1d943ac9004a01743b481f81e322b12736bac921d13f114d6b2d89cc8547146c3d485350546607c3159341133940163b3894d26893c368b9911103c6419a765c43708ad15ae2b58ecb1e193ff63d486dd0dca14d4b0b4ff7a2b6084c89d4ff58be217b48a04ff39f9a457410f91289fe342bc10b915a9fdf288479f4fed832e2a8c87a4fe9891a503c6174f3b858e3cea2b7c001096a15ba7f2ca5105da559a496c519273d0c6e496831a97770134025909c887710ec5dd4fdb8b2a525c2cb4fd5879600bc2644fcd8426086489e4ca982ea5e9a21dcca9087611246014283880e0a0c4f34fcb945e1282190c32109413f263bc83890f9513d627a8ba8862f0c5cad24fc788ba49ca7e2cb4f167610ec5864fbf969a2e942218b0a8fe71d343f94fbb8df21bf45864fb9949a2c0a7dbcba90be62c3a6dac43d1b693ed6a228d57088a365a7d6c72d14a13eaea8989c29f534f2c59c8ba5087e2d327d3c12329293d762218c049e9f3d747a741af835e023204bc097012a1b527d1c09d29413e864ce95209adf1ddc3ba87791add3e7e20388189f3b101c2504f9babce117c2308b129f3300b49f544f589ea2dfa7c8c78716322cbc5a1843f06e93e3e2058409011931c62268c709f03110c2248b2899eb3e04601846119e93e0622f92a49ecb2c94bf88cf49267073449943cf8fc60f3a776cf8d03be3bb26c7cd8f228d332666490b89ebb3d9422f8f5c9eff11e41f9433386663dfc10281fb22f13dfe89981ff22a13df67be919f021a41227bec111021641727bac45b0fc1364e6f48d9306ea35127b8c7730ee235ca7b7c05300b2165a7b4c2af006d3d96600845d17ad27364e683f69ec72d0c58c8a4d160113d65878b3d16c213d45ce4f61805a5efa406c38903e2202440692411212502a7aec46119e53d566f4845d1a893d3e6f58c5b08b6351a7a6c6f90d0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c472876f08de096cb2d87170df21e8494e89051206226c4228a1f0fd237146dc8d4d0b8a05549c786b31e3212d46e3861105b21e5420589cf297a09544c5853909650b6625a815511ca096c2bb816711123c6c8f68f1f21de197c31d91130a861c2c932811314720b6425386d4911323943ca846f04b6596c248845713b22a7c44483f493b31d541c38a1527791fa631f8d4f190e36ea3dac5952a9a13a44c580eb1f1d1e463ca87b48baf372c31f8dd48b4f011c2eb82ff0b4e149c22287a10fd22b546a38ec315a239fc17286710f225dc480a84db120a240c1c38d95106a226c45c809d080e5adc446967b0296054425a86a70d621abc1ea8ebd2bf609c414796f319264a5c66947e993b2240c44d87ef0fd216c4b5b888d0d5a1acc0aa84b51d724fb46c847ef8d5a350a3f4c9d91206226c4828835088a0b942d896b70d5a1acc0aa8e212fb2600a2d8c6ad1cf5169e17f85a70b621fba17fc2ff0fd116c62d384450df21a1c4f187e90b61278e17f8a0c8b4f11bc12d965b088a1e843c789e305fe0a8c2d3876f13e234fc68e8d030ce21a9c2e186130e0a405426d8d390f5a3c641c3841719c24f7c0a5840707aa404463549f1888a1a1c39096a693c71fa44f845a7888a1be4343846f04b6596c17f82a318c624144818885117e226c45c86ad061e278c68d8d010c265adc446967b0d6605440aa84b5097a0b24afd8d3719be4efc08085a7017623a406996c7208916c64f88a551a5216c47434a55888a1be43438a0d8d5a349a4f8c4450f1e18fc4f88ea91a621a9c5268d0f20a127c637c86870d9d1fa6237825b0f97596cb23979903b204fc4f846cf8d5a34ba2ebc25b11ca1fa42eb8da91d39175e3ca87b508de11144ec88fd24821b3c6968d7f07125dd40d881bd0bae3a2a367c9d9120622e444d945f0e521e54237965b0d9e27fc6ba8a032d6e59ec0a882c90d72586434e95fb055213bc2748101139e0232367c9d911fa4904481889b0df21e543da8445071228343e597750d9e34843c59014941b06c40de85d7190e39c22ebd4770bae28323f4c8e50f2a1ed4237825b2cb611143b78a550fde1be494e86871206345466d88450f0e1c541c487e91a460ffcbdb84ef1316273c29a823d29ca265a52ac8e50f2a1ed4237825b2cb611143c7863f14aa296468e8ce10b86184c0aa8a651a620a8c6814a658e0a3c6252cc72113ee35c252ac76f0c7e1e543da84450df24a7434389031136287c68b8c8719b9287e3ca846f2cb65edc277900b141b1ca43ca965b28ee08f42ec80f114ca00da4f2c78713ed262e07580f10f2a11bc27784e9139e3c24154808c91cb1e54237825b2cb60e4cbd388e528f6222615782a9143a05ec29e88d68fdf34a43908e628f6b2ab44f242ff88f230342ec85d705fe52cc4f845b18ede0b9422e85b08f1b1e1cbac44db8712414a137d38b1119011e02384db04de149e74e86ad1d3109be26d804704de3a5c3568e9a8547262c01692b10eca1d6c3a995310c72096c23794bd054a16f43368df50546187a137c4db008e09bc34a86ad0f6909be13786f51b9509be1378a89151a38ec74a8e632ee21c8448288fd1a52481c967878d0712149c6bd87070dfe32d4a7a8e8e8f1b5dc448287230f1a1c8469489030ede19c45468a89088a1e8ca0685c10b8e17249588e0b0fde44fc35382e905ce32d474787c129ea20846bd81552a0e097c1fcc2c904fd09be65d86ad088a1be43438e39150e349c3c3876f253a4e4c482890308b2221445f8845117239844448e092562262ca9887690eb60aac13783f92f4e09c41ff88931af122263c3830f150a1be429185a30dee1ad495c92eb0aa23a3425a84bd19661aec05d9375277e5e246bc46959d0a190c71c44db808e1a5426d871f9d8a1ab476344db808e1a544448e591d86136c3c88deb1cfe170cbb88613120a240c46788a311721c7c2fb967b053605a41ff846f07e5222637a86ad11112766222848c9113111444486f90ede1ebc4828903110a226c73d888d2d6e1acc25a81551d723644c0193ed25723882444c6ad1ca91a5634a88890c92395a444c0470d2a19243568e528d2b011c34a88890c7e22963248e42911318fc32488838d5a390234ac0470d2a003437ac6ad14311a5634a86490de9216648787c528651bd6222878f0f46394433886a71c9638bc2e197710c264054482890311fa0ea41c38835113622e49038d672d6e2234b3d92cf013a052c0a8850b0d62105cb9c86f51ace295452c840727be57ec64f83d5109309c494b46958c921ab4222878f03f21dbc94e89031136228c45c8e2d0b86184c446967b2d6e1aec35c815102aa04ee54184050bee212425295dc808f011c09d86951d3a3a7c6e78e3f1d161be422281bd0a5250cc48288fd115a18a43a288a5296634b234ad30b0d2a1ed674386a18c8638ea34ac6951b8a190c6d546958df211143438339a96605d668486431a4504ee09d8e9d1d3e373c71f876f1cce0ce46bf846f02e90ce63ca86f9088a1ebc4818845120a221454d838902aa1fb41db83ff04e20ce470792b1131654c43b482af07f10ce637b86b525723a4c25a96fb197104ee09d8e9b1b9a1e1c3ca8a931c7a11bc34a87951c1a1bec703845d05ca27dc42c8d7d08723e7a09dc13b1b96398c3909500827704ec3b78db9252a) (ReplayFast.packedGroup 6 0x290464c87170f0e38a42e2938f02aa3c64bc48509054a05d4a5986ad1c710a962468905106a0da40d682671e9602e413b967c854712d446a41a5834a096466084471b090966226844b18ed06969a781a51aee3a2471a8e8b195e3a1c3568e8506722b4c48288bf106a1c6437c82db04ce0da4b0182710e6a3a0c2bc870b0daa1a3c72e8745206d069621181a51d66361c37c8eb31ce2518482a41a58c9239146b18ad31206226c6438e2a81d7011ca8981a527ae4b6412781b101d60bfc18e8317085a190c74f844d197103ae16c80eb04b21924759844d19850966722844d193503ae21180eb054a41343248c851be6326c3d995ff2fb50696023951308d6096c151975d04b210cc11b8ee5034a3f2a12cc25b08d6544cbe189830872096416e8e9f1c7e3a746bf8e0f19724af456942dd85fe1a8497a831684b3125421c825b08d65f0c4c18259055b18fc31e8d4b1cb509662118259070628c41b542a3808e544c23581f9036207140e481cd055a54fc18f82ff054600dc25182dd085a11e42268643197111e66be8447196d10b671e844d19310bfe7448caf089a0bfa18fc1b105b2544c0e6831f085a3acc2f98cc2885b073498586490896358a18fd513039a108c0e6831f07073acc7238e17206a330a18fc1cd2cfe0daa156c047085a125421c9513039a06c423581f9063e0e0c17f82dd0b9a12643508317055a11e224cce9f1556383a23cc6ad0d290e0e16c838308472294758438384b20ab41b580eb9a6a391c70b80eb19850dae152904d0c9232146f98d6319361a5c3d9431f808e11ac12d965b0872544cb2081cd039207140d881f9006e128c16e95930c760c7c16cc63f0c7a0b6472d431f863e192470b8d871ce2134c661431f9be6358c71584d319350b7617f82dd063b1a8474e42dd990a0b74170d30b1d3d0b763d98905110a0b7471f8e0f257232e216ec7b3120622e448288bf110a1dbc38b86430f0e35846f88a45148232644eb80bf0e8a173c48d89cb11d2158412882dd05c25e5a18bcc85062e38f46958e0d01d632da18bc7b3120a20d418b8d2d1c1e5f6c65c43178c8605d46f897db19310bfe7448e35195e381481a8e8684b31ab412c42d98ede172c31e863f13ae37da152ccc11a6639140758e148547291c3218a9a84b339043248eac84af043cb3e41cb8f2211e20d6c6fd06d20b6c18841778ce2136a0b7d7dd106e4ae2075c5a30e95011e16c80eb008e37b40b78a190d5a37a20b7cdcd04b6287c31f8dd681d7011c075879105fd03ae02380eb0b660b64253825b008e03ac32f96eb244a494423781c703961d6ca5e965b006e0a9450e40eb84b6011c16c8177035a03ac38f845d0b4d03ae237804705b205dc25381ad01d615bc0b7865b04ae495c99b882f0dc603c412c81db028e04e41c189c084b308ecade8a2484af5d3c385968c82df52dc2b49257266d03ae23784a7035a02cc12b82592b4a03ac99b871302de352474f8eb31d021e2c0de87150546102c6cb416f82de06f43f4416fa6924acc4878855115e05bc205836b0c7e16446be416f887211544ef836a81d71c7c23782590b261364ad280b30a6215dc0fc934901d608ec0b4817b002205bc20584ad06d60c5c0de8f5e82df4d2424a8455093206f41b540eb8b26569407580f10a6211bc2bb81f93046076411781db09f2022c0b7920f07e61d343ab831d0936101ca4485d72d724f2a12cc23f047a05ecb6842579bea2b5c32d82590a36005c55d965504ae608c15942598e2215aa0d6cf6f0e52129cb4893370b6a14e20bbc25b008e0b640d6846f02ee1ed418f4177808e0b640bb846f0cda18e40d687a91ede2534315825908461ed638f8f5508ba216a211d49508460e0e24a83831111108e20587ca87070b940d884390922108c97f89150706115c7d187852eb21c7a1c1c43908aa564c37983831d8e4d246c943838e6647843ce91d284b311bc2bb81f9010a020c04080eb2c5e096452b801709b213e40b480350f6a5ff41c193eb0d1e5a323dac1b1016636fcb2084990f6a22266a2885b8d5a35023dac45d0e3d1266256843908aa0a8c6a48d2b1a3e126467144ad881612841ff85d7087a35cc2568d7c8baf47548f491e723561ccc48b42a385ca10e422a842310b64bfc405891503ea354c9a49758835b14ec7b787290f6905de0bb88891ede0a8c0bb8df50cb65bac9129251292a57c43b4875b2aa233fc2cb822f153d05de29d8f6f0e521e54b39954d0b2a05dc0d680f109de3e842eb48898cba5bac92882252aa2165a18fc23d047656f418f8a248f975254ac989c08e9310f42208c7a8baf265c480447988f21f2a29cc4e91f1e262a253c5d705ca129c3f481bd0a723b1c74f8ec51c4e1c6c37d85cb0ce2238229cd347269211740de82e50a724acc203890f115e21544f08fc708461d2421c97f513ce388c64a828f0d6638723f4ceaf0d5a3aaa253c4a70baf35242d3cd2b0c7e34ca253c8e5094e14e40de8e9f1c4e365c3c585cb2036511445b45398f0e27dc31f8d7c894f3acc7448d850f1e27da12bc17704ae08ea16cc0470b4e1dbc16c8deb1b9e370c37c92930d5a240c50c889b2d6e05544728d5685b3169c16c800d0bad0b662d382d90de9102e20384a113ce38dc16895bd2dfa0fca16cc25b008e239416c844b1a9a18fc50f904685b3)) (q (ReplayFast.packedGroup 6 0x262e399801e907f1ccc1d3456d8de62ac42b68abd03d240222d3c50109be4e642d745918b2242ba23ccfb50b4e11e23a4c44b088a2f722d3c45d19ea112c503437786ee4a3441f881d00a2012c00585a70e92421a4a6c6790f5214eca1e46958272270a0f6c695152e07b40f09038928f49a427b491788da573248acf171ee607747a848f38ece2a7a43bc76910ed23a62578c5b17ae2fb44fb8c0091cb29fc0e4803691ab1e1ca2b879e915f441456c91988ac315848ce462383021e5c43796153046128a2c9c6230b251c469249593289a059c0448710914b1e5c79f47cba22641a40f491ac891f1f2c2474891912207b40f090209123408c0f3912891134bc48f54837a3ca45c40f390648e3f11fc6d747118ba2181c304879311e516ee38885bb207d1c460f081ed2061188e31181eb2d2d18362c08a388b77079c8ac456988fe3b2a0cbc19711490c5e2eb879d062d158688381e920b514e63748ffc89e7412c6da8560895f03ac09e825b095e49fc928959309e633fc248847f115d13ce12d80eb027a582441b962b1e2112be09e860d01d5128e3038059128d0e062b496830e225a421acc74d0ea618220bed06d0a7245da09ec25b02fa0e0425180eb0cca16ec6d78e19249215e4abe823b0472181c3ab87932b4a58ac257813d06b2500a0bed59301d6128c2dd838119fe19940be846b0e3d05f67d396d103b205f4279471facb61c7a2ddc0eb07021244332847f0d8113ce33285b30b76181c27984f68fff46dc0ef90728be741ec0ef91c087030e0407584a30cda51341918cff092211fc2f9845111a917ce075866d289a17cc67f438181d6128c336944d0ffe0e0424a8e18870319b430d861d26461224b2d83808007013440788130ff6000c3e8481791ca39da3ffc0eb094619b4a2687ff1e2a38623ffc46f11d203ac251866d0c3a186ca2685eb03f2128448a886f2da22224096817d022e58ac55d854305a6588417695530aee245c79187ff2d0e3ada3ffc89110fe1ffc40b958504a2063c86b4917a3622c1c9e54915ab4a21bc44448e981d61244a5597aa91cb15ec2c090c891c3060478848d583b222be0c087970a691a86b2d81810f2e1a82452caa31fda06348664889847e08f40be96d08faf143c288850b23ed1b3e36791a489471ed425147cb8f9640740ef90e48f9707a40ee90388e971f5c9e584330f3a164a367c79d237907060e08a430e9513ce30380590f2613cc3e597ee8d43225c36744a381d6060444444338d4246ba216c433085a128a444c46f11111a568d7869522e9222632d80eb0c0e0164331889704761e5c36746978d2e44ea360c7970d8120de0c080ea8faf3c0c56481e51b151c7e3cb871e8f97028436747b590de03aa3a5d1a70322065487a4749a9d242ea38fc0a110de1b3a2ebc5d7235d1b3ec11894702fa076a360c18128b64aa2350d75f22e91a5e86781e920491a560ef906a8c4743740f090ec8be721bc22b45d7a22a07a483545cb91fa4904bbb86f48b4f014402590c28b2745b488581dd2341164684181dd214515e60b38165289a53b22b5d53f304515868258d688a73078c88b452784f61c0c18944adab2605942ec9230894f0da47a544a3888a31c224cc4d92f6d11e67b2844b088a335a156c2ad08f110ce21687491aa910b6223843d0896322a16cc2d90be6112c63e4429a96639aa211c0bf02aa184c80e4383a33e45ac0ef905c862f417ca7591a084830c8c214934281d7011c96580ea82eb02cc0d640eb81d6011c0ba831708d625a412087e9070618fc3568e96870718fc74d431f8e1602ccba7431784821c7a170d3f914a50a8e08785aa82eb03ac02381f9062e0ce418f8175054618fc6bd86ad1af10a8e4f7863f2a261e1c1518a0d1a510a8e9ea89071016240c45c89050ef2112c3d082a31d2a2a245468cb50ce21c1c16d86d50a5e14b43118627281a398c1c6838b02aa5e243dc81f503e2203c81942a38d5a1be49ea89031136241445f8835089615dc1878cb3150a0da4b0197dd04ce06b439a8e8d1c121aec35c8271021e1c2c347967d054639820bac04706720c7c23589692a2609641b581751b061ab46c0417593de05d4481889b05c21ab47438c871cd90c462e1938e85c305d4481889b120a22fc41a8577061e3aa45528cbd0df20b6c1b496032fba0c449f082e10e6a3a84059810f05861ae42d9870b2e9e59f41518e6a86d71b3c698433988d64abc24a9216863f011c2358969063e544c19c8d910d5a365219cc52706721fbc6a343398b964f54481889b120a20d419c86ad1b425adc73f433988963b0c66786f92c06099cbed8eb904e23884385868f206e39ea18fceb1063b1ab4756431781d6011c120c46b04b6596c1cd879528f61e5496e97b72c320bfc27482a9038a05ec12042ff8f2a5edcb0c84ef1ed10b863b7929d120a1ab441a8e11197a5f6c69742dd8ede4a52156c44b089a31d20d2c9070ef24dfc36087d682eb48845698cbe81d7011c965804701d65caca8981a502ea0ab416c863f08f10b666cb844719a90ab6226844b18fa190c6394175808e544c075972b034a0ab4170831d008e5cac235825b0df2123447e88ad02ea190c6bf8e6730164e3cb5a84b503624b7411e92f52582554c9408042854b3ef424a8fde82eb123448188b90df2150c6b08e3f148a) (q (ReplayFast.packedGroup 6 0xe639980388cfb308c3248c3c8cf72b9c575864915ed086e10d8a248cf33fdc1008207225919de32492b9181518d64d9847f137103ee07d8ff3040e44ba2f4cff3040e083450645a78f2e18240bf8a9703a627040538481841a0884240456fac56094a2aec86504a1140e38b87b312e623f490387870c9e502467344b188be19345a244a583062902240ca7f215d11ceb158a9714dd0a26233828887b7380c71992b919590f6631d83d7881a00321e8c46108be193467543c19aa6335471381eb017e40721c0c461067a1934695433d88c250cc483820d0c9a202c0f88d1502aa336a19acbc5179e321c5e6432d97de30f46438c30864b59646ba42cf8ede1e1cba942cb976e19245d94295982a168c612428988b211b4141c28317e231745ed87e118090a0e064878711d24ad448787c5252a300c5ec89f717dd09ae1068ff284a7094c10c820d04424282129c2531e864572129c20104164292107c4071c6d07aeb4f8e8083c30004bd641a98c9e19345b2416f8e2e1c8c5b6415d97b6305462d8c2517e205bc5e14149944222920a1c5b3070104f621f8fc88163062405840138eb6004a07dc2011f99035e3ad81428197115414140c98ede3dc202bc05711ad02c6102884a811701cc4e7404b831a27aa00dc5030fa5004e2ec8472801f126c774400b9dce3862004c7070c69000e3bd89f28003002c00084b50dd21b6433c867b0012000c90289470095000e00080030016003c775801b0026002c00195831ed612040f38fe12766563a00dc00b2002000c0008f2d0bbe022c009c5490cd63ffa007c0031db2003a004c6690007006c332800b000212d4739801b0cf219ec7c58fff001202c4aa88517002613dc2f58f450aee379c0c482070006092cb158a472be22782001c1890002141c0048815000621ec35d85ae8163002c37486e11ff216540058fff0af6000425a8e730cee19e40588cef2bb613043568e488163000425286770b4e1a9c725408b8cee19e4aca401b801e1d643b2801b00965f940d4404b801619dc80087590eca18147fc85ed0781006e005866c801f002c00090011e5a177c007400b801601643b287590bd2015433b86790cb61aa454086a7150d004650c8b0908862e82005c65f0cb6002a007c6770cf2576c00d400b8cc6002cade808a8017003c2b78001096a1d643b286770cf219ec42886090116012c1678de709f61aa40058b5716ca2e0c8f780b10972130478388a91e09002e045800b001e0324025867b0cf21d943ac8609059e379c27d86a90cee5a6473e876700220f44156404b8ade012a064cd8d064a56a4974408b801e002c4f8957a802315bc00084b50cee19e49cb8ad919de386a007c0112b7a1fdc00580112abe022cabd86eb0db20cb4ae582892b520c043b287590c12214400787672abe10d4a0a8001096a1b8433c867b03c2011c02580c9019624bc0ae961f0a3e13ecb4880d72b9a2a8419b8ab081171d943ac86090ece1d449a286eb086a19e433d95a5041e379c11c84fb0d522edc5758c3517f229640de8f588023002c008833d145655ea008c00b0ece19dc33e801128a60f5c24d80fa80231d943ac800b0c12003c55d94150002010425a87670ebe19dc33c867d0ea200441e98acf027a0a541ec808b154212c43e8959b1e2629c4409825103d629ca09ec76707a603ee78e83348023002c00880a1080e1d6437087650dd61d9c3af86d90ea2558c19688f92b4a020c1ed848507f9006e33b86791695004600587590eca1d9c33c867b14560524008820f0c12379c11c84fb1545002e005856f0eb21b8437487650dd61d9c33c867d0cf61d4431d90050c6e2a94479801b1bce124423f849506c203eca9584f70116543207dc13f0eb21d9c4fd97191269002e00595bd11e5012e3b287590ece1d4496a400b892a1d643b287670ea21244479833d268a18ec2a1800b2ae20f54025813d2af5012ead283010aba520cae68577066e55ec5558ebf122a5a1c44a836e801711fc19e87590ece002c13582cb07e9002e55586eb0ece0f542ae85690602094c025800b155a3bfc7778efb01f63bca129cabb282a0004020806f0fa221fc4098adb04a6285a56dcebf155a1604b434ad980021a0c7cb4ad7831e4c7a135c001096a1d643b2875f0cee19f43a892c504d52b0e5c38abd8c922db250bc76707aa285cab04aab80123e1408a8f7295471aa457543db87be0f6a2aecaab0aba0afc7c9485190a22a8a55dd5d32bbd285e00084b5278907867d98f5103c23dca3bac4450eea4eac50b4ab1800201049ba8be9058a571a556cef31dee07747774aab8aba3eba552c6e90cfa19ec0e8895095473e240c68f329543013c0268f36945728acad98f4903ca3c3a49ac93508ad291e5238f8a952f04fc4e14a8b804a01cc0b04a898ae63e32542d27913ce0fcc3ca975494ff41fc0f7900294cb075ca49927c94b311042268c0294ab101c4f34a479e563daa479c75911e527ee8a584550eb21d9c33b89fa94830e4c93c8a4107e52916a198ec6948711b49824a418f2a5bf41ea4a39888e2fba518c75d17f9287e3998abc942b208cbd045bb8b765fca506d13d204e077c89749f1ab463b4c7bc81ef1e1d278e81783f693c355a47c549d9889611345d642b387e6550415946cf8de61b3c561820503d240a24ebd7491899) (ReplayFast.packedGroup 6 0x113c1ca856707a60b4c242807b274254fc36f93ea801f2444487889b0f8a0b7419640078c76001c2e8879711d654ac30480d3001e11b4a5980a506ba0f22052c001296611b426c83970f2e18d41cd97ad0fc21664b3f81d10eda1f4c248849507ea0a6c155895109da0294327820d1ad2108c71840a5a52a241446797810c9e083471684231ac9003e000863b0ba21e5c304817f072e54ac197800f19ea0f24242847f050a10b40529641062d0f263e9962b152e094a142c0010f52122423f83ef0f065bec38682850d8e18dc54b8924801f00041cb80c90ba21e5c304817f2a561c5c3d486f9252a25cc48188450d5a2864a9284f106ae18dc54b81d326e2003c2168502801f000427581790f2e003c09583c91f1e0aa416b828b0d3e09c43c18d512a960fbc21c83870fa611845038b1f19d10cbe00084d9072e1e5c31a839b2f5a119ca8987e103a21db43c187d301ce118414883f50536216c2309295120a241c467880b2f02337c68d8c691a02112c0aa820d28910a46a8984670922102490f953f05221b7c34740d38002001c31d85d10f2e18240bf952b09b20e5c14480d329660a0c1ad832f2ffd0d6e21d8457014a590425240a5814a00e2197c76f252a24144678903108a0bb41bd83d1152e074c053955b06b642f4197829b087209c40d79781143230b41c48b1e87a300e4b15867c85070cdc3eb840d0fc259fc46987d30922125423181c1157e218c411884d101e094493a8ac9158e1f44202815512fd034e00085d10f2e18240bc817f2a560e5c069828319ea1ab419e952509d613c41ab8637152e074c9b883d107fa112c22b84a58f960c5c399849b1ba50ff637c800f02560f247c782a905ae0a2c3598bd287a32f745f1872117890d5e372854112b61a7a19eca19185a1c845ea40d380020e5c14486352f5a544c0e8876d01ce034c48292952ffd034e41a86ad01a5039e1cd817f0f2e13c44ad897d07ea1244a9f40d397d62ef460797dd17a9001e3eb80eb000e083c9658393080e11fc24a845503820f5419e80d306ae05dc07387d281a70e4c20383d504e2083c22a8c8508724b2c075863b1826300c5e080bf05be0c4c41988cd01a652ccbff433d841e11541c9840707aa125423f92cb01d618ec19e8357296605dc3e9835d88be1bd21abc20f08aa11fc20383d1015a1f4a19ec20f0872123448288cf106a0e4c20383d504e2115406994b30d5a2ef4607902d1431086e3568c1e82ef58ac068837d2ab63e62069c393080e0f541078455092a11fc1d287a9015a234c01c8abf0c5629743a789d115221f44afd881304a22b1a056c0d101a600ac04180810949001e07587a304360cf40038cf5296602b4073c45f0c9a3732056cc3d17de30c4601817718a9001e075833d04361c5c31d876f0df24a54483880b01ce06c400389730c9a35346dc844b2f19001e075833d0c76086c07396ad0c5a1dbc94a8903108a226c48288cf08b21f5c1a4833729661d3c0038a37027e2a5c0e081d30306234c05680a70112020408184f91fb619dc180837b2ab60cbc13881af06ae1584356879d112628621abc2c726e906be3568bea800f1dbc94a80eb04360cf4481889b069218ec07396ad0c5a11643eb87a9032e001c0d7843b08ae19dc3e5872d0e66166c6e9849b1d7506bea59878703621c5c176837b035e1cb45578fdb1f5a0d747f284d905360cac21c86e0835f52cc27d851f035e029c4ce897114a2555c1ab874d07f906be1bd837d217a04ac24881ae800f52cc3b7929501d606c448288852c56270ca4a8ddf2c820404a03854f000e13cc225864917c9001e0598905119e1d3c483880b0db207ccb7d8251064e204c00382c70fa1039e22c80392c56094cb15876f252a240c44d8459069252cc073867d85da0dec1b086e50c6e1d4caab8970807308dc66584950071039eb4280d101a619dc39680e686930cd422e8bf917ba321c5fb433d843618ec31a95130fc206c4315862d067a0d241c0967f092a19341068d7d1cca108e0aa8ac8870311841c08c6d088e338a1a4cbc1187a2fbc618842318250cf6a898635039e07440d884590fae1dbc94a8905120e233c4058349146e060c0e08089010e020433e864d055a0cf4a59967f05ee1254b37829b0556254425984d92f0232cc6bc8e092836398233ec76f252a241446788d32a2619dc17f8fdb09f200d4148867d081a0cdc23188632cfe1d3c24a8abf0d761f4233ec0f712e2295c3474349aa2618d40d8845906921934156833d2cfe124424a820d1b821b3a1a4c76f252a18d40e781d12a2619dc17f89d900021ea433e921f25321f2c36f859b06921ba233ed5130736124454f83f30e9a551434889708cef240c44d8905110a0b2c33b8be1182e321c60c421b8c761ecc3e9962b0fc2086c54b82530f0e19f495a87678ede4eb210dd62b0c76186433e821b1bbe590432686a9280e1d9a33ec67d05061fde29d97128fc35a2431a47d393821bcc24a898a8f670a24233846d019219340fb87679afa37344f28d2a8ecb193c5b7475fafc22d123acc98b0de51b862578fe9120a233c34c874f0dc11d46278895a8dd719340068d7b1d36398c705845f08f91ba63998dd28dc32fac6078c2d05d6312a36cc6d90c9225e460b8c0717c20bac60e46d997ca302c4c28c2705d630da354c64f26a9)))) (q (q (ReplayFast.packedGroup 6 0xe94003863b0fae3b540738ba912ae254c5bf82dd0d6624144818b9d106a22e49df8691161e09c40528b5126420e5c20382df1716070494b86bb2bf659ea073c001000e007c31d8397014a3b5404e820f0726101c21c847f08aa0f5414880e717121acc5cd868b051a0a1c36e864916de5b9452b8a4101e208bc48040e785ba240c45c80e7168a1ab43438b8529662c6a073c7870ede1c5c9c986ad0c92039ca5980571ec5039e50c8b6b0d0e0baa00fc0070c76007c5d38b5d174a2ce43b787870f464c7447e920701ce1744475879715e61824a04864f02fe05e45918b6d08da1cb491185d327065534053803706fe074c17d973e81cf2dec5d2876f16ba4c7448188b92f12253c4a58b870b86184cb3d83a905920c5a00fc0070c763b5400f8ba9167a0d6c2e887970c1254ac63c88eb29662bdc0738b272ece2d42073c63508ce07440738c7886b72ea416e890311721e845bf895312ae2e2c35d878b0b86184cbc483a9062f3fec5668f86803f18ec003878701921c5c00f89832c2a11bc18b8b7d17122cec5a786130d5a2e84a598b2508ba0dd446a83ad22390c5e2378ed505ba240c47e88b9240e5574356831729663e4402b8b31168a137458d40578f2a52cc324967b07fe0d6c22e8b170a765864bdb84ef00ae05ec29a435b80021e543d48b41004e14ecb0c928500ad0c5e5c28b371432192426e8b6b05d75b94590401f8c76001c76a801f05221744175831705ba1ab45d095250ec90c5e47e92070d5a55747cd845f0bb50bae5708af515c6137416bcadf29660112148c177051702b457a417785ba23f4903955d1f3652cc25880458d5a2bc200fc0010c76001c76a80c90c6a119c1cd95130c56073c0e8801f0f2e1824a9597ad02f2039c3c1829107ea551434786df0a6e10e424a804502bb1ab45d040458f0e1c5c3569393166e2bc43278461041a28245b592a701da4e0c658401f808a007a056c64d17110116326864f16ca0bfc3568b84803f19ec35682ff15e1001e31d8007008a000405287a9072e083c1c9840701d610e423f849508aa0f540e080ad04e2234c12f81b10c563e8c3c2815d001a007c7638e251b66334a00fc45f139a1bcc00f864d151a03920aecc59182230046d98bbe808b001c25787d70c7604ac0ae817707b23ea412f81b10c5601142d3828a808b097c0d88fa911a604ac25787d70922125422b81c1157e0c0414587970c1204fc0e980a705ae36546d08e7f1d8e2b547128deb1eea203423e820907a2011216bc301157e1e1c006864f08be2734379801f0b5e0b1c44a837085171bac74e8d951cfe29149c58c8684bf08dc24784910f3a376a0bbc7d70f5258ac3f082531f5218ac54b96ad07fa377ca4a964108e6065c1d394b306f20214180940709220c9c16384f70b5a0dda0aec0c9095e266c62d899f18b230bc6088bed0f0e4c74382844b02aa241448188fd120e233c44d88451172481c920880b2d6e5e2461d85d10f2e1824a9584d902ba288c1eb8c0111d21c841c487ed2966097c2008c530f861c7434c87d90fbd05762e884af18b61e8c5f680b30fc22a5c0fa8c0111d2488c31b916929663084290841b2dbe314a095c4af090a11fc23382891f520c5cb15847314de10cc1f0879d0b25001e31d80071306585402340078002001c31d815d0ba21e5c1cb86092a5605fc0bc83c11f6a0f6c20281b1152e074c3e980a702060bac2d38491092a115c09582ab0602354c0bb94b309d6023415482d705161acc69e845b1bc105de16e81c111a61f5c1e4835d0b9605da175cfb50c762fc461989af180a317460a835b05d605541c48c5104be09c4b7d44058002174491180390c6e14fc7fe83572cd10f6e14483db06590f0600083970f2e18d41cd97ad08ce544c3f081d10f061f4c073829107ea551434786df0a6e125465582ab0d5a0c966c881551cf50aae1068ac882bb1f5c31d87a902ba101415583a5041e101c23f8495038202b446980390fa618ac52e8cab06ba05de55f820d24ea57ec56340ad8726101c1ea817701590aae7da83c108ae0cb42398f6107b61f4c15585d7041a126ca58842b064910162028455041d101618087d70c761ea47da83c1065a18ac1ed8405066e52cc1bd84090fa60aac55f849107930704469835d07a21ab41e48e7a87a30f449ba4423841a2032204d62b152e2acc50f8733193910167da83db07fa1f4c20288991136490448182dd1bda15546a44405880a116c6ab8dcf190e370a202cce51a5a321c690419b8336350a1fed6ad014211cc54b89c3292a26742488a9f07e6020cbb943db88fe11cc069432d80720a14b15832c87832fc461f8c33180a055430987a71e52136a196c485091211fc144874b0507082c2c8415d8fae18ec3d4840d259618d423395130fc2074431581cf11a61f4c1e0815d066e52cc141967f08ca124424a886303822afc1ed415d8002119c3e9951305b20e6c19687950ed61e0c148815d092a0c5a1edc35d0fa20f46106927486bb1ab4565432f86ba32b20aec2d9065e0b74196890512061e5417f888511365c640ae83db1c3e0d741e48733041a37721e4c8af0ac2177c3ce90fe86bb32e46438c7c865f07ac6a48cd506d21582196c2dd120a20d43568e21199e5f6c6a142ab8dd21f2a142c56f0071034e244847f1ba61ccc42987ca814b) (ReplayFast.packedGroup 6 0x18ec0e0800f000e58fc31d803918ba020c1f78c3c81071924611853b0b2a1ca4bff400f8c760704003963f0c760fbc04180072c7e18ec01c84b504de1dbc00780a5120a240c442889b0256165c142962b0c56097a095c12b0c9222ec35a8c0a814b4a5498e8c10801f101400780a4850b58fc29d94772d5a5d847ed426f982a30cc61f826f26f9020e31d8983010504ae60b888d1831020e31d80072c7e0cb401c84b5050a18d4a8992cb0fc2119c3168287025650cc33b85971fb6165404280830102046c5579299099e10cc248803505650a169658284865b00041fe4311850e28e45e04287895e2762142cc1518ba30fc6198bf10e0a0c420f5c29518b504ae6178c5917da30ec649831081a7087c34b40898902270201cc287000e04acb1f863b07de58fc31d84b503d600e43268e9a807318ec06986a92c7e165ca3b962b0bb24e7c04481610071034e0fc840501a507ae142862d0a763b1c6f68e2703d6396c0d985a322fd0a1e0008007025658fc31d8635050e0ff431d86350c5a1034b1f84b5050a4b2c006863b0c6a18b4b1f84672a261f8435481b103f2165c2ca8fdb0e5a046c1c08758850f18ec0e881f92b7a039cb4c949d27ae020407b8286850b3b1c7138e811d3e223444e88850d6a396c35685950e523b1200fc01f069107de75881ed8c823a72095c007065e07b431d81f70ede0a141a8825f2c56094c23f927102550a16b1f81f9096a18b4b5684cf010a02247ed82850c0e4e04a95428583f222ec20041f78c761ea4b1f80d3065a0fbc1cc876d03ee1164142432d8c76034c3d4963f065a0e641f7c7972a550cb631d80d303f202747da832c873300041cc81f907de1d6c9cf80890281034eb1f81f90c5a5ab42678085011252547ed935f01a61f4c2408495085610ce09f93812a56060a215c83f0ad90fbe000839907de0a121ccc47b2c5608dc23f85e883db07e4ade863b2c7e101423d80e70c0e0d44b1583990bd211fc24281ed0cf24dac2268445112217c4640441b888a10264b987370e7655aa202d6ad293a022426744019cfe38946f58e9d0e0a11149c6888c865f001c31d863507ae0004b1f832f07fa06c496582dd11fa241c903880b0c9a544c15684011ab637e40aa977f2ab91006aae820d03e607c405f8c7502aa3292197c0012c7e0cbc1fece752f590f6e2278830865f12d496582dd1206226c1978d5f1c1e321c701432f85ba240c44d8905106a2214a8982d9065e02fc38483030a9a1cccb5243d9aa2632e21e8c73322850f266c3864d1aed0f060da96b11bad0d76226835c877f19343248ae6839718fc0e540bd817a2bac31f8aec874f1c1c3828afc86f33e0457d843f15f10dde5a2843f16610dc6a9f88e486bb11145d7435b9866184c61f43499d3e1904759433d987a18fc62343179c6a193460d4313889a4e6a17dcc4306ca2f42175c1bd13bd0a465ea845d14310a360da8a268397072c58d4177817a2e2c3208b94817b191c3268b80803f191cbfb40078c76001c0a5801f017a2d745d28b7b02ee4df4481889b2d6e58545c3417780022bcc5bd8ba502964df4481889b2d6e2e1c1cb80e6817b007c003814b0c7602f40bb8ba916fe0b74b0a890309562e2a0bbc0bd003e001c0a5863b17522dfc57b82dd0d66039c4818b9d013a226c34896b7077e2e2cc0a8c78817b000400f80070c7605dc05e95bd029611bcb6188110f2a057416e890311361ab45c296b716f105de0008007003e18ec05e814b0c760a34073828d259605dc056428d95ea2bac57485d505b9007e003801f000218ec14684af072e03aa146d5bd0f520294073828d02720a44a4e428d800211eca7185e9090a11fc0f6879d0b75039eade816702ca564c040802b0bb251dc07c847a814b00040a58c59185e30449be890311365adc05e8c3a803f000431d801f130612bc1cb8046803f0004003863b017a007c00395bd0c761ea41468c5d01ce07ac09c949d2b26074c04080a4851b007c00395bd029618ec3d4828d01ce04e4a4e959305235a6404080a5050d0a3660a8c3f186617549be4287a1261e740e9d0b70416081c84e401f8c76007c0e0d61501d5040e2d196f8803f0004003863b003e02f61cb8710803f001cade863b0f52007c05e80e702725274ac98081013a0294359864d0d523a4452b868a81cf000423d94e30bd2122423f8ab51e06362c0f38ee0817b0004ade87a9017a11eca7185e908b2186205ed5bd0fae04e4a4e95932d3202040c283a5292a02948498103059202f43ce8bba817b2724afd401fab7a052c3c3801f186230f4b5b8899113e481c47b92b52cf611641ff97ff2a8252cc67a401f8f0e56f40a5863b001e04e4a4e95930102007c3b7929511fa481c35692b508b20294aa686e70e5a1ca49d0833c814b029ca6c400f80021e1cade814b0f5218d400782dd11fa481c95a8459003e51dc3ad900d24f1007e3c382dd11fa481c95a8459003e101c93c86ad0f2a30e200fc90311365adc3248c16801f1e1c0b3816505ba003c04080310056176448192b5120251dc44d8459069219dc37886e526b24bf2003c0010fae18ec003801f074a039c4a5894f16ba2e945bd876f0e0a4a4c4828903106a22e40528b4d072e083c1c98407170e10e422a81c107aa59ec5858271059257ec16f80bd0625039e000801f013a)) (q (ReplayFast.packedGroup 6 0x1e1ca048d0b06ca220a01cc001000e18e40f680430c8e1dbc14488fd240e1eac32781f927e214c415193d705ee11a4a70872d277222842ac951b266e03cc385856309da00dc3c1829707461f5c5079373086e552c24884952b26065c3678f3b00722afc554931085471e1ca04836a85134a549d593d52a123a8c6c189d3197d09969d595090f6210e42229047190629520bac6a125ad03fe47d87770d8a1b2c4b940438086001c74086391d6607b476381751bda1e5c0de80ff095e365c6a98fb50af231740eb871521be4364872879b08fe1244106916e81ff3acc35b8c5d01fe099212cc001072602743cb872d08da0c4a0bac7b50c723acc62e82651d8e03fe9f886ad1d89010e003876f03da18e41a4890511fa20ec92080431d6203fc7238175189207ce35b84ae82eb39c40fc82a31b0e112c0aa87970af205d46ec94f708464f0a0bac1f90e32544c1cd846719861ab475683651a6a037c1b482db28420d14155829b09360fd207fd3f10639010e003876f069223f445689031136241441a81ed0c7203fc12c81f3095e2fc46198c5b184a112c0aa85c52d6a179c14481b1051a12d491e92f525822f0c5ed8175008507ce18f876f069223f4456832f06e207cc35b8c25051a5ad21b8c0010f2602741ca844f105225243c085c1036211ac314852918490cbe35b8caa864b25dc4024259a7e209642578ccc863f1adc62d4259a7e21adc66641f38d6e30ca0cdc371100a132c2e940ff8ede0d24483880b11fa490445689031136241445f88350c72150c0fc81b5065e19142e288c72cc21b4c364819b1cb229843568e5501fe35ac225815514be4c5c0f885e30a1236dc122825906ca0a2c68940ff8f2603fc0f9846d202d03fe000809d03f24f5c1ca844f105224e44a488df14f603fc49e8489090a02841ed8aa72b7a328c2268a6e83371dbc1a488fd115a06d419796610a5e14b4481889b118e171431c934f0a864fc40cd831f15aa3b0c6d08d95281a178c2f3838b0d4e0e3430a979c863f23f445696610da61714920831f2a261ab46c8931714310c7e483880b1206226c16c86ad1b220c9452f86b303ea12d418f8eb8833700049f8876f069223f445681b5065e598436989030b8a07e49208639013a066c761940d070e4b2c0eb8deb0f2e11144ca87f11a8e1164396831393322044aa593368337000404e93f10ede0d2447e88ad036a0cbcb3086d303f218e496581d7062611340cd872d27724cdc07984ed12aa1ab450c87f108b21e5c4cc954b1021066e0fc86ad033614ac50c4313800218e40fc81d7036a0c4c1c094e106f63d9c3998f5287031ab46674313836a1dbc1a488fd24820c4c22a840b041e1224ade8ab51e050c4e1898c8d283e31ba03dc001089e0e54933807b274e5a541ed8489149635421a4d509252a4a4c9ea8cd32a5226946ca432f9cfe191471993f10b610a8e9658dd9132a1ab43cb8d352e4a11b4bd34259aa26328a0f9cd13132a36da0f6c00701d618e49a781ed03e60964744864d188d09660758647067907ce0f9876f04b231146148c35252a240c44d888d190e1acc25a8be727da310212cc259050b193474342598ede1be438b929512e64a7c32688fd120e3714a8992cb240e202c3c383c904b24ad4137c155041a08640f841f38c8e1e1c1378643253e18fc2e28777252a241448188fd106a22fc44d88ad240e4ad422c81f30bc2178c35984b502aa30dc9f68be483e727143bb85c50e2e185c30a82852cc206f45fc839b03e50a1638b86f90f0e1b34473838703e62fe42228687179e52cc3568c3883e7000460c8531130a150c9d88bb705162f3c450870b0d6630da0f6c0eb269e07b47598e9f0c8231720f6c76f03da39c47458eb1252a240c44d888d190e1acc25a8d8727da3a9a0f6c76f03da30fc6198c5b252a1acc4818c5111361c2c6439739013a2fc20f6c1ed0ede4a54481889b0c82399c2e281f30bc2178c25a81551afe1acc9f68e9283e71e640da876f252a23f445686411cce1854b30852f0a5a1b3436485c5152a2a641b18645120e202c48288bf106a240c2a188e7050a075c6e784450a560e441c7820d0f76457c0f9888f05450a1673386150c2e2a5454c8543050a34b41ec828b8df211341b481ad0d761cd405c967c850b000429888a10e161acc749426f8c7e30ea007c1b517e1001e003863b2c7e0fbc003800f0c760a14137963f096a0a2c5af8b8916fa2e94446889d110a1ad45b786ad2f6e2e82145c25f0566241448188fd110a226c903832f07020a2c561888d06910e063c3853b2dca1654389872925660e044468b4508ba2c6a1c0cb7b06a31ab45bc432f91fa481c48288850f0e0d44197875f077e117c57543518a761654389872d1f364aca197c16f25662b0c3c7834885172d545bd86b516c509beb1f826f07de2e2a137cba916fe1ddc5b084b504dd0a1600080072c7e18ec1fe863b13060a14007828b000e003c142840d2c7e18ec25a825f0c6a18b4159890511fa2214903800d065e0efc1a4cb570d6a2d92197c7870b2a1ca439692a728120112159c76f25250a1600080072c7e18ec00784b516fe2d8414283fd17150a163b88ba904df5d8c446425f8df21c145ae41c18cae16ba095cb910c7e2e1a052caf10c8e2e3a041c177017a2bda01cc759043e08341e88c66801f) (q (ReplayFast.packedGroup 6 0x302c6fc8777252a5d4c4838219041a202c0f892cb02aa356a204c40b1816111470586f90e2e1022205c0eb16ad1016003866c8197116c2308b5080fb032c10795bd07f9015e02b8adf00fa2c6c3268b2680fb2c9c02b8adf00fa191c58e407d80ae2b7c59292a7162653f42e89609162a1c141518b11071210fc5938f9b270a193c0d89477162d015e02b8b1d080a2c843568b2280af015c58d8b1300fa0e2435b8b10880b015c58d892704b6060423792910476225c2788997055e135202bcb2700ae192458b40578c7e2c74237825b0bd6015c58a92b10b6618e4a5e866d2cbe050a02bcb19164a2c8c3c792a7124e4df448188fd0d5a22e49038b21256a529415780570cbe114a200c39326d501f6593825b164a2c4c0c086b708de2c64588823b0b8a10fc0d88787116e598403e96d487fb101c54243ef93ce09a45424285850a07dc62d42cb859619343278c9887b31c6445a43d18f0e1e2c5c5437986f23f121e4c3c920fe085c86c43c98416080483e428da9ee2d441468dd886c755342cb87292aa109ae4179499266d07de13581f6850b09ac1428c3a86971ddc2c18a52850b193431f8c4484d7191c14240fb84d603ea18bc363062e0d8c1a5863f0c8e30621d7c53d1d4a00da1d1c45d2f9e1cf495a43999b46533a1cbcc1d2fda25c21cac1bf0eee0e2421f87af009223f43699400871f1c6c253438d8752240a1c5d4b3171d0e060da8a28800f197c0034371aeae236218bc34b062d034e06989c086d704749af43498c8e066a197c1b5037a300a000c0012e890c96000936c863f00047d140af800202ba0a0c00102810c76000896a862700044e342ab80024c62153c0010ec10a8e000839681b7000406d428b8002219a144c00123990a1e00096d284ef000441442578002162a0e5c0012c21056e000815a838b0004aa541758002538a05ec00129cd022e000855680870004917402180021daa003c0070c7200840218b930c722e540458b4717221e1c16e88fd240e4ad422f845d15da2c740cb847713e9022e31c8b9105ba24144818835113622e404580bd08ee21bc4fa40bd96ea4a9c965951310de2ccc5828b8108925adcb3d83af04cd022e5ca8a11017a4fbc022c6ad171d010e01080070c72010c0228ba90c8e2bd431f8197171101160218021000e18e40458175032e191c02241758c7e04ac3c38b4505ba191c47e8aeb13ea072c903977c8117071457b846f02ea2e2c31e8c7916e21ca4bdb87950b6a1a7c27784e90552022c56040438042010c5d4864715ea07b631f886f1711010e01080070c72010c0f6827704ae21bc022caf314224fbc02242578c7e1ddc2a1812b0f0e2bac49d893f0e2e4a543218905120627d441a88b908ee4a9c965951316622c0cbc4844906d206b435d86b904ae3d2a13bc04315ee09dc4378b8a84ef00043bb8ba7252a240c44d863d111a1acc5b88c79096a2e74394870b24ce5a44ad2974e83db191c0e2c64516e205dc9f78c7880872dfc31f8b730c8e21bc5744021800e18e40f68021038a010c0f98c468087010c0038639004207140f682770c9e391213bc63927e21fa20e2c1c50042010c0f6800704ee4fc40f997fe84ef07cc0cd41c58c8e010a0cdc643184500e60bf84a28043010c0f680070c7200e4010819b038a07cc6228bfb18521c843568bd104cb52cc62141c58ede0a240e28905120631144c4898d1852306c41a883b117e211445c87870df21c5c35692cb2a260bec5f3828717720554bc482db04ce06b41b4944704ee02e435c87350f8609662c087d905420d120cdc0070c7200843b7819b121e1f141448264833707b401080070c72010c01c819b03e60964622419b83da001c9f88639004200e40cd8c4500f71ab46214021800e18e40f680430072008403d828b0c8607cc610428b83e6190c5fa8445037a27e410dc6ad179652cc60f407b838a01ec3218c20838b12bc23592d9089e4e9c0e2856b03920c9203dc64305ba305c48289030b8a20d445f807b2966086a03dc8b90f0e25e460b89750e2e1be42a18bcb2596544c5f08287176605549c797891e3214241454021800e07b4021803900f6008448787c505ba1dbca199509088a3ea43ba89a5191100863c3825903e64fc46008c2f18a61c843cb8715259e2f5c5f684590e5a4ee440897a7266e03b40bc82a709ce008212cd3f10f0e4ad422c82590e5a4ee499b80ed01e613b427387971f1e26740a483f502f20a9c56042598f0e4ad40f986ad052101ee00381ed008600e431c82a304b2243c3e293d503363fa422682dd17da01ec5df419b88d6066a151c001000e14c40f693f1007211dc450870b12e2275a12cd3f10f0e4d3c4f792b308b2066c12c8c2f17ae314c2e286712596544c5f689d7050e2efc0aa93d50e161c1c16d8905120e4e3c36a880b096a189c14bca5b2e9d0966959845903364fc42bb85430ede4a544828903106a233c45f88b90e9e4b2ca8986ad177a0c3c6168bd517d65e2435c828a833712bc22792d9274e29ec218819a832f11bc0ba4039808607b400386390c8e1dbc327803904ca23f490381971c8636b43c3845f2569065e00087970c7207e40eb93f10f0e065c2368259277226642bc94e329c2115c11b4197a81227bc7098cec8073010c00386390c8e1dbc32781f9051223f490380391c86) (ReplayFast.packedGroup 6 0x124242837188b206c4081c25b25ad03be02d94170c3a186c135805701de2e945a78b0d16de1174aae94ff12262cec41d86b728420b5a077c61b0c3a016c135805701de2d345268b0a81df016ca0b823f01de186c30e826b00ae3eec081837905461adc24241038d0e190c0818b3e84d7016493b846d1216536c2fc84f10eaa1d8c17c826a81df2bfc5a98b41149a582402b80ef090908fe02d941706a208fc1b8841f16e22bfc5a08a4d09dd107e1a8937d120a22fc02d841f174e2c3c97984ee883f0d449be88fd240e240c45c854300b6505c0b783510eee186c30887870f3e4acc32783ff08b20b5c3c981810d6e41dc3078ef91c3e1a421b8c05b282e2e945a78ba9161a2dbc20f805725e611741b8441f81de193c16b423fa82e08fc5d2825f8d662e6a11fc23f04be107c0b780570996002422f80ef05ad132e58582990dee2bfa20fca4d16161acc14c425fb0022e9a11fcb4d0d662d22074cb61167e2bf45268b5e80b70d4430e861b0c221dc402d8b9f169a1e243cb8ba7174a08fc12f87ad25261a9c22c845d08be240c5cc805705ae22e402c825b0d6e0604470879f20ee183c07483ff2aae331211fcba72c122e44321864716da0b5c23b86b700ae27f459c405b82ba016c37a4103ac122d1a02dc6f906a21dc43568ba300b62e3c3219293014a2dac47e86b7024e490459b860b00ad016e5d187170f0e1be4b0482a316b62cdc9be843f09ba0c1448282cf00ae0b5c445845900b6096c0c0823f25222dac06a84d902050d465bf87870c220d445be876f09962c0420f879f07fe2dec38b82cf0d5a126421c8e4f16f22cbc1c987ab0f2613aa20fc8f111de21543e292072442107c3c68b2f1c9a2d0a265cb7d06a22dec35982cf16ee4f7c597843f2a262d0a24cc7730f0e549a1a8cb7b093221bc5a1845d00ae03bc1a8449985ae118422f805716860d941a843a38dce1b7c08e804285af247c48e8af715ea132c482890311fa20d441d88bf1172481c16b8add0e0e2bcc38b83a315e2126430884e900ae0b6c1b48a4d0e6a2b8c28787950f560e6c06d876f0f0e55743cf86bb08b20ffc1fa83db05362b841a28449080616040848a6b035913a61d184e889330e8c5788af515ee2bcc26588fd240e240c45c88a30f0e55742768aeb077e2ba430985c32cf613e424c85f689f30ffc22c83a315e205a4a5995412bcd13b61d18af109da13bea59805689db0e8c578879315ea2bcc16b8add0996241445f8369282e2b9cb0292eb2a56145457243a38d5a2bca16bcaf305ae544c5718af5099623f49209207120a2bdc305845d15c22bcc37c83a32eb21d043c78fc715d6189c1518aec89d352cc57844db8cbe198c32d840489ab27740a144cb8996503c57444cb89aa2b8421f844909962b8a26ac4d527be2b7422192cb15c5135657786ff29de2ba2265d51315b9008e172813c8043008c01040ef804603ba205c023081510160118404875f008c1d740078046001a258c0230c6911ee011893288a7008c7c744238046287218ec02306390c4e011831286ff008c26a428b80461512143c0230a3909ae011828a846b008c4dc42338046114a0edc0230f01049e011812683a7008c4db40cf804626d2046c0230d8d01de01189928027008c0094075804616f2039c02312a101c601188fe80b3008c1bf4055804624c2029c0230a6500de01189008053008c01b4025811a008e02980590046165c0128029099601cc038807500ee03ac4c3897b0c9226b2012c05900aa181c0148025019e25ec011805900a6196c40b40cf80463dba012c1f30995008e0128023005201c402c805300ee076c06789670466074c92296090b7d076e012802900e601d40388077135a263c31f84db130d033e0128029019e132c4d485a1094e257c039807500e201dc4d689810e42544c4b741d3805201cc03a807100ee00944d6802300b2014c11992450469033e01489a1004b008c335965a8047033c2658071004a008c03b81d308d6076c02384232c12174432c92250b7d074e01280cf004624a2067c66b151611fc26582371c32157cad54029804601c402c81f908f609ac2cf8f6f00a64bdc02a80cf0c0e00a403b84e9151e2a6c3238a7d129a0a1c54389db099e299c230866b03a612c42ee834f152513a602c847b1ede033c02a84e90cc240f48fe85f522a913a6067805900a601540e98ff50bda17c4105909a88f7016402a80cf0c0e07e427440cf819e01dc039847b2c12187a23dc1f9004a008c029805503aa19a423d40cf8cd201cc01281610996008c02a805300e2033c32d8ed089d308d42748a6289d7036c1e944e98c962a6a273c2072161136e33284228997132c49089590c8e19343278943128224dc2118f6f0cb2489a265c46f04b6596a258d0b30416081c84c42478c9e091a255c2710619008604e89550041129e226838e894b0864109914c879311ecade83c889471c1476b448f8a1a52fa242ca112c0a2e543228b7089030f1caa2447d8be205c2239c18928dd1196257805688b704d4491432b865635446c48fe488670f9c06d442d85b60da4393442b8e0a35bc3d74379885a0de2186c70726ce57fc186440b813a2644205442380aa4d32205c44f0a6d0bfebdb805905fd10267068e0f16ae10246ce840b089a544c648440b9c161e1c2048d9d0816))))) (q (q (q (ReplayFast.packedGroup 6 0x399c71994171cf61a9473f400f884e30ca001c00f0006370ca8980be801f00fc26085c50006003c31080bb16a212bc52f828d2db6226205dc03f09821714007877d017622cc45887c91192226c48393fb012a179c1d88eb5175102ee05f82f1007e1714007968b036202ec96d84c10e020b5c9c78c5c817719fc31081f9036a12140bb94171ab900fe5b084af182a19143208df71c1e505c71086a51c49000e00780030d0602ec44c803f1c062d8404ac5c514bd00fe05d88fd113222040018683001e09e4340803f071202fc180877d0cfe149413d8e810b8a50ac52f887904fa17842a5810f076214444ab87cd0fb6570c0608095298502ee0a68a79001e02fc00180bb24821a0c13c82750d0200fc1c483010efa19fc33787a503821f542e685cf0c4a3a042928389081a188421f827b084a241417488850f7a1ee42a585530fba143c08780c1297e12bc0c2814f0c76075c0b390e6838322b439f97f516fd0536007840d0712000c34180bb115a5b343be866f0f4a17143ea85c50efa51145d492cd1206226c3cc85e0817749044568e0316c24c5c36981328007000c369814d115a02ec7018b6102671714b9340bb829a4904456800305ce0ba436986c5001e0e243be867f038229e453a8e81087e09ec4828903120e2324422880b0d0a0edc1d984bf0972064416481330f7208fc3e184af037a0bac05d8413186504ce09981310c5108fe3df95ce838319bc3d285c509821f543cc823e829b000c17382e90d8a003c1c4877d118a202442181c10d0a24649fd84bf09722dfc53c84af037a10f461983b70766053c0a682c90f72540c3e14003801e19fc00185c5011a091447e827b1d01091600185c5001e490498b8b7e8007003c1c4877d0cde1e9412280030fa9091600788c503824fec1228b7e84f710fc2154245afea4c0c98b41c190860e247018b61087a2c7a001c00f24824c5c5b0800f24824c5c456866f0f4a149438088b516fe13049fd884f2e9a000c46585110bde221c2a5810f0e6215fc0e040bf8cfe13d4007877d095e0b6405f8e03192e389c2e281550e0609ec9bf8d3b1206226c3ce85e2817f1c0405f85c509821f1c9c78cd4817f29e453a8cad18663a0405f827b036a294c48d8905048a221441a97050a4e0c2c16d80e484c70a7441584d0801f357c6ba826311665a2c59e84af001d098e33f8d7514361c04260852513fe280c464888527f6152ca1582c3021e143c18480950606098c40d881d0f9a1f7413e80c1113212bc45697d717e10c266ba84c10e022214a1585250a96043c46493fb0cfe286c4ff8a030cde272c35f857f0b5e4c444478d970fb6243413e8899113622b448196610f5e0c24ae1427d8b8a130443c81930bc1098e131830304f9109e2578b7e883f2f341b28c2c880306d402b40f381e60eba1bfc00d1ba90dc61b88057008e2f1c675864d19ed0dc66798cf706e22f1c3238ced0c9e339c3568a0a86e31adc232435183a201ca186c2211991056e0ad89c2847f1dec99785e0818f1e5c18f408d9c0608fc67d808d080e11b40638c090d6e37e41868f7f0c9256f46f7820f092a5d6a186c23f19f637fc158830c818f031c7004149880e5e9c1f987972295031e6ff823f19f602349eb8d9b0f0e1c5c3b780c7191e4f7c3598dfa811b1e1c11f8cfb1bfe1c5c0468b550292366c1b2830d8d5a37f211fcdff1c021acc6fd823f27be323c52692cb1b3508fe6ff8e011ab208fc18682ce847f118411f430d88962d5211fc08d181105266ac8389087a12bcab58c08811b12bc5aa405988860b7c18640499ce202346dd8059009102365ba92cb1ce212bc61481491a2e11843928d6d1cde1264046414996ea05243da8c28829339b40fc83650d5a39aa046d513194d016e22784670816101c107914b2a81016673686ad085101267378d17149a39b465386f909ba35b49ef86b31cd101161a88045174e2ea402487710df258243568ba3282e03ba024c04500921eac1a88ba712a6255c5d48b610df24df435689051746221445f8793282e036c5b885a30d6a4bac2918551097a1aec08686650cd2136c8df8ad7224d0116024804508ea0b5c02c8ba50d5a2e84a0b876480b30124022847505ae187430d80590cb6489a02cc0590c9e2db202cc6ad00b2193c5b540598f26016c02b805908d247fc39594dd046a13c451e81cf0051016e3c387672811011602d8049172201144378484808b505c022405b8092191c43782d68093012402d94172ed2015c11f8149174a2d3c5b7878705ca117495a86b3121e2e6c42a93df289a2cec1ba8427087206c41cf81d92c12174431b85a9011907663218b9282930d443bb805b282e08fc0b780492ed2015c308878706e20dfc12d846f25ae060444b81b103b205241ff88d50f3e11744788847168d0dfe3c3877705ae3e6c32388d5168e2e441ff83050d660b3c5998b8d087210021b8c23f0f0e012402d976900ae0d442f581c705ae502448787c526fa0b74b8341c784b611bc96b81812522225c0e384f10ea20dfa11fc04900b65da402b941706a22d445d38ba90ee20b9437c80ef05462cf425d95f5027a0dc416b40ef97522dc45ca9293090a23f412d846f09ae4b5a024c05b282e0d4430e861b047e03bc5a88ba716e22d845878ba90ee2110c7dd826b2c12015c5ca85291bc6) (ReplayFast.packedGroup 6 0xf4027805d0f9e1af41b68172820b01a40358fa50cea19c43378137249252ec1d28f95056e5242031c0632b7a3c6a031c05f1fba14240358fa50cea19c4031887110560af415040a38a12018a035c3e300d33f0c02f879d1fb9018e339866f0bbe131a02fc05f00c63e941f182c91f85018e15e805f80be3c6c01e81a100ba19d433880691f4a013c15087d900c63ddc03580a31e0204143e184fd0c3d028e03580631eee19d433880691f4a0a843ec880f104a013c02f8f1b007a19ccb148f5703ba04c43dd80931dba028c0fc824c81473b240ba406b8cea19c40348fa5054220b44358ec90ce617ac3cb817f030217ec2ff831f1fae05642728fd90aee161478094830b120daca9e86370909018e33a867100d23e94150882d10d619cc03185eb0bfe3f5c0ac86671fb1018e33a867100d23e941508825009e017c78d803d1d9219cc0ce8f570262018c3dd406980d201ac7bb406987da3f3c02f8f1b0342028c0c781871fa6146c0c8820d0492203c43a80688323068430f41878342028c1f68fcf00be3c6c01e8fdf030e064c0c880512aaa3f5a0c9c1f903fe508c7ab4191831e017428592ee831f044c0888fd91f620b34143418780be3c6c01e805d0bfe3f5c106805109fe4bbc08986591fb1028e02f83e31c6e0fb41f58f1b095e07740f48f571fbe3b7409f9607152e0284a6a85fb085e54fcb0680a300521bc42b284b282e7126c7d8406b8cba3f7a034c6730ce217ac2ff8fd70a0a138202fc06900be3f0c76482bb00d501a69248ec90cea19c403487d9054201ae7d283f101b501a602f83a51f860174aba405f9d9210ca02ec6750ce201a402e8f77031e06540c48f1b1f863ce41f192491f4a523c02f40638132024c78081cb1db9017e33a866f00bd017603486750ce219bc02e8fdd032606340cc8f1b1e723f0c1f18fa50542209440d924900bf0e941e3819080bb017c02e80691d9219d4339867100d63ce40c3818b1e363f0c03181731f4a0a84412881b04463d5c09a87bb0132024c78081751db9088e33a866f30322304111417380d63ce40c58fc3030e3c6c764817280c701ac79c818b1f86061c78d8ec900c606167d2817387ca036a031c1f903163f0c02f805d00d2061433a86730ce219bc1508825104e20ac40d87e71006018c7808119044a3d5c09a87bb02e6023c04985f51dba3f5cb2780d906020b4c68c8f9480c7206c0c58fc3030e3c6c03486750cde018c04c80911eae3b74c0c925b04470e940c8c2811f29018e0fc806300be017433a867306821eec7e78135044e3d5a035c06300d219d4338806b03f2088c11582291eae3f3c780809903223e9415087eb0681064676483e307e23f0c0c880db1e3501ae02f805d00d219d4339867104f63c04035812d027e04dc7ab8f1b013206443dd8fc3104a0f8c1508fa480d701ac03481851d9219d433986712a3e535493d85eb0bf63f5c18f84e110fa20ac150829c84f701ac03481851d9219cc33881190536547ca6a927b0bd617ec7eb831f09c221f4415827b053b3e941f18fc32492064478d429b80d601a40c286750ce619c4019802b02fe28fc09b80f9066e3c6c2bb81911f860f8c1f38fa5053e20b443584df1fae145c18d427b8cea19c41504279a1a208748424213a29a087486241d983b2081c105902702ea425a0ecd13d208608740ba90b081df1d741de832481bf037c10b8213212d037e852821d225d0376ade80db0c11016e9eb844f08ce016c6f2820f13a20522060c27b0182037437d80df172a1dbc31e8b8b01de2dfa06fc27b0182190c06f80570d5a0e2a06fc0c104f6037432180df11b61f149be804881bf190c37d86b325e62e3458293df2a262ccc26e8b4681bb07645d440c1818209ec5d486490c9e09e45c440c184f6037414b86490c9e037c06042978c9e09e616b81c7808a585206fc47505ad03765bf86fb04f61c6413c937d120a22fc39a8523110a154448188b9111631e435c86bb11fa071c16b829701ba136413e85d1008a548a06ec4590b0e037406f821700ae20f4bcd846916a10a5e37d827904f64df447e86b9120622e438c8905117e1cd40e382d706ce148c4428551111631e435d82970ba201143c9860509b2161c06a80dd01be085c1108057107a5e6c39592ad16a1071e63c895712a607e423a825b16a2071c11f8b8b00ae184cb3d840f0d265b1c7c1429784f609f6327864b171509ee5b78b7104fa2d0413d86fb149a137457f86b3165a4f7c5b4427daa262bfc13c92cb165a1ab42248b6b071e13ba13cc5a316e23b342d182790b463b3413e8b65008a1e1c2d088fd240e101412d82d7281209ea13ec5a304f223f490385a30c7e2d9c3c792b5077e11d45a0845d04f7015c35694b316d509e69be8b6284eb21bc4b489f4848b0a6ca52423fa96631e20e0c143171505de2ec802882872e1c060cb890182050c02b8b450df20ddc34340c18286015c5a280c11f722e22041c9f508ee020a0a1c6ad29662e12060d3df0d662e0a004c45f0011003e33080068007030400785c50cfe286c00186b31d8e2e9c6d086ff26fe112c9c784af1206241c25a8c5b1136202c0da86450bc607c472c86110486001c0a1416789b6445a0a7d51318dd05362d9829681831acc6ca40bf8f4a14a41ec40bb8d662e9a01fc4db1ed9003e00786410c8a)) (q (ReplayFast.packedGroup 6 0x17f4035402f8582042c01d95fa8037098489982c122c6042c0c4804d0cca460403285010a0e45f48bd85fd270d00568999167058240ec8b1810b0312013401d801500f2460408e9305066e1f7c3ec87c309fa185407c9305005e006a03cc26105821434032c2630fea0cdc92c916a802b40ec8b1810b22660624026803b0aee00548be858d23023b8c032847c8037006c8be84c92c7213da036c01522f9018e02f816500be04b4025903b22c6042cade8063289a017a031cee32266458c0c491830be20eec03f404b8096018c38f406b834e597a031c04b00be0464116846d05aa03da02ec3812ff23752025c05f2b7a017424b833300d604d403185f3031a12448d4804b124641243fd880f04a212547be406380c6017424b805f092246a403c806300ba125c02f8eed00d61ffc24a8f7d070628c406d874d054e069c09a83332352248c4dd8803074a2104257816300da0cdc1a9836f060215a2036c02b078a53ea025c05d092a018c02e849700be3bb4035804d2352062c09a8333124620043fe87db00f2024c0ef87fb091e29dc047806d00760e0c7be83150096150c0ab91ba811f04741e686ab2a8a3df41808319065257ac06282572372150c4df407985820b1403686ab0705019628688010ff64bb424781132091017602f8daf2b7a565c1d2806500c601741a683ee80cb12746d7406380ca127402f807900ca023c1f9405d906e0174031408f8452052202ec05d03ce397c8f5406580be01e46d783c323520f3403682c1074a56f4199806500d501e602f80791b5e492424883f280f3565c02f406da31e077c827406ba056077c8a3406380c640aa032c13503164a2a031c1e7229d01861978c4680bf0c8c02f849702fa3b3c0f3901e80bf439c81d81ef02fa125c191405da056417481d907313764192020cbe102aa305a01ec0532e3500760208061003a3f4c764867100ca3f7428d805d007a0c3c78d81a701b61e4c30f405d9fb2018c7bb8113003a3f4c02f8f3900ba19cc0358edd012201e478d812f03d2092c407881510ea1fec43d8a492b0a3f5c2f5806c80f3023c03c409180be3ce403182071eed01ae03c801d1fa601ac08b8a3b1fbd01b69c3963f0aee150cb43406b80f2018c7bb8fd900be3ce47808203011e3c6c097806b01223b747ef8fd9003a3f4c02f8f390aca58fc7eb85f500d9023e03295f11fb901e60318f771fb2017c79c8f57026a07ec03c8f01013201aa03ccf57013e023c0498edd022e007403c8fd2813f018c7bb805f1e7207ec09a804d0cea19cc3dd87fd08e501e6b2e8fde80db19cc33880cc80cb01940318f7680d7042400e8fd300be3ce4026805d0cea19cc3dd806b0ffa15dc2be816d1fae17ac9c3406b8cea19cc07140698c22001a032c611048601aa00ec6730cde00740208fdd0a12028c2628f1b0a863f7c0328fd90a923b7476c800680cb0104030c00f1fbd010632d8fde803b00742838fd90a123f7432c8fde803b00747bb88690ff621c441088730082017c79c806d00c20404032809e80c302d478d804110e601e47ee805f1e72013402e8ec900de01847d882c5057206147e1406180be3ce4026805d10e6010403782b500f23f7405a8f1b034e21a443a82871fb201a4780811b01b2018204fc4731ead01a603c8fdd016a3c6c0d3801d1eee21b43ee886910ea010404f8fd700d2048476e82932be23d5a04fc6730ce2027a05ac04110e600747bb806d10d21fec02f95d91e71027e2be84de80db017c79c804d00ba07ec10182051eae3c047e7806d1f62044403782c505723f0c1ef8fa480f30074308806b800e3f7a032c6750cde0194088810b1f623b742418689060209fc7ca401d8082142c00e80791fba177c78d81a3293a01ac7ab40798a1621b43ee887310d2010402f8f39009a017433a86730cce3f6403c8101024a046408f806f1f623c0476e82bd058a0afcae880911f4a3f0c7ca83010f7212040978f1a80f3199c7ec81ab0a1621a443a804100be3ce4034806180c23f5a034c87310e2017c79c804d00ba19c428b80d9056a01bc08a8fb1158a0b447d280c31f29007643987f910be223c43488750082017c79c804d0cea19cc33880691e3604bc00e85750f720e9404784af00f23d5c04f8edd012202dc05a8f01037215dc26f8fd7079616ac7ec409f80d221cc3fc805f1e723c6c00e8673008221a40268675025e1ee42ba83a5095e217c45380791eae59442a18ec905563c04339866f013e3f743338fd90212183204fc05f1e720174b3240799e36017c76481b103c6026476e809f1e0101a643487fb0082017c79c804d00ba3b2433a8673299a04b409c87b900d23d5a035c8690ff6017c79c804d00ba3b2433a8673026a1ee4034c09901263c0476e817503f205aa031c6631fbd017e0358fa5057a041478d803d00c63f4c034819f00d63e94027805f1fba017433a86730ce20a8441687d9105621ac09882d302463ec403c8fd90a1a52fc3e78edd0202044c08485131eee3c047eb8229290615dc26f40798a3204a403c412380d204c416986750ce201ac7d282a10fb2203c0828f1b007a018c7e983e11f9e013c02f8fdd00ba52bc7ec851912c601e47bb8123023a3b747808209157104c602f8fdd0a2219d4338806b1f4a0a84412881b0cde3e5468c8069020a20b4455882b1e36) (q (ReplayFast.packedGroup 6 0x178cb5a81b1029638640aa828d089e2fc2015c033005605fc7f7415b9df20aa4a6a84c282830874273411b85ee4ea207bc1d714ca04e41ed405f86ba017a010c7a902ee0082055c08d182e4bac61740639c32056c67f403781f656f4031820f006d018e031820d0432456a031d1ab040245ca021c1a904fa2dc201bd43128a20de44cc825303f205d407d95bd046e05cc05a80ab0dbe1b9c37882f305da0bbc0218289006e018c04084a107c60f740a08027087e0e24a528b7d172659345d040ab86f2266412981f902ea03ecade823702e63ea40c2811b06f603dc51f80ab030e163c20280452cd9061e1bc8a4f0d66583a0c2c37909420cc46a883e707c61c3434f80e482831b7c37386f105da023c1448595094207141f3814082e706140b98253069a07e4129811b26b2520c07d95bd046e061c9068484830f035c31b8316830b07e407d8253290612841f184db1b5e121493f80d70c6105ce12981f9290603ec98288c309b610146d7804482e3094c4e1808882db1c5c0b686f918c6240c47e89071136481c40581712a260cd432682ad19b63454137955c82e3226c1b8841b066905b6695864d17b103e607c83aa802b24ac00a40fd88fe3862048c7ab290603f49b893a91b5e0c8c0408091086d05ae5a980c116d9026629d86330c5e176404c4029874200a421b416585b620d44f481ac82c70e2422f842082b319c438e89ca82af2dec060808c82931ab4a598bea8027004c2cc862e810b58fc267892d010a3f6a09bc137048e39141a48e5a826f311c0cd8c5c826b112c16b40ed880e0e4c3ca846d2d9d02de236922724461e5c9c1800f2d5a1fdc03f80a701da02da098c21f1b1d04be1c4877311cd04b638d8d0c824b3c94110820d2155022e0458fa6824700147939162818f17ec063411d890a04744fa412185460702073d59701cd047e2378102823b096c02284048233125c1074117888e5062014c2fd0051044eb0480bc819f1d4c3ad86912aae4dbc34f84d92a8a17dc1d28a82817b14ec3d486390e1654c495892050a8e16cc2b892510142051c26680bd019e005c17a95cc820f041c1628112822b0e74bc940039d62000c75e4113867e4dd206fc0df043e088410c908c82231e5ca2d83f682130b2c65c41059796190c5e840f99b92471c1d891e481df003414240e5ab2255e2071d53f1ec1007e00f833d18b9036609c869512490336129823d05ad00e601580310f2e00e2061c0c3019a191c3268cae819b330c3208cb881872f0c5dc863f176d02d605a8b3301862cb43218b3c81872cf405a8b330c7e191c59882d704b6011420285b70b7211bc22986c0816f114c7f740b5818602d49128753019902d60618b2f16762cf431c8b2b26fa23f49038b392aba02dc59894170169033659c80c3244e2cc459d876f167a1e1c38b86f9019a02dc9c9847504661acc1bc94c91669033659e80c3244e2cc4062c64d05ad030e0618b31167a0a5c59640c3965a192459e40b788b218fc599864d05ae25a4594845d00ae1e4405ac6ad166d02c65af80c1174902be43b862e81470b647db409f848233fa01dc03b1f7d026649580ae812712bc18840918eaa03ba02ac05506a1023e37783a280ff08bc9a5400f8cb2003a03cc7a10349014e029831280db000c628406b80ca2fc45028d5680cb018c503845d1789018e22f846106e10186109827903de401c10e902680bf29645e0404d894a45cc10f912c8097087c1109094807700ec222844119a100ee644844d1bd100be3a482d6805b1e1c22e88592eb100560028f6d002a2a2478580151f1a07f43d486ef0dc61eac23f84951fd60d847e0833f178e06f45e840158f563c2c37786e30916127c24b8feb1f820d847f18215067e10445e34005805e00140ba8015005a00ec2488a9c8077001401781752b4a00b422a849724923bf2017c0052b4a00b422a84ae805b005400295a5005e090c2b98175005a12ba017c005005e3db48b1825b02e900be00295a5002a512c017803b095e1adc023403b82ea1d5c3d48feb1e8e3f8c408801b04221d22017c015000a00bc0ba8fe303ca56f4797402fab4a12bc114802d94aa101c190401b8782018200ac00508de245a002c04b002a458c02f8005095e36bc1e19171032a0f348b282c12076042c1d281f90461005612d8005800a122c025805f000a00540d1801b005605240b1401b8096006c8b5805f000a00548b39179067656f489982b920760434bb2802d230256f4899802f031612748b8402f809a00ec072402d8aee199c2c6806d2305006e24f8004802b04640d195bd002a124c243834d01ee00b401583fd02c5005681d835f007656f4899916b021a19ac8c0804d031a14348c0916b1de20b1c0729311066e15dca2140058096017cade91332076458c6d78063074a0f341e1916522e20054002802f07060c1c058917906aa4c1400d402f869a4962002c04b00be36bc03183c322e20f348b283a522c656f4899903b000a006e8c082c102160624026803b0a1e57ea002c04b00be36bc03183c322e20f348b282c12b7a44cc2c6917d0bea15dc81d9163021606242828004802b012c02f8daf00c60f0c8b883cd22ca0e9481d91631eda56f48998189009a459c00a918301b6006c01791810b1a3b8c8be85f502e257bc401402f805e1404283917d22f6) (ReplayFast.packedGroup 6 0x168c43587e30aa21dfc0708586817b02f422e8104817b2fec32197e881771e5c3c380bb0ede02f4ba984591022031c2ff86ad0dc61a7414840bd97ae00b460040bb85461e1c6238bd918b233d460187252eb21acca3f8913189e5ffc9ef9417178254ec61140ad97ae3004bd78bec8107029c96f407d895e0a8c075406781d618fc58140598e360592008c011038100eebd38393080e0fdc40c95bd08aa403a013c2a31609008e01d8b0f00b2015c076806680230044013803b00222e9c05a8c7900fa00445d480170df217ac25d95f500460b5c22c81b104b6020c0608b612a6227d2041c0cd047603c40bd82fe80fb004401380572ed2019e3568ba2807702ec09340118022009c01d845500fa11bc062403b8f1e005c008805708ba1c94959890f10aa02d41ba9411015a2e92008c02700225da401d4011804e004423880c480230044062846d004e0dec3c7801704b605bc959890f0b3a02d422a8f9c8023009c00b845f05ae11c4bb4803b00222af201dc15d1749009e04180270f1e005c3d3803b00ae1c9422e97591226243c42a87c500ce02f4526836916be040cb8f8164817b2c34580937d15f9019e0c88b0a8077020c013878f002e1e9c05e8ba5161600ec3b78b7b074e50b42e18903117252cc5cf8671281a28d41c88066817b009c00b80bd01da00440ae40bd9f76020c0138017016a0de422b801d0e2e1e3c04c8305146a004416b85c30f22055a04cd4b302b9020e0418ba516fa057427786130ee2009c38b8b0d002e1174bd994ff11aa1acc488890f016a2e6c35d8855013a1c2c1cc85e48107009c00b808316022dec7b1871700120b5c23b864916c5020e00b85eb004e18fc041809916161be400887952966015c26e818f016a1acc21c811f05323e7c23780bc8133005c2f580270c7e020c16f8a4d0e0e5db402b88fd240e1924326953105ae06c423b813d16da05a405a4083960a29340418056804f009c5d34067acf6184cbc28f18804f2c3c02c823f00ad005e5a7876f01d207e400b8b3f16a21e1c04c8027001e16dc5a681032416240c35980670d5a1aec44d88a311722d240e08a190c7e1ca45a38b43244a184c2e185e32cf64e7c067402781d2096c04c8b51002e2cfc5a7876f004e10140228b4303824df431f8cf112062d1c5a4980d0a765b9436b870d0b2a015c5a68afb09520b6c08183690955026600b8b3f01822d3200bc0e9004e032c5a085b3169a2d4412d8405008a1acc0e086ad169218fcb79937914321c2c5a38017129a529404c826c8197032c5a840e981d22d0409081c10c960b5a090cb4d01d203040a98b4105ae58243228b4681d30b5c5a88121038203a45a78b51169a1e1c3b79609016e040c7cd9752824303145a8411f815a02d421c820f0296040c04e844302d22c0457f89110d66190c14c8b050e1617940904103815a02d421c8103169e02c452a8ba902ba1ca4076879500ae5ecc22e89130d6610b45cd828f1619040e05680b5020603040a9844315fa4f7c3598b5882073b5405680b50206110c08f81c10566240c44d88b903162c049ef86b316ed062e21c839301c905a600897b301da015a08fc1030d5a505c08f4127a7be2e7208fc0111745040e05680b508720e4c59f8b4326fa240c44d88b901ca019c0e040e5ad6e2754b3d40ad874a0de435680ad087e009c50c944501ca2cfc0608b4326fa1acc4818b4911361c34b9c9417028503961d28379015a10fc3568a19288a03945a080998e521c3c9f881c10c7e2d1c18e863901310396056843f288a032e06596090c862d1a056c6ad074a0de45d080e5288a11645a783892aba11bcbb4890f05ae015c42a88ed1726040c05893a30159040e1c4955d121e215416b88ed17261acc5cd864f02262dba072cb4f07121ab45d083a506f22ea4bb480572f66243c42a8fc70362049c08f80b10206039416b411f83624e8c08f96b105ad049e5a783a506f21ab45d083892ed2015c5d497b3122211743c387a7171222e43b983a516fa170cb3d8fe711ce0eb4a268f2081eb0604022811081d3191c5a340e5ac125ac2065c6490381004620687870df21dbc35680112ea61a1c22f805705ae032c5b580f50e5a049c12a837d038218fc5c784232a99032e3218649171e071c0a14011881a10fc00880b527be039202ccb7f16a20c04a0e8ba90ede4d9c37e871b06d2241445f8735106a06b408789031172228c41d86bb0d721ab45d1805912ae254c16d816901d207040c9967b03160feca5f88010fb23cf41a195fb0196116c01140e996a20c045d4876f06d2016413886ad17461acc5ce9417018203a4385868d008a0d620b4c6ad17462d440b4819303020b5c1a38a68832707041e885c30c2617dc26c857b2f6e2dc20c8cba5174e29345a6418f961a2c2c5878f4d15f506362e881898a7605ca0c3c40b01d6016a0c2c1f301d505fe172845d0e4a1eda0bbc4db2dd505ce26d862e82a73694023cda702a61024023864d17e5054e0a980671b31054e6d386430c9e367c5f982a3095e2cfa023c047167d00ce32d861d02e600cc62482a324fe057c62e8c332c1230545f88c250cca26ac4d7866926fa241462d81eb117e4bac89391bf0d761ae40a995ec82e7505c66640338cb60b5c6128c5d0ede30cc2e28c5d0c4218443348c5b252a240c47e889b115a)))) (q (q (ReplayFast.packedGroup 6 0x6dc25b955d08b248f45198bab01262f145368463288e2182062cbdb0172000c0628d350c8a344c06593f10fdd032e6a480b917b6031469a8d211a0a100455b40c59a92000cb0480571a0a0b744828885018a344c95c814e818b4e8c3f740b98196352405c80c50197000c02b818702d9031669a8bdb1a5a192c6898d2100ae01a430985c31a0a0d2c0658ce4817302e45ed86411a5902e631f8647179d01e610f8140805b1bec096401388ea004a006c4af08f1000e00680031cfd00360168647001900b6001802d185e03ac5bd402d800602e4617400d805a01e405c8003185e00340018b7b054635c40628e7f0366112c0b192ff2c1224245298dfe8173000c0f98b7a80f3000c024402d800601240018029185e398c3268e7e805303ac23a80108007000c01481f9005a1034077402d80f200b4014864d005a000c0a18003017234a4014802d08be03143bb8445083206cc65a869b2ed2243c51640b980f20b942068029005a118400180c511f6004203cc003005207e407740698c72044c26a402d805a00a400181f6805b00b49658ba71b2a00b40018e9d0b86031422581550c26321c1a5889b1c4a240c31c84ad285a445c2288cd2805b000c74e80c51bd62e9c01685a48077170c3c58c87113e01e2016c0031d3a03146f58ba7080e0e4c1d284450b862b4456a87770c261e2cbb88905120620d444d88b901ca5adc2f0879f08aa052c0a8850b0592334c1ea95fb0e0e0b7c4244003805a000c32380288007031401686210f2e00a40fc8777174e06d40018393080e4b2c6f581d7088a128c71280690f921914099803b1cb21b4c0a585b30fe20e7c22c8f4f2772045439680f28077202c5d380c5088a00a40da803b048607c2034c0c5088a241c76087af19a65444a94403b80522e9c0da85c5018a1ddc44f85e300d2048a001c029174e06d42e280c50c42000c6ca8da1089600ac1708deb1c4a544c3858cd30e0e50bc9c78645120e12d472c880b029900b601480c5005a2e9c75882a32c1236546d08e2514a623f44839241101603142258373001900b6016803b081a02e40068b908173544c3c38029018a4f24a1988fd120e481c405940907ae07e46c18d3102aa4bd41b281b12f963aa201dc02d00523ea41bf8787018a1ddc22f88dd071203fc59c402d8f2e00a406282a317224b2c6ea872108be10646988cbf29ea11b401d402b837e0e5421f83890d8a1b0c21293032cc100a601482d704b600ac008846f008a060496b88970c4500ae5d3847510de04aa014c0c5030a267c4cd80291802111462d802d281e2f5c482890311fa20d444d88b9240e00ac5f6809d080e0e4c00a80ed1876314cb3d888d2d6e039435396bd259e1ac435784b50296054422a8c4d082e57ecb7983d5177e324c424402b818a3004222940f1206211444d8c5b005a2f5c23687870e2a321c3f68c4518760ffc2e887970056045401ec4db00ed00a60c28c5b081a03143bb8787030e2fb4225815527a6240c48388b910165e24a898467177e1c1c014833729664bd462981b10f5a045c0f8846301722852014c0c50e0e112c9e989030736226c6438c3b0f2e24140aa840d17ae0b6c0068c452a36171432180951e3200d425a8611282e174c01c8c5313c600a435381591e82313460885b3007903260fc80e6818b031462c80c903e62e92062c0c51d5e191c76340c58192031462c8ec70c9e063472b40cb849e016a064cec71d3618fc3268eaf18b2031603e8ba4815b02b48d58221215d02f624d84db091202f4008953f018a20c405a960d296203e2062c489086251c40b096371b6228ba05ec48901e902ee09f8147153a0fcc3f994fa815b0834bd1408397863d7462e407588fe03ea037c4db19fd017e117808280bb029c09f822f2a7e0ebca1180812cfe592a023c9f705ad0106a598c548037006c16b402185ea0be4010403f8df226f435a4035982e0b5c6118c2112f225d401a803f05461c445f080410896059c24a84970922136c884910f21ee1ae4349403f98420b5c6128c19007e2fd46118721043500fe6118c210df20b5ca77890311364b2c6438be0806b306c01a8c190c7e309201ac5c51846308437c82d729de240c44d87770f2e309400a8be1008215e422581670bc6124426d879d221d00c6018803506ad005601f87170ede1e1c20582a30f2e0b5c0eb929511fa101c90392b308b2542c7cf95bd08aa011c31d8015092e031c19194a90809011e1518797007e1c5c3c3876f252a23f490392b308b25e9c203950b2b7a331c134802b072619540bc86ad081601d4023805d01da02f202ecc430c86307a023d41705221cb407993b8807f102c1c982a3013a30046228c2f0c86308420382d7007e1c8402e8bd7156e11b43968c112a16071499b403f85ae075c02e803e806700cc5ec861d0c3609acbff403398621dc462c87171806184419b845d00661acc46a8439189e0ffc023839326d6017c16b404798062fbc21e82d6806700cc3c380bb015a00945ec8c0306ea2fba012c71701921e5c3c3861d0c3618442f597530df2123422c8065120a240c442888b117e22e43cf86b90d761ab41ff8403052200aca0b815b004a040405e96090a9e031422e896d2fd2011c03785230b46152c97992eb10d6041c3bf8586818b153c4b28bcb179201bc3e185230d6a) (q (ReplayFast.packedGroup 6 0x1ab430985c32cf6310c1ff8795003100fea0b807a805f006c56989071016240c45c889b120a20d43c38577007e12c416b806903620104bc4802f02aa4e5432881f502161572020d513176a0234bed86ad083d00fe00d82cf007e2fdc50086ad296630b201fc03f0312006c16784590f0e174406b86ad00820ac461c403f80362b4c481889b005f321c16b402d803600540178015003a2f9c012801b0ede4a741678905106a00b40a4806a805b544c5d682d700d22f7cbed80b906ca06ba012c01b003a005401a802517ce00fc167864917ca1ab4b048beb17be52cc2d18065005a2f1201fc015003600be019802e804b006c09a80350c92005400e801b01061c5c3c386f915a6240c42288b90d5a5e24012840d09ba2514049803f019a0144132403f95a6241445f888b110a168c97585230df21dbc35d86b9007e15441e780e0812730e4a59804080a358245e494b3181d00fe37c8523007e15442c3810d00a258b43bf40258f0e005400e801b01062b4c48188b92f12241401a88bf0d5a222c16786490e2e024c5fd8bf914321744b0487972966054c1b880250b464bac2918605067e5b02049c01b15a6241437c8035117e1ab441d88352a26024c4c68bb905f60da413382db035a1aec35c873504e60964a5f4093aa26006c5698905006a22fc35689071016240c422883b0ede12c416b81b102aa4e540fa87390216094440787d91046118c0498369288e129c16d86bb054216041a24093806a04244ae960917625f349754083806a006c5f1804901262b4c16789050c9222fc61386ad2c1230b405594b3179a28041b4808281272f8c00d8033087e2fda00ec015003a190c01a408397ee544c5da401d8c7e1ab400e8be5282e2faa00ec01b0c7e0b7400e8903108a226c2bb86b3072e011e310801b0ede0b5c2259239012a05543ce84b5076a0ee41c382710d221a3c3a6870b0c765b242489731153d007661394170d5a30b200ac01d008e10e400182d700361dbc94e89031172228c44d8787059e005402d83a501061ab43248093185a03b45008bf681275adc30985c3111a59ec0a886bb0d7204ea041c01b0ede4a7447e8bf902fe020a023c05b0f0e0e9400d820f0296000c00a804705ba240c47e889b240e5adc95a8bf908ba020e3568092808f016c5fb801b0d6630ac9ef8bb5149a2f343568046803b006c619801d0546000c1ad8c3f0df2016c2e18c050136083c0a586b318a24f7c0418f1881371e2c2e1801b0df226ac4d7809d074a1dbc21c8455253a0b5c5e1890512060b7c41a889b1172178c446879f0d661aec35c8151096a57ec62888490d2100766198c490006136c3568c5700b603b46028bdb003a125422a81d729ee45ac1b48bc2803b016c602801b0b8a0b7448186ad18ae03b45ed82e5072622e444d88fd0df21dbc10780e5029630fc2f386b3282e12d46288035277e02fc041801c80db01b4624409397ca2f3c0768c38808f03b4616404197f20dd45e74039826a006a019c2d72a26024a016c38f2a262eb200fd8110037006c3d5801f0f2e544c02d8bc117de010409b85d12c1212c4b2080dd05ae304c61884db09a5006e00f8c5d005a1e1c00d92b319ea00cc01c84db008e04dc97097fe808f17444d8927e8037000c00d8c03008e0d943568c54808f006c6018913117e00b400f8c5d2a262f045ff86fd0e6a5ffca0b80350b46304cb0480ca8037317400d8c470c8600d4020c01f282e5ffa00dc2d7121e215462e801b003e0a8c5f783891f8e2f6421e80e68037000c00d8c310ee22444422890f003e31743c389a71346010404d86d1083a0b7c17384150b8a17242e386b30f821efc6238821100e0a8c0e18bef0fda0fe458f401b83621034488801f0d9a006c00f85230a4a00d49118c468083007c62e80410ce231540238c47282e066a023c01f18ba1e1c1518bef2966011c5ec4041922631743d1802d03621034488801f0daa1bec00dcc13003630c462e87870f462fbc1c4812f11c617045098c4680370a8c00d402d803e317439287230e3a2f6401a92e118a9007e62e9357003e00b40d88176805b00b46018041121e215462e878705ae03a41c4843d13ee10940678bd881d32fbc61e80411222226c45c802d2ffe0e4c6018c5d0f0e30c4a598bd9139a10e4072402daffe010448888b91136244c45f8c3d18ba269c4d1836517b2007c9ab8c31000659ec16b80690d761ae4609802d190e5adc0a895fa808301046018c5d187a192401a801f0006557422c823503a2073c17f97fe808303bc0208c5d0f0e5df45ec840d2ffe03a4bb4843a81df31741c48bef0f0e5df45ec80e981da5ffa020c04118ba1e1cbbe8bd910ae039e21280cf85be2f04bb497fe808330f462e878728fa2f646188c5d0f461dc42e1940d0081032e0cd8c46818b560c25040b9800602e406280cb019e2f64699864f0ba2062468840cf8ede032c0678bd10092193c68594171a5e0d3c10c820d00b6015c66e8c63172e4e52067d60900ae318c48288fd120e2214903880b0d5a557422c82350362033c5e48bd52a26505c5d592b90069033e151864f041a033c9ca8cd92746337a067cd1b282e341a066cbd12c122f22065c6470c8600d40658bc927e21ab45ea40cb97b22f343bb929511fa481c481884500ae1be44b28961081a2adcb5f81b10376) (ReplayFast.packedGroup 6 0xfa41f0914b08ce0034008802f07a5007e8a58015001e1ea4000813f2c0e508c202800701020dac928801f00260a2c02a921f004200b40078043002900860458483064e5874397401f8002005400889c30065003e00f817709b649449128769001e0084ac1849d092e038c1e9805500190086007853b003e01a400184db24a205dc91280850eb600840c687a90046009c20283631bea4dda013c5d90eb61da43a99251002a14ec7d38edb005a00940088057146e060ca8981d107b601cc06b9719145e387c157812506d21a4473c4023802a036cade84051db60092007c01f09b605dc912875b004200543d4848b001e036cade84051db63cc2010c72d003e05dc26d9251244a004c236875b0bb20034972802127ba3e7a00fc177003b01f40e680190019002698a8024800b075c004400180120054334801d003e000400684070222004406f84db0009007e00e801f001a002424b9210803f56f41078497001100762458009802a002426d8ef513321b6c00e86ed122e5aa45218570803b1ea431d8f348013005400483c90296094c007c47f08ce083c0064009802a0024ade8046801305d401e800f001a005400480c7008a00fc00e4009801a0a8c00383230006005c0118717041e007c323802700122e4a007c03d02ea00e40078323006a007402284690c0e16349824035807200f41cd9513006a180430183cb04ee02a42b48434807300f40208405073617fc01ac039006a11fc21a4041807a05d400e8405008a00fe23f8236807b00f401f8040808f136c77140418002003201fc03f007a00342028467257e555401a403f807a00347ea8035258100f626d81750646016c00840018f560054960846725ea1b7c373801d0002037a01cc39b086e00d637386f102360bdc0478594804b0094015c079212e082c89e401f88aa1144006401d81f608ec00a401b8036112c2238c6c8037317c2268ce2801b00ac245802b092e00ac24f801b003e24ac01a8379007200343a182ab06550036015849f006a0de400e803d09e6501c00f98190036075c00a8069001a5944030403d806a007400d80150c9e3ed201ac02b003e006c00a8035037200e401dc04b042500e600f802b00363d840eb819d027e174401e40358056007c00d81d70a7600d40ce84db250d00d600d802b093a007c26d81d70a7602ba015c01b003a007c015803900760de40eb803f0942497401a84db0c5e222491286dd0dca207c006403f8036007400f802b007200ec1bc837b262a0034ac9892b002a05c4044813f0166076201dc92b002a02b4972807f02ea04e406940398036007c495801500722a5c0ba84db1e6100e601d802b0036007c00e803925c900ee244802b003a01bc015801b003e3d8400a924902be29bc04383792ede036201cc13900dd00d60eb892b0ea61d6c3158062805f075c00a847f09b600b4972935f028e4892015c01b003a007c015802f002a11fc26d8033a68600b410f807f1b1d00beac9801e805b0c349a1402b8036007c4958175152e02cc23f801503b2009603c820d0442423a00fc01b002a00b4015801f08fe26640ba8252803f00b4012801b002a007c7ad82011ef5007e016801b002a009433c92490056007400f8175050500ae00e802d0056006c0169249004a005403a8678805b125c012801b002a00b410b8221091645ca016c025005a428c00d8f5b02ea007400a848b009a136c924817c805b009400e801b002a0864245804d218a3f4492481cb1e19009600e802d004a00bc00d80150c8e5142016c25d093e0de421c8033006a14e401640359b1200b2019d451003a006c00a8647005f00bc8208d84805f112c21e8dd6805b136c31940258036005406487a9003a00940ba802b89b60c8a012c01b002a032400e825309b603f200fc01d0036005433c8ff1249205d411b401d8006007c00e80b500360044b048017002a12ec02b80b7018205ac3278b60803f004400e85d1002e02d41c4801b002a58245d480b108be505ca3b80b7174206c402b885d24e5007600d8015003a2e4c3238ba8803b02d400b843f15a623f4903801b002a12ec02b801d08be4b3ca5980a4803b2e540158b7e803712bc008825b038e01140cb40198546004200ac003002a00645f88c33135e006c37c801d0c420094366873d003e00d401685eb2c12305414a937d120a240c35d86b9110a22fc45c855125d65e244f688bd0ca500b600c80250e8e00545f88c33003630fc01d82d6803f0064012867118ae19bc6288745003a00545f88c330036044ca0b8c1506b6007a012c01500322fc4619801b0f42009401a802d282e0d6c61f878b0b8600e41c68ad2805b00646554025803232ac00c8c33002a2fc400e80250e3215dc4d589af00361be43d0802d0b8617242e38c3f2c12305414a937d0a46241448186bb0d721b5444288bf117252cc2a892eb2f122f6c086809705c64952016c019186600545f8801d004a15dc00d86f90f4228d4602951300660d945e18ad317b6240c1c783a9052a58241ad402580361cfc3c58c3f2c1230543cc801f86960b5a00ec0191866312400a806d17e2006c16e8903108a226c023401980361be400e8025005a00e45698903114622e4017804900322fec26e838917a2007c01f8c34803f17aca59801e8033012400d82cf08b21e1c1cd803f186a))) (q (ReplayFast.packedGroup 5 0x2e005844f002f004c00784af000200540038459092e136c00b80251e8249240164017801e12bc00095cd0039002e00384590016096c000839b085e524c09f95408017116400580168013002400a401787365cea005c4592a26004c2508385145e136c1548ac5286202ec09492cb0cda59e40054013acfe125c26d8007001e4bd4a898019002a4f5c22c8013003a00b4ade8016803b003c00a805f0039004605080a70021002e005800e803b564c0984019a7ae12bc0074017a7ae12bc00a84590049004e9eb800f095e005422c95a51e820092008c00f004a56f4044400f8006004c00b8011001e113c23592d9017a101c0628e36802f003c35b8013801e004c02d80168027103400c8000801f0034a89800f001a02d400f8ad311fa481c0098057004600843c39409002a001c437801c8043136c011801300ae1c6c05a800f003e2b4c47e9207120622e448288bf107620d43bc87a11f7620e41b482db04ce06b439a82c3021e1e1c35c85a12812008400a857704b61014308879f0806009cb3e87e5009e0d12013c369054a0162011c01300ae1c6c05a800f003e2b4c48288bf1f762c3c1b487350b4220d413382712c062e7416d883b18f2015c010872911ea166c06a824506890086003811c8027003423480210026003435683651745004e00684692966136c00986ad014a008619c8274803f00345d4878702ba2c3404c80570042502400f80148043015c5d489131076008400a8461284223441228b6e804300345d4801f88ea07b45c9400f8042008c051800f003d008ea89800c8043003405a801f000e544c2248b050146191c4378014801f02d42248439001a544c26d8b030c7e2c14007847b0595007e006951302ba007c0108b88803f028c3c3843904be2c34006801f00ae119ca9f92110046005421881c9282e074c0584023a81211844899417107650845b74021801a544c051863f000e2e4a00fc00d08d24e74973872b2a7e1d540a280530162003ca0b8b930c7e2e2200ec06716090066006801903ad001e00f800d000e007401480012b06046200fc01d005200040e7839b08ce001c26d849700e210ba00ec007054617443cb9609001a07841cd95130f06119c334849d065a0fd4b1f95450d1e1b740b94007803a0a8c00684750002073c3cb85d1001e007c202832d000e49449438077006243ea00fc01d05460034233847500020744b04951301a200543cb8579001e136c02280130122119c0168044803b00a400e800f00024d7c1b58df50809007600e801509b6007c798401d803e007411c401f80520004a11801f010204fc0108fab0905008600094230102) (q (ReplayFast.packedGroup 3 0x524a004c1f90012001c7a04009ab7a003c233800309b64d0a001c0130006002c0008743001e00540038459092e1274a8980f7073610bca49813f0076028c230801a800711640058001002a001c00984db0022002401295cd00061284227801c8007002c00a8459002600040048003092254fcb3a820d043e02e489a833b18cd004622c800b00020054003813f00b6005c00881d480171ed4007400388b20064001800b001e12bc0ed80ea8017005422c80192a7e002c009849d0936544c01b8011003e009451b813f07c64a64351401f802a116401b800726e23b6c106821f01721ca4a0b805d226e0da406140198922) (ReplayFast.packedGroup 2 0x3c001800504b6000c02d8001000e075a002c18500b6001c0024003801a12bc00a81f9000200240fc805b08ce000c00584db0056003c3d581752b26027a005c00f03f2016cc0c951309c6002423380030016156c3a1400b892e0182004c009092e07e409f8537000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37282 : (runProg 6 (evenMask 217) (s37282,get4 s37282 0) p37282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z284 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  intro h46 h47 h52 h60 h64 h78 h91 h96 h106 h112 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s37282 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R Z6674 u46 46),(R u1 Z4 1)⟩,⟨(R u47 Z709 47),(R Z4310 u127 127),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u60 Z1409 60),(R Z4975 u120 120),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2230,(R (R Z5670 u106 106) u126 126),Z2230,Z2230⟩⟩,⟨⟨(R u68 Z168 68),Z3671,Z6889,(R u68 Z168 68)⟩,⟨Z888,Z4600,Z888,Z888⟩,⟨(R u96 Z1637 96),Z5106,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u52 Z2573 52),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z334,Z3875,Z7108,Z334⟩,⟨Z1076,(R (R Z4758 u78 78) u106 106),Z1076,Z1076⟩,⟨(R u4 Z1825 4),Z5253,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),Z6061,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4084 u106 106),(R Z7384 u46 46),(R u91 Z538 91)⟩,⟨(R u96 Z1219 96),(R Z4868 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 Z1986 47),Z5392,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2981 121),Z6322,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3495,Z6748,(R u65 Z23 65)⟩,⟨(R u47 Z725 47),(R Z4407 u120 120),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1470,(R Z5008 u120 120),Z1470,Z1470⟩,⟨Z2295,(R Z5701 u127 127),Z2295,Z2295⟩⟩,⟨⟨(R u65 Z206 65),Z3716,Z6917,(R u65 Z206 65)⟩,⟨(R Z941 u27 27),Z4629,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1653 96),(R Z5146 u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2663 u116 116),Z5823,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3976 u78 78),(R Z7148 u46 46),(R u68 Z372 68)⟩,⟨Z1114,(R Z4779 u78 78),Z1114,Z1114⟩,⟨Z1871,(R (R Z5276 u106 106) u127 127),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z6133,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4108 u120 120),Z7434,(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),(R (R Z4896 u78 78) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6386 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z6783,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z757 u111 111),Z4517,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1508,Z5030,Z1508,Z1508⟩,⟨(R u47 Z2414 47),Z5727,(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨Z249,Z3757,Z6976,Z249⟩,⟨(R u4 Z984 4),(R Z4693 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1729,(R Z5170 u126 126),Z1729,Z1729⟩,⟨(R u53 Z2722 53),(R (R Z5864 u120 120) u126 126),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4016 u78 78),Z7195,(R u65 Z427 65)⟩,⟨Z1146,(R Z4815 u78 78),Z1146,Z1146⟩,⟨(R u117 Z1917 117),(R Z5305 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),Z6210,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z619,Z4168,(R Z7479 u46 46),Z619⟩,⟨Z1325,(R Z4919 u126 126),Z1325,Z1325⟩,⟨Z2083,(R (R Z5547 u106 106) u120 120),Z2083,Z2083⟩,⟨Z3325,(R Z6480 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3608,Z6830,(R u4 Z150 4)⟩,⟨(R u1 Z814 1),(R Z4551 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1573,Z5062,Z1573,Z1573⟩,⟨(R u112 Z2495 112),(R Z5756 u106 106),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z302,Z3832,Z7059,Z302⟩,⟨(R u53 Z1033 53),(R Z4735 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1789,(R Z5204 u120 120),Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z5994,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4053,Z7302,(R (R Z488 u78 78) u106 106)⟩,⟨Z1179,(R (R Z4848 u78 78) u127 127),Z1179,Z1179⟩,⟨Z1966,Z5364,Z1966,Z1966⟩,⟨(R u121 Z2940 121),Z6262,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z655,Z4233,Z7655,Z655⟩,⟨(R u91 Z1373 91),Z4941,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2157 u46 46),(R Z5576 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3378,(R Z6554 u46 46),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3451,Z6725,(R u1 Z9 1)⟩,⟨Z713,(R Z4382 u106 106),Z713,Z713⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4992 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2238 u111 111),Z5675,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3679,Z6895,(R u68 Z172 68)⟩,⟨Z901,(R Z4605 u120 120),Z901,Z901⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5111 u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2606,(R Z5794 u126 126),Z2606,Z2606⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R Z7114 u46 46),(R u4 Z341 4)⟩,⟨Z1093,(R Z4763 u78 78),Z1093,Z1093⟩,⟨(R u4 Z1833 4),Z5259,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),(R Z6086 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4089,Z7401,(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),(R (R Z4874 u78 78) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2004,Z5403,Z2004,Z2004⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6330,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,Z6758,(R u65 Z27 65)⟩,⟨Z736,Z4470,Z736,Z736⟩,⟨Z1476,(R Z5013 u106 106),Z1476,Z1476⟩,⟨(R Z2320 u46 46),(R Z5708 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3729,Z6932,(R u65 Z213 65)⟩,⟨(R u91 Z952 91),(R Z4635 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1689 65),(R Z5151 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2669 52),(R Z5828 u120 120),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3986 u78 78),Z7173,(R u68 Z379 68)⟩,⟨Z1120,(R Z4785 u78 78),Z1120,Z1120⟩,⟨(R u53 Z1885 53),(R Z5281 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),Z6149,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4116 u126 126),(R Z7440 u46 46),(R u68 Z589 68)⟩,⟨Z1291,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1291,Z1291⟩,⟨(R Z2051 u48 48),(R Z5532 u106 106),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6422,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,(R Z6789 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z779 u32 32),Z4522,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1518,(R Z5035 u127 127),Z1518,Z1518⟩,⟨(R u47 Z2418 47),Z5738,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z264,Z3780,(R Z7018 u46 46),Z264⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4706 u127 127),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1738,(R Z5181 u126 126),Z1738,Z1738⟩,⟨(R u53 Z2728 53),Z5914,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z436,(R Z4031 u78 78),Z7228,Z436⟩,⟨Z1158,(R Z4820 u78 78),Z1158,Z1158⟩,⟨Z1937,(R (R Z5312 u126 126) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2928 57),Z6234,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z639,(R Z4182 u126 126),(R Z7527 u46 46),Z639⟩,⟨Z1329,Z4925,Z1329,Z1329⟩,⟨(R u57 Z2093 57),Z5554,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3337,Z6506,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3632,Z6842,(R u4 Z155 4)⟩,⟨(R u65 Z840 65),(R Z4558 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1581 96),Z5068,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z5762 u106 106),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨Z315,Z3840,Z7068,Z315⟩,⟨(R u53 Z1043 53),(R (R Z4741 u78 78) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1797,(R Z5225 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2747 117),Z6010,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,Z4058,Z7333,Z493⟩,⟨Z1186,(R Z4853 u78 78),Z1186,Z1186⟩,⟨Z1970,(R Z5371 u126 126),Z1970,Z1970⟩,⟨(R u121 Z2944 121),Z6274,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z663,(R Z4250 u127 127),Z7736,Z663⟩,⟨(R u91 Z1379 91),Z4946,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2162 u46 46),(R (R Z5582 u120 120) u126 126),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3386,(R Z6586 u46 46),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3470,Z6736,(R u1 Z14 1)⟩,⟨Z717,Z4398,Z717,Z717⟩,⟨Z1450,(R Z4998 u120 120),Z1450,Z1450⟩,⟨Z2242,Z5682,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z176 1),Z3691,Z6905,(R u1 Z176 1)⟩,⟨Z911,(R Z4614 u126 126),Z911,Z911⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5129,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2610 u116 116),(R Z5805 u126 126),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u4 Z351 4),Z3883,Z7128,(R u4 Z351 4)⟩,⟨Z1100,(R Z4768 u78 78),Z1100,Z1100⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5266 u126 126),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R (R Z2805 u120 120) u126 126),Z6114,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u4 Z560 4),Z4098,Z7412,(R u4 Z560 4)⟩,⟨(R u57 Z1254 57),(R (R Z4879 u78 78) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2016,(R Z5411 u127 127),Z2016,Z2016⟩,⟨(R u57 Z3013 57),Z6354,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,Z6768,(R u65 Z31 65)⟩,⟨Z743,Z4490,Z743,Z743⟩,⟨Z1496,(R (R Z5019 u106 106) u126 126),Z1496,Z1496⟩,⟨(R Z2344 u111 111),(R (R Z5715 u106 106) u126 126),(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨Z225,Z3737,Z6937,Z225⟩,⟨(R u91 Z961 91),(R Z4648 u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1700 65),Z5159,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 (R u52 Z2675 52) 60),(R (R Z5834 u120 120) u127 127),(R u60 (R u52 Z2675 52) 60),(R u60 (R u52 Z2675 52) 60)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4002 u78 78),Z7182,(R u1 Z392 1)⟩,⟨Z1126,(R Z4790 u78 78),Z1126,Z1126⟩,⟨(R u117 Z1900 117),(R Z5288 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u52 Z2865 52),Z6170,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z599,(R Z4120 u127 127),(R Z7449 u46 46),Z599⟩,⟨Z1305,Z4909,Z1305,Z1305⟩,⟨(R Z2056 u48 48),Z5537,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6453,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3586,Z6818,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z783 u32 32) u48 48),Z4534,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1528 96),(R Z5046 u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R u47 Z2423 47) u48 48),(R Z5743 u120 120),(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩⟩,⟨⟨(R Z279 u78 78),Z3800,Z7044,(R Z279 u78 78)⟩,⟨(R u68 Z1008 68),(R (R Z4717 u120 120) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1761,(R (R Z5188 u120 120) u126 126),Z1761,Z1761⟩,⟨(R u53 Z2734 53),Z5966,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z453,(R (R Z4042 u78 78) u126 126),(R Z7261 u46 46),Z453⟩,⟨Z1165,(R (R Z4825 u78 78) u127 127),Z1165,Z1165⟩,⟨(R Z1948 u46 46),Z5335,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2932 121),Z6246,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z645,Z4206,Z7633,Z645⟩,⟨Z1336,Z4929,Z1336,Z1336⟩,⟨(R u121 Z2121 121),Z5560,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,Z6536,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3639,Z6850,(R u68 Z160 68)⟩,⟨Z864,(R (R Z4574 u106 106) u120 120),Z864,Z864⟩,⟨(R u96 Z1587 96),Z5074,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5767 u106 106) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z322,Z3859,Z7073,Z322⟩,⟨(R u117 Z1058 117),(R Z4746 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,Z5230,Z1805,Z1805⟩,⟨(R u117 Z2751 117),Z6034,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4073,(R Z7349 u46 46),(R Z518 u27 27)⟩,⟨(R Z1204 u32 32),(R (R Z4858 u78 78) u127 127),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z1974,(R (R Z5378 u106 106) u120 120),Z1974,Z1974⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6298,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4274 u106 106),(R Z7755 u46 46),(R Z675 u46 46)⟩,⟨(R u91 Z1387 91),(R Z4951 u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2196 47),Z5654,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3413,Z6610,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z6740,(R u1 Z18 1)⟩,⟨(R u47 Z721 47),Z4403,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1459,Z5003,Z1459,Z1459⟩,⟨(R Z2264 u48 48),Z5693,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3707,Z6909,(R u1 Z186 1)⟩,⟨Z916,(R Z4619 u127 127),Z916,Z916⟩,⟨(R u96 Z1649 96),Z5139,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2639,(R Z5810 u127 127),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3954,Z7137,(R u68 Z365 68)⟩,⟨Z1107,(R (R Z4774 u78 78) u106 106),Z1107,Z1107⟩,⟨(R u68 Z1857 68),(R Z5271 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),Z6126,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4103,Z7426,(R u4 Z566 4)⟩,⟨(R u121 Z1271 121),(R (R Z4890 u78 78) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2026,Z5521,Z2026,Z2026⟩,⟨(R u60 (R u52 Z3060 52) 60),Z6370,(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3534,Z6774,Z35⟩,⟨(R Z753 u111 111),(R Z4498 u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1500,Z5024,Z1500,Z1500⟩,⟨(R u112 Z2376 112),Z5720,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z242,Z3750,(R Z6942 u46 46),Z242⟩,⟨(R u4 Z976 4),(R Z4678 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1718,(R Z5164 u127 127),Z1718,Z1718⟩,⟨(R u60 (R u52 Z2683 52) 60),(R Z5856 u127 127),(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4010 u78 78) u106 106),Z7191,(R u65 Z418 65)⟩,⟨Z1131,(R (R Z4795 u78 78) u120 120),Z1131,Z1131⟩,⟨(R u117 Z1909 117),(R Z5299 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2917 57),Z6193,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z607,Z4146,(R Z7464 u46 46),Z607⟩,⟨Z1314,Z4913,Z1314,Z1314⟩,⟨(R u112 Z2065 112),(R Z5542 u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3317,Z6462,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3594,Z6823,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z792 96),(R Z4539 u120 120),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1553,(R (R Z5052 u120 120) u126 126),Z1553,Z1553⟩,⟨(R u112 Z2491 112),(R (R Z5749 u120 120) u127 127),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨Z290,Z3826,Z7053,Z290⟩,⟨Z1023,(R (R Z4730 u126 126) u127 127),Z1023,Z1023⟩,⟨Z1765,Z5197,Z1765,Z1765⟩,⟨(R u117 Z2738 117),Z5982,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z462,(R (R Z4048 u78 78) u127 127),Z7296,Z462⟩,⟨Z1175,(R Z4843 u78 78),Z1175,Z1175⟩,⟨Z1959,(R Z5353 u106 106),Z1959,Z1959⟩,⟨(R u121 Z2936 121),Z6254,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4219,Z7645,(R Z649 u78 78)⟩,⟨Z1340,(R Z4935 u126 126),Z1340,Z1340⟩,⟨(R u121 Z2128 121),(R Z5565 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3368,Z6545,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3645,(R Z6870 u46 46),(R u68 Z164 68)⟩,⟨Z879,(R (R Z4587 u106 106) u127 127),Z879,Z879⟩,⟨(R u91 Z1596 91),(R Z5084 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5779 u106 106) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z329,Z3866,Z7083,Z329⟩,⟨(R u117 Z1065 117),(R Z4752 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,Z5247,Z1815,Z1815⟩,⟨(R u53 Z2755 53),Z6044,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4079,(R Z7366 u46 46),(R u91 Z529 91)⟩,⟨Z1209,(R (R Z4863 u78 78) u106 106),Z1209,Z1209⟩,⟨(R u47 Z1979 47),Z5385,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u57 Z2953 57),Z6310,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z705,Z4294,Z7818,Z705⟩,⟨(R u91 Z1391 91),Z4970,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2217,(R Z5663 u106 106),Z2217,Z2217⟩,⟨Z3420,(R Z6638 u46 46),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,Z6716,(R u1 Z5 1)⟩,⟨Z710,(R Z4311 u127 127),Z710,Z710⟩,⟨(R u60 Z1410 60),(R Z4977 u126 126),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2235,(R (R Z5671 u106 106) u127 127),Z2235,Z2235⟩⟩,⟨⟨(R u68 Z169 68),Z3674,Z6891,(R u68 Z169 68)⟩,⟨Z895,Z4602,Z895,Z895⟩,⟨(R u96 Z1638 96),Z5107,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u52 Z2576 52),Z5790,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,Z7109,(R u4 Z335 4)⟩,⟨Z1082,(R Z4759 u78 78),Z1082,Z1082⟩,⟨(R u4 Z1827 4),(R Z5254 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z6070,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z541,Z4086,(R Z7388 u46 46),Z541⟩,⟨(R u96 Z1222 96),(R Z4870 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z1988 47),(R Z5393 u120 120),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6325,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,Z6749,(R u65 Z24 65)⟩,⟨Z732,(R Z4408 u120 120),Z732,Z732⟩,⟨Z1471,(R Z5010 u126 126),Z1471,Z1471⟩,⟨(R u47 Z2306 47),(R (R Z5703 u120 120) u126 126),(R u47 Z2306 47),(R u47 Z2306 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3719,Z6922,(R u65 Z207 65)⟩,⟨(R Z942 u27 27),Z4630,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1659,(R Z5147 u127 127),Z1659,Z1659⟩,⟨Z2665,(R Z5824 u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z373 68),(R Z3978 u78 78),Z7152,(R u68 Z373 68)⟩,⟨Z1116,(R (R Z4780 u78 78) u120 120),Z1116,Z1116⟩,⟨(R u53 Z1874 53),Z5277,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z6138,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4113 u126 126),Z7435,(R u68 Z583 68)⟩,⟨(R u121 Z1280 121),(R (R Z4897 u78 78) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2033,Z5527,Z2033,Z2033⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6406,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,Z6784,(R u68 (R u65 Z62 65) 68)⟩,⟨Z758,Z4518,Z758,Z758⟩,⟨Z1509,Z5031,Z1509,Z1509⟩,⟨(R u47 Z2415 47),(R Z5728 u120 120),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨Z250,Z3763,Z6985,Z250⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4701 u126 126),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1734,(R Z5171 u127 127),Z1734,Z1734⟩,⟨(R u53 Z2724 53),(R (R Z5865 u120 120) u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4020 u78 78),Z7196,(R u65 Z428 65)⟩,⟨Z1151,(R (R Z4816 u78 78) u106 106),Z1151,Z1151⟩,⟨Z1924,(R Z5306 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2925 57),Z6214,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z621,Z4169,Z7501,Z621⟩,⟨Z1326,(R Z4920 u127 127),Z1326,Z1326⟩,⟨(R u57 Z2086 57),(R (R Z5550 u106 106) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3327,Z6493,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3609,Z6831,(R u4 Z152 4)⟩,⟨(R u1 Z817 1),(R Z4552 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5063 u106 106),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R (R Z5757 u106 106) u120 120),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨Z303,Z3833,Z7062,Z303⟩,⟨(R u53 Z1036 53),(R Z4737 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1790,(R Z5206 u126 126),Z1790,Z1790⟩,⟨(R u117 Z2743 117),Z5998,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4054,(R Z7303 u46 46),(R Z490 u106 106)⟩,⟨Z1180,(R (R Z4849 u78 78) u106 106),Z1180,Z1180⟩,⟨Z1967,Z5365,Z1967,Z1967⟩,⟨(R u121 Z2941 121),Z6266,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,Z4235,(R Z7674 u46 46),Z657⟩,⟨(R u91 Z1375 91),(R Z4942 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2159 u46 46),(R Z5577 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3382,(R Z6556 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R Z6727 u46 46),(R u1 Z10 1)⟩,⟨(R u47 Z714 47),Z4386,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z4993,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2239,(R Z5676 u120 120),Z2239,Z2239⟩⟩,⟨⟨(R u68 Z173 68),Z3684,(R Z6897 u46 46),(R u68 Z173 68)⟩,⟨Z903,(R Z4606 u120 120),Z903,Z903⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5113 u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2607 u116 116),(R Z5795 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,Z7118,(R u4 Z345 4)⟩,⟨Z1097,(R (R Z4764 u78 78) u120 120),Z1097,Z1097⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5260,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2785 117),(R Z6088 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4090,Z7402,(R u4 Z554 4)⟩,⟨(R u57 Z1244 57),(R (R Z4875 u78 78) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2007,(R Z5404 u120 120),Z2007,Z2007⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6334 u46 46),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R Z6760 u46 46),(R u65 Z28 65)⟩,⟨Z737,(R Z4474 u106 106),Z737,Z737⟩,⟨Z1479,(R Z5015 u106 106),Z1479,Z1479⟩,⟨Z2328,(R Z5709 u106 106),Z2328,Z2328⟩⟩,⟨⟨(R u65 Z214 65),Z3732,Z6934,(R u65 Z214 65)⟩,⟨(R u91 Z954 91),(R Z4636 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1692 65),(R (R Z5153 u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2670 52),(R Z5830 u126 126),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z384,(R Z3987 u78 78),Z7176,Z384⟩,⟨Z1123,(R Z4787 u78 78),Z1123,Z1123⟩,⟨(R u53 Z1887 53),(R Z5283 u126 126),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2845 117),Z6150,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4117 u127 127),Z7444,(R u68 Z590 68)⟩,⟨Z1299,Z4904,Z1299,Z1299⟩,⟨(R Z2052 u48 48),Z5533,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6426,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3582,Z6794,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z780 u48 48),Z4524,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1519,Z5042,Z1519,Z1519⟩,⟨(R u47 Z2419 47),(R Z5739 u120 120),(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨Z270,Z3782,(R Z7023 u46 46),Z270⟩,⟨(R u68 Z999 68),(R Z4707 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1744,(R Z5182 u127 127),Z1744,Z1744⟩,⟨(R u53 Z2729 53),Z5954,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,(R (R Z4033 u78 78) u120 120),Z7229,Z440⟩,⟨Z1160,(R Z4821 u78 78),Z1160,Z1160⟩,⟨(R Z1945 u46 46),Z5329,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2929 57),Z6236,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z640,(R Z4186 u127 127),Z7567,Z640⟩,⟨Z1330,Z4926,Z1330,Z1330⟩,⟨(R u57 Z2095 57),(R Z5555 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z6514,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3633,Z6843,(R u4 Z156 4)⟩,⟨(R u65 Z845 65),(R Z4566 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1582 96),(R Z5069 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z5763 u106 106),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨Z316,Z3841,Z7070,Z316⟩,⟨Z1044,(R Z4742 u78 78),Z1044,Z1044⟩,⟨Z1799,Z5226,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R Z6014 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4066,(R Z7339 u46 46),(R Z514 u27 27)⟩,⟨Z1192,(R Z4854 u78 78),Z1192,Z1192⟩,⟨Z1971,(R Z5372 u127 127),Z1971,Z1971⟩,⟨(R u121 Z2945 121),(R Z6278 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z664,Z4258,(R Z7737 u46 46),Z664⟩,⟨(R u91 Z1381 91),Z4947,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,(R (R Z5583 u120 120) u127 127),Z2189,Z2189⟩,⟨Z3388,(R Z6588 u46 46),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,Z6737,(R u1 Z15 1)⟩,⟨(R u47 Z718 47),Z4400,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1453,(R Z5000 u126 126),Z1453,Z1453⟩,⟨(R u60 Z2245 60),(R Z5683 u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3692,Z6906,(R u1 Z180 1)⟩,⟨Z913,(R Z4616 u126 126),Z913,Z913⟩,⟨(R u96 Z1646 96),(R Z5134 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2611,(R Z5806 u127 127),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z352 4),Z3884,Z7131,(R u4 Z352 4)⟩,⟨Z1101,(R Z4770 u78 78),Z1101,Z1101⟩,⟨(R u68 Z1848 68),(R Z5267 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z6118,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),Z4100,Z7423,(R u4 Z561 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4881 u78 78) u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2022,(R (R Z5413 u120 120) u126 126),Z2022,Z2022⟩,⟨(R u121 Z3039 121),Z6358,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,Z6769,(R u65 Z32 65)⟩,⟨Z745,Z4492,Z745,Z745⟩,⟨Z1497,(R (R Z5020 u106 106) u127 127),Z1497,Z1497⟩,⟨(R Z2345 u111 111),(R (R Z5716 u106 106) u127 127),(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨Z228,Z3738,Z6938,Z228⟩,⟨Z966,Z4673,Z966,Z966⟩,⟨Z1706,Z5160,Z1706,Z1706⟩,⟨(R u60 (R u52 Z2677 52) 60),(R (R Z5837 u126 126) u127 127),(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4006 u78 78),(R Z7184 u46 46),(R u1 Z396 1)⟩,⟨Z1127,(R Z4791 u78 78),Z1127,Z1127⟩,⟨(R u117 Z1903 117),(R Z5290 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u52 Z2878 52),Z6174,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z602,Z4122,Z7453,Z602⟩,⟨Z1310,Z4910,Z1310,Z1310⟩,⟨(R u112 Z2058 112),(R Z5538 u120 120),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6454,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,Z6819,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z784 u32 32) u48 48),Z4535,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1531,(R Z5047 u120 120),Z1531,Z1531⟩,⟨(R (R u47 Z2424 47) u48 48),(R Z5745 u126 126),(R (R u47 Z2424 47) u48 48),(R (R u47 Z2424 47) u48 48)⟩⟩,⟨⟨(R Z280 u78 78),Z3801,Z7047,(R Z280 u78 78)⟩,⟨(R u68 Z1010 68),(R (R Z4718 u120 120) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1762 u106 106),(R (R Z5189 u120 120) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2735 53),Z5970,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z456,(R (R Z4045 u78 78) u127 127),(R Z7274 u46 46),Z456⟩,⟨Z1167,(R Z4838 u78 78),Z1167,Z1167⟩,⟨(R Z1949 u46 46),(R Z5336 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),Z6248,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4211,Z7634,(R Z646 u78 78)⟩,⟨Z1337,Z4931,Z1337,Z1337⟩,⟨(R u121 Z2123 121),Z5561,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,Z6537,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,(R Z6852 u46 46),(R u68 Z161 68)⟩,⟨Z869,(R (R Z4582 u106 106) u126 126),Z869,Z869⟩,⟨(R u91 Z1590 91),Z5077,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5774 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z323,Z3860,Z7076,Z323⟩,⟨(R u117 Z1059 117),(R (R Z4747 u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R Z5231 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2752 117),Z6038,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z519 u27 27),Z4074,Z7353,(R Z519 u27 27)⟩,⟨Z1205,(R (R Z4859 u78 78) u106 106),Z1205,Z1205⟩,⟨Z1975,(R (R Z5380 u106 106) u126 126),Z1975,Z1975⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6302,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R Z676 u46 46),Z4278,(R Z7759 u46 46),(R Z676 u46 46)⟩,⟨(R u91 Z1388 91),Z4967,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2198,Z5655,Z2198,Z2198⟩,⟨Z3415,(R Z6614 u46 46),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z6742,(R u65 Z20 65)⟩,⟨Z722,Z4404,Z722,Z722⟩,⟨Z1461,Z5004,Z1461,Z1461⟩,⟨(R u112 Z2273 112),(R Z5694 u120 120),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u1 Z192 1),Z3710,Z6910,(R u1 Z192 1)⟩,⟨Z917,(R Z4620 u127 127),Z917,Z917⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5140,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2658,(R (R Z5812 u120 120) u126 126),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z366 68),(R Z3971 u127 127),Z7139,(R u68 Z366 68)⟩,⟨Z1108,(R Z4775 u78 78),Z1108,Z1108⟩,⟨(R u68 Z1859 68),(R Z5272 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),Z6129,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4105 u120 120),Z7428,(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4892 u78 78) u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2027 u111 111),(R Z5522 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 Z3062 60),Z6374,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z6775 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z754 u111 111),(R Z4506 u126 126),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1505,(R Z5025 u120 120),Z1505,Z1505⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5721 u120 120),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩⟩,⟨⟨Z243,Z3753,Z6952,Z243⟩,⟨(R u4 Z978 4),(R Z4686 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1720,Z5166,Z1720,Z1720⟩,⟨(R u60 (R u52 Z2684 52) 60),(R (R Z5858 u120 120) u126 126),(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4013 u78 78),Z7192,(R u65 Z421 65)⟩,⟨Z1134,(R (R Z4797 u78 78) u126 126),Z1134,Z1134⟩,⟨(R u117 Z1911 117),(R Z5301 u126 126),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2918 57),Z6194,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z608,(R Z4150 u106 106),(R Z7470 u46 46),Z608⟩,⟨Z1316,Z4915,Z1316,Z1316⟩,⟨(R u112 Z2067 112),(R Z5543 u106 106),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3319,Z6470,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3595,Z6824,(R u4 Z144 4)⟩,⟨(R u112 (R u96 Z794 96) 112),(R Z4540 u120 120),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1567,(R (R Z5053 u120 120) u127 127),Z1567,Z1567⟩,⟨(R u128 (R u112 Z2492 112) 128),(R (R Z5752 u126 126) u127 127),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨Z291,Z3827,Z7056,Z291⟩,⟨(R u53 Z1027 53),(R (R Z4732 u126 126) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,Z5199,Z1782,Z1782⟩,⟨(R u117 Z2739 117),Z5986,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z464,Z4050,Z7297,Z464⟩,⟨Z1176,(R Z4844 u78 78),Z1176,Z1176⟩,⟨Z1961,Z5354,Z1961,Z1961⟩,⟨(R u121 Z2937 121),Z6256,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4220,Z7646,(R Z650 u78 78)⟩,⟨(R u91 Z1369 91),(R Z4936 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2140,Z5572,Z2140,Z2140⟩,⟨Z3373,Z6546,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3647,(R Z6874 u46 46),(R u68 Z165 68)⟩,⟨Z882,Z4590,Z882,Z882⟩,⟨(R u96 Z1634 96),(R Z5086 u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5782 u106 106) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z330,Z3868,Z7087,Z330⟩,⟨(R u117 Z1067 117),(R Z4754 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1817,(R Z5248 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2756 53),Z6046,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u91 Z531 91),Z4080,(R Z7373 u46 46),(R u91 Z531 91)⟩,⟨(R u96 Z1210 96),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 Z1982 47),(R Z5386 u120 120),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2954 57),Z6312,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z706,(R Z4298 u120 120),(R Z7819 u46 46),Z706⟩,⟨(R u91 Z1392 91),Z4971,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2219,(R Z5666 u106 106),Z2219,Z2219⟩,⟨Z3422,Z6653,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3430,Z6719,(R u1 Z7 1)⟩,⟨Z711,Z4374,Z711,Z711⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4978 u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2236 u111 111),Z5672,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3675,Z6892,(R u68 Z170 68)⟩,⟨Z897,Z4603,Z897,Z897⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5109,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2585,Z5791,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z339 4),Z3877,Z7110,(R u4 Z339 4)⟩,⟨Z1087,(R Z4760 u78 78),Z1087,Z1087⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5257 u127 127),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2761 53),Z6078,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,Z4087,Z7399,Z546⟩,⟨(R Z1231 u120 120),(R Z4871 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u47 Z1995 47),(R Z5395 u126 126),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2999,Z6326,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,Z6754,(R u65 Z25 65)⟩,⟨Z733,(R Z4414 u126 126),Z733,Z733⟩,⟨Z1472,(R Z5011 u127 127),Z1472,Z1472⟩,⟨(R u47 Z2308 47),(R (R Z5704 u120 120) u127 127),(R u47 Z2308 47),(R u47 Z2308 47)⟩⟩,⟨⟨(R u65 Z208 65),Z3725,Z6923,(R u65 Z208 65)⟩,⟨(R u91 Z945 91),Z4631,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u1 Z1663 1),(R Z5148 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2667 52),(R Z5826 u126 126),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3982 u78 78),Z7158,(R u68 Z377 68)⟩,⟨Z1118,(R (R Z4782 u78 78) u126 126),Z1118,Z1118⟩,⟨(R u53 Z1879 53),Z5279,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z6142,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4114 u126 126),Z7438,(R u68 Z586 68)⟩,⟨Z1288,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1288,Z1288⟩,⟨Z2040,(R Z5528 u120 120),Z2040,Z2040⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6409,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,Z6787,(R u68 (R u65 Z63 65) 68)⟩,⟨Z759,Z4519,Z759,Z759⟩,⟨Z1510,(R Z5032 u120 120),Z1510,Z1510⟩,⟨(R u47 Z2416 47),(R Z5730 u126 126),(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨Z251,Z3775,Z6992,Z251⟩,⟨(R u4 Z987 4),(R Z4702 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1735,Z5178,Z1735,Z1735⟩,⟨(R u53 Z2725 53),(R (R Z5868 u126 126) u127 127),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4029 u78 78),Z7197,(R u65 Z430 65)⟩,⟨Z1152,(R Z4817 u78 78),Z1152,Z1152⟩,⟨Z1928,(R (R Z5308 u120 120) u126 126),Z1928,Z1928⟩,⟨(R u57 Z2926 57),(R Z6218 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z637,(R Z4174 u120 120),Z7502,Z637⟩,⟨Z1327,Z4921,Z1327,Z1327⟩,⟨(R u57 Z2089 57),Z5551,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3331,Z6494,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3613,(R Z6835 u46 46),(R u4 Z153 4)⟩,⟨(R u1 Z819 1),(R Z4554 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5064,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R (R Z5759 u106 106) u126 126),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨Z306,Z3835,Z7063,Z306⟩,⟨(R u53 Z1038 53),(R Z4739 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1791,(R Z5207 u127 127),Z1791,Z1791⟩,⟨(R u117 Z2744 117),Z6002,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4055,(R Z7316 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1181,(R Z4850 u78 78),Z1181,Z1181⟩,⟨Z1968,Z5368,Z1968,Z1968⟩,⟨(R u121 Z2942 121),Z6270,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z658,(R Z4238 u120 120),(R Z7693 u46 46),Z658⟩,⟨(R u91 Z1376 91),Z4943,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2160,(R Z5579 u126 126),Z2160,Z2160⟩,⟨Z3384,Z6570,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3458,Z6732,(R u1 Z11 1)⟩,⟨(R u47 Z715 47),Z4388,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1447,Z4996,Z1447,Z1447⟩,⟨(R Z2240 u111 111),(R Z5678 u126 126),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3689,Z6901,(R u68 Z174 68)⟩,⟨Z905,(R Z4607 u120 120),Z905,Z905⟩,⟨(R u96 Z1643 96),(R Z5114 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2608 u116 116),Z5802,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,Z7123,(R u4 Z346 4)⟩,⟨Z1098,(R (R Z4766 u78 78) u126 126),Z1098,Z1098⟩,⟨(R u4 Z1836 4),Z5262,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),Z6106,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4091,Z7405,(R u4 Z555 4)⟩,⟨(R u57 Z1245 57),(R Z4877 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2010,(R Z5407 u127 127),Z2010,Z2010⟩,⟨(R u57 Z3010 57),(R Z6336 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z6764,(R u65 Z29 65)⟩,⟨Z739,Z4478,Z739,Z739⟩,⟨Z1481,(R Z5016 u106 106),Z1481,Z1481⟩,⟨Z2330,(R Z5712 u106 106),Z2330,Z2330⟩⟩,⟨⟨(R u65 Z218 65),Z3733,Z6935,(R u65 Z218 65)⟩,⟨Z956,(R Z4642 u126 126),Z956,Z956⟩,⟨(R u65 Z1694 65),(R (R Z5156 u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u60 (R u52 Z2671 52) 60),(R Z5831 u127 127),(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩⟩,⟨⟨Z387,(R Z3988 u78 78),Z7178,Z387⟩,⟨Z1124,(R Z4788 u78 78),Z1124,Z1124⟩,⟨(R u53 Z1888 53),(R Z5284 u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2848 117),(R Z6154 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4118 u127 127),Z7447,(R u68 Z592 68)⟩,⟨Z1300,Z4905,Z1300,Z1300⟩,⟨(R Z2054 u48 48),Z5534,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6434 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3583,Z6798,(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z781 u32 32) u48 48),Z4530,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1520,(R Z5043 u120 120),Z1520,Z1520⟩,⟨(R u47 Z2420 47),(R Z5741 u126 126),(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R Z275 u78 78),Z3787,Z7038,(R Z275 u78 78)⟩,⟨(R u68 Z1002 68),(R (R Z4714 u120 120) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1750,(R Z5183 u120 120),Z1750,Z1750⟩,⟨(R u53 Z2731 53),Z5958,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z446,(R (R Z4034 u78 78) u120 120),Z7248,Z446⟩,⟨Z1161,(R (R Z4822 u78 78) u120 120),Z1161,Z1161⟩,⟨(R Z1946 u46 46),Z5331,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2930 121),Z6238,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z641,Z4190,Z7568,Z641⟩,⟨Z1331,(R Z4927 u106 106),Z1331,Z1331⟩,⟨(R u57 Z2100 57),(R Z5557 u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,(R Z6518 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3635,(R Z6844 u46 46),(R u4 Z157 4)⟩,⟨(R u65 Z849 65),(R Z4569 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5071 u126 126),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R (R Z5764 u106 106) u120 120),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨Z317,Z3854,Z7071,Z317⟩,⟨(R u117 Z1053 117),(R Z4743 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1802,Z5227,Z1802,Z1802⟩,⟨(R u117 Z2749 117),(R Z6016 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z515,Z4067,Z7343,Z515⟩,⟨Z1198,(R (R Z4855 u78 78) u120 120),Z1198,Z1198⟩,⟨Z1972,(R Z5374 u106 106),Z1972,Z1972⟩,⟨Z2946,(R Z6280 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z666,Z4266,(R Z7744 u46 46),Z666⟩,⟨(R u91 Z1384 91),(R Z4948 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2194 47),(R (R Z5586 u126 126) u127 127),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3390,Z6602,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,Z6738,(R u1 Z16 1)⟩,⟨Z719,Z4401,Z719,Z719⟩,⟨Z1455,(R Z5001 u127 127),Z1455,Z1455⟩,⟨(R u60 Z2256 60),(R Z5685 u126 126),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3694,Z6907,(R u1 Z181 1)⟩,⟨Z914,(R Z4617 u127 127),Z914,Z914⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5136 u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2613,(R Z5807 u120 120),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z353 4),Z3886,Z7132,(R u4 Z353 4)⟩,⟨Z1102,(R Z4772 u78 78),Z1102,Z1102⟩,⟨(R u68 Z1851 68),(R Z5268 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z6121,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4101,Z7424,(R u4 Z563 4)⟩,⟨(R u121 Z1268 121),(R (R Z4882 u78 78) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2024 u111 111),(R (R Z5414 u120 120) u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6361,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,Z6770,(R u65 Z33 65)⟩,⟨Z748,Z4493,Z748,Z748⟩,⟨Z1498,Z5021,Z1498,Z1498⟩,⟨Z2346,Z5717,Z2346,Z2346⟩⟩,⟨⟨Z230,Z3739,Z6940,Z230⟩,⟨Z970,Z4674,Z970,Z970⟩,⟨Z1712,(R Z5161 u120 120),Z1712,Z1712⟩,⟨(R u60 (R u52 Z2680 52) 60),(R Z5853 u120 120),(R u60 (R u52 Z2680 52) 60),(R u60 (R u52 Z2680 52) 60)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4007 u78 78),Z7189,(R u1 Z398 1)⟩,⟨Z1128,(R Z4793 u78 78),Z1128,Z1128⟩,⟨(R u117 Z1905 117),(R Z5291 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),Z6178,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z603,Z4126,Z7455,Z603⟩,⟨Z1311,(R Z4911 u106 106),Z1311,Z1311⟩,⟨Z2060,(R Z5540 u126 126),Z2060,Z2060⟩,⟨(R (R Z3184 u46 46) u64 64),Z6456,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3591,Z6820,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z790 96),(R Z4537 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1537 96),(R Z5049 u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R u47 Z2425 47) u48 48),(R Z5746 u127 127),(R (R u47 Z2425 47) u48 48),(R (R u47 Z2425 47) u48 48)⟩⟩,⟨⟨Z281,Z3806,Z7048,Z281⟩,⟨(R u68 Z1013 68),(R (R Z4719 u120 120) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1763 u106 106),(R (R Z5192 u126 126) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2736 53),Z5974,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z459,(R (R Z4046 u78 78) u127 127),(R Z7283 u46 46),Z459⟩,⟨Z1172,(R (R Z4839 u78 78) u106 106),Z1172,Z1172⟩,⟨(R Z1950 u46 46),(R Z5338 u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2934 121),Z6250,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4214 u106 106),Z7643,(R Z647 u78 78)⟩,⟨Z1338,Z4932,Z1338,Z1338⟩,⟨(R u121 Z2125 121),(R Z5562 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,Z6538,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,Z6858,(R u68 Z162 68)⟩,⟨Z873,(R (R Z4585 u106 106) u127 127),Z873,Z873⟩,⟨(R u91 Z1591 91),Z5079,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5775 u106 106) u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z327,Z3861,Z7077,Z327⟩,⟨(R u117 Z1062 117),(R (R Z4749 u78 78) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,(R Z5233 u126 126),Z1813,Z1813⟩,⟨Z2753,Z6040,Z2753,Z2753⟩⟩,⟨⟨Z523,Z4077,Z7357,Z523⟩,⟨(R Z1207 u32 32),(R (R Z4860 u78 78) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1976,(R (R Z5381 u106 106) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2951 57),Z6306,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4282,Z7797,(R Z677 u46 46)⟩,⟨(R u91 Z1389 91),Z4968,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2207 47),(R Z5659 u120 120),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3417,Z6630,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z6743,(R u65 Z21 65)⟩,⟨(R u47 Z723 47),(R Z4405 u120 120),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1464,Z5006,Z1464,Z1464⟩,⟨(R u112 Z2275 112),(R Z5696 u126 126),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z199,Z3712,Z6912,Z199⟩,⟨(R Z938 u27 27),Z4626,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5142,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2660 u116 116),(R (R Z5813 u120 120) u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3973 u78 78),Z7140,(R u68 Z367 68)⟩,⟨Z1110,(R Z4776 u78 78),Z1110,Z1110⟩,⟨(R u68 Z1862 68),(R (R Z5273 u106 106) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),Z6130,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4106 u120 120),Z7429,(R u68 Z577 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4893 u78 78) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2028 u111 111),Z5523,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u60 (R u52 Z3072 52) 60),Z6378,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3546,Z6781,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z755 u111 111),(R Z4510 u127 127),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1506,(R Z5027 u126 126),Z1506,Z1506⟩,⟨(R u47 Z2412 47),(R Z5723 u126 126),(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨Z244,Z3754,Z6972,Z244⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4690 u127 127),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1723,Z5167,Z1723,Z1723⟩,⟨(R u52 Z2689 52),(R (R Z5859 u120 120) u127 127),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4014 u78 78),Z7193,(R u65 Z422 65)⟩,⟨Z1135,(R (R Z4798 u78 78) u127 127),Z1135,Z1135⟩,⟨(R u117 Z1913 117),(R Z5302 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2920 57),Z6202,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z609,Z4154,Z7474,Z609⟩,⟨Z1320,Z4916,Z1320,Z1320⟩,⟨(R u112 Z2071 112),(R Z5545 u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3321,(R Z6477 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3596,(R Z6825 u46 46),(R u4 Z145 4)⟩,⟨(R u112 (R u96 Z804 96) 112),(R Z4546 u126 126),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1568,(R (R Z5056 u126 126) u127 127),Z1568,Z1568⟩,⟨(R u112 Z2493 112),(R Z5753 u106 106),(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z296,Z3829,Z7057,Z296⟩,⟨(R u53 Z1030 53),(R Z4733 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1787,Z5200,Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z5989,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z469,Z4051,Z7298,Z469⟩,⟨Z1177,(R (R Z4845 u78 78) u120 120),Z1177,Z1177⟩,⟨Z1963,(R Z5359 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2938 121),Z6258,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z653,Z4222,Z7647,Z653⟩,⟨(R u91 Z1370 91),Z4938,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2150,(R Z5573 u120 120),Z2150,Z2150⟩,⟨Z3375,Z6549,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3649,Z6885,(R u68 Z166 68)⟩,⟨Z885,Z4592,Z885,Z885⟩,⟨(R u96 Z1635 96),(R Z5087 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z5784 u106 106) u120 120) u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z332,Z3873,(R Z7091 u46 46),Z332⟩,⟨(R u117 Z1069 117),(R Z4756 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1818,Z5249,Z1818,Z1818⟩,⟨(R u53 Z2757 53),Z6054,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z532,(R Z4082 u106 106),(R Z7379 u46 46),Z532⟩,⟨(R u96 Z1213 96),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1984,(R Z5388 u126 126),Z1984,Z1984⟩,⟨(R u57 Z2955 57),Z6316,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,(R Z4306 u126 126),(R Z7823 u46 46),Z707⟩,⟨(R u91 Z1393 91),Z4973,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2223,(R Z5667 u106 106),Z2223,Z2223⟩,⟨Z3424,Z6654,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3446,Z6722,(R u1 Z8 1)⟩,⟨(R u47 Z712 47),Z4378,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z4991,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2237 u111 111),Z5674,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3677,Z6894,(R u68 Z171 68)⟩,⟨Z899,Z4604,Z899,Z899⟩,⟨(R u96 Z1640 96),Z5110,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2604,(R Z5792 u120 120),Z2604,Z2604⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7113,(R u4 Z340 4)⟩,⟨Z1088,(R Z4762 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1831 4),(R Z5258 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),Z6082,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4088,Z7400,(R u4 Z548 4)⟩,⟨Z1235,(R (R Z4872 u78 78) u120 120),Z1235,Z1235⟩,⟨Z2000,(R Z5396 u127 127),Z2000,Z2000⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6329,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,Z6755,(R u65 Z26 65)⟩,⟨Z734,(R Z4418 u127 127),Z734,Z734⟩,⟨Z1473,(R Z5012 u106 106),Z1473,Z1473⟩,⟨(R u47 Z2310 47),(R (R Z5707 u126 126) u127 127),(R u47 Z2310 47),(R u47 Z2310 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3726,(R Z6928 u46 46),(R u65 Z212 65)⟩,⟨(R u91 Z948 91),(R Z4634 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u1 Z1666 1),(R Z5149 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u60 (R u52 Z2668 52) 60),(R Z5827 u127 127),(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3984 u78 78),(R Z7159 u46 46),(R u68 Z378 68)⟩,⟨Z1119,(R (R Z4783 u78 78) u127 127),Z1119,Z1119⟩,⟨(R u53 Z1883 53),Z5280,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2822 53),Z6146,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4115 u126 126),Z7439,(R u68 Z587 68)⟩,⟨Z1290,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1290,Z1290⟩,⟨Z2046,(R Z5531 u127 127),Z2046,Z2046⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6418,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3570,Z6788,(R u68 (R u65 Z64 65) 68)⟩,⟨Z760,Z4520,Z760,Z760⟩,⟨Z1517,(R Z5034 u126 126),Z1517,Z1517⟩,⟨(R u47 Z2417 47),(R Z5731 u127 127),(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨Z254,Z3778,Z7003,Z254⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4705 u127 127),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1736,(R Z5179 u120 120),Z1736,Z1736⟩,⟨(R u53 Z2726 53),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4030 u78 78),(R Z7198 u46 46),(R u65 Z431 65)⟩,⟨Z1153,(R Z4818 u78 78),Z1153,Z1153⟩,⟨Z1931,(R (R Z5309 u120 120) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2927 57),(R Z6220 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z638,(R Z4175 u120 120),(R Z7518 u46 46),Z638⟩,⟨Z1328,Z4923,Z1328,Z1328⟩,⟨(R u57 Z2091 57),Z5553,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3333,Z6502,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3620,Z6839,(R u4 Z154 4)⟩,⟨(R u1 Z828 1),(R Z4556 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5067,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u112 Z2498 112),(R (R Z5760 u106 106) u127 127),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z310,Z3837,(R Z7064 u46 46),Z310⟩,⟨(R u53 Z1041 53),(R Z4740 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1796,Z5224,Z1796,Z1796⟩,⟨(R u117 Z2745 117),Z6006,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4056,(R Z7328 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1182,(R Z4851 u78 78),Z1182,Z1182⟩,⟨Z1969,(R Z5369 u120 120),Z1969,Z1969⟩,⟨(R u121 Z2943 121),Z6272,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z660,(R Z4246 u126 126),Z7735,Z660⟩,⟨(R u91 Z1377 91),Z4944,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2161 u46 46),(R Z5580 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,Z6581,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z6733,(R u1 Z12 1)⟩,⟨Z716,Z4390,Z716,Z716⟩,⟨Z1448,Z4997,Z1448,Z1448⟩,⟨(R Z2241 u111 111),(R Z5679 u127 127),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z175,Z3690,Z6902,Z175⟩,⟨Z908,(R Z4608 u120 120),Z908,Z908⟩,⟨(R u96 Z1644 96),(R Z5128 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2609 u116 116),(R Z5803 u120 120),(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R Z7124 u46 46),(R u4 Z347 4)⟩,⟨Z1099,(R (R Z4767 u78 78) u127 127),Z1099,Z1099⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5264 u120 120),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2789 117),Z6110,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4092,(R Z7407 u46 46),(R u4 Z557 4)⟩,⟨(R u57 Z1253 57),(R Z4878 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2013,(R Z5408 u120 120),Z2013,Z2013⟩,⟨(R u57 Z3011 57),Z6350,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,Z6767,(R u65 Z30 65)⟩,⟨Z742,Z4482,Z742,Z742⟩,⟨Z1495,(R (R Z5017 u106 106) u120 120),Z1495,Z1495⟩,⟨(R Z2342 u111 111),(R (R Z5713 u106 106) u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3735,Z6936,(R u65 Z219 65)⟩,⟨(R u91 Z958 91),(R Z4646 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1698 65),Z5157,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 (R u52 Z2674 52) 60),(R (R Z5833 u120 120) u126 126),(R u60 (R u52 Z2674 52) 60),(R u60 (R u52 Z2674 52) 60)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3994 u78 78),Z7179,(R u1 Z389 1)⟩,⟨Z1125,(R (R Z4789 u78 78) u106 106),Z1125,Z1125⟩,⟨(R u53 Z1891 53),Z5287,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2857 u120 120) u127 127),(R Z6156 u46 46),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨Z595,(R Z4119 u127 127),Z7448,Z595⟩,⟨Z1302,Z4907,Z1302,Z1302⟩,⟨(R Z2055 u48 48),Z5536,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3180 u64 64),Z6450,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,(R Z6802 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z782 u32 32) u48 48),Z4533,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u96 Z1527 96),(R Z5045 u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2421 47),(R Z5742 u127 127),(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R Z276 u78 78),Z3789,Z7043,(R Z276 u78 78)⟩,⟨(R u68 Z1004 68),(R (R Z4716 u120 120) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1760 u106 106),(R Z5186 u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2732 53),Z5962,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z452,(R (R Z4035 u78 78) u120 120),(R Z7253 u46 46),Z452⟩,⟨Z1163,(R (R Z4824 u78 78) u126 126),Z1163,Z1163⟩,⟨Z1947,Z5332,Z1947,Z1947⟩,⟨(R u121 Z2931 121),Z6242,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z644,Z4198,(R Z7593 u46 46),Z644⟩,⟨Z1335,Z4928,Z1335,Z1335⟩,⟨(R u57 Z2102 57),(R Z5558 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,Z6533,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3637,Z6848,(R u4 Z158 4)⟩,⟨Z859,(R Z4570 u106 106),Z859,Z859⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z5072 u127 127),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5766 u106 106) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z321,Z3858,Z7072,Z321⟩,⟨(R u117 Z1056 117),(R Z4745 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,Z5229,Z1803,Z1803⟩,⟨(R u117 Z2750 117),Z6030,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4068,Z7344,(R Z517 u27 27)⟩,⟨(R Z1203 u32 32),(R (R Z4857 u78 78) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1973,(R Z5376 u106 106),Z1973,Z1973⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6294,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z669,Z4270,(R Z7750 u46 46),Z669⟩,⟨(R u91 Z1386 91),(R Z4950 u126 126),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 Z2195 47),(R Z5653 u106 106),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3412,Z6606,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,Z6739,(R u1 Z17 1)⟩,⟨(R u47 Z720 47),Z4402,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1458,(R Z5002 u106 106),Z1458,Z1458⟩,⟨(R u60 Z2258 60),(R Z5686 u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3696,Z6908,(R u1 Z182 1)⟩,⟨Z915,(R Z4618 u127 127),Z915,Z915⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5137 u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u52 Z2623 52),(R Z5809 u126 126),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u68 Z361 68),Z3907,(R Z7133 u46 46),(R u68 Z361 68)⟩,⟨Z1105,(R Z4773 u78 78),Z1105,Z1105⟩,⟨(R u68 Z1853 68),(R Z5269 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z6122,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4102,Z7425,(R u4 Z564 4)⟩,⟨(R u121 Z1270 121),(R Z4889 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2025 u111 111),(R (R Z5417 u126 126) u127 127),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6362,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,Z6773,(R u65 Z34 65)⟩,⟨Z752,Z4494,Z752,Z752⟩,⟨Z1499,Z5023,Z1499,Z1499⟩,⟨(R Z2347 u111 111),Z5719,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z237,Z3741,Z6941,Z237⟩,⟨(R u4 Z973 4),Z4676,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1717,(R Z5163 u126 126),Z1717,Z1717⟩,⟨(R u60 (R u52 Z2681 52) 60),(R Z5855 u126 126),(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4008 u78 78),Z7190,(R u65 Z415 65)⟩,⟨Z1129,(R Z4794 u78 78),Z1129,Z1129⟩,⟨(R u117 Z1907 117),Z5298,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2914 57),Z6182,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z606,Z4142,(R Z7457 u46 46),Z606⟩,⟨Z1313,Z4912,Z1313,Z1313⟩,⟨(R u112 Z2061 112),(R Z5541 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3233 u64 64),Z6461,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,Z6821,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u112 Z791 112),(R Z4538 u120 120),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5050 u127 127),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R u47 Z2426 47) u48 48),(R (R Z5748 u120 120) u126 126),(R (R u47 Z2426 47) u48 48),(R (R u47 Z2426 47) u48 48)⟩⟩,⟨⟨Z284,Z3823,(R Z7049 u46 46),Z284⟩,⟨(R Z1018 u116 116),(R (R Z4720 u120 120) u127 127),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1764 u106 106),Z5194,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2737 117),Z5978,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z461,(R (R Z4047 u78 78) u127 127),Z7295,Z461⟩,⟨Z1174,(R Z4840 u78 78),Z1174,Z1174⟩,⟨Z1954,(R Z5339 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2935 121),Z6253,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z648 u78 78),Z4218,Z7644,(R Z648 u78 78)⟩,⟨Z1339,(R Z4933 u120 120),Z1339,Z1339⟩,⟨(R u121 Z2126 121),(R Z5564 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z6541,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,(R Z6859 u46 46),(R u68 Z163 68)⟩,⟨Z875,(R (R Z4586 u106 106) u127 127),Z875,Z875⟩,⟨Z1593,Z5080,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5778 u106 106) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z328,Z3863,(R Z7078 u46 46),Z328⟩,⟨(R u117 Z1064 117),(R (R Z4750 u78 78) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R Z5234 u127 127),Z1814,Z1814⟩,⟨(R u53 Z2754 53),Z6042,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u91 Z525 91),Z4078,(R Z7358 u46 46),(R u91 Z525 91)⟩,⟨(R Z1208 u32 32),(R (R Z4862 u78 78) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1977,Z5382,Z1977,Z1977⟩,⟨(R u57 Z2952 57),Z6309,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4293,Z7803,(R Z678 u46 46)⟩,⟨(R u91 Z1390 91),(R Z4969 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2213,(R Z5662 u127 127),Z2213,Z2213⟩,⟨Z3418,Z6634,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z6744 u46 46),(R u65 Z22 65)⟩,⟨(R u47 Z724 47),(R Z4406 u120 120),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1469,Z5007,Z1469,Z1469⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5698 u120 120),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,(R Z6913 u46 46),(R u65 Z202 65)⟩,⟨Z940,Z4628,Z940,Z940⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5144 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2661 u116 116),(R (R Z5816 u126 126) u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3975 u78 78),(R Z7141 u46 46),(R u68 Z371 68)⟩,⟨Z1113,(R Z4778 u78 78),Z1113,Z1113⟩,⟨(R Z1865 u116 116),(R (R Z5275 u106 106) u126 126),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2818 53),Z6132,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4107 u120 120),(R Z7430 u46 46),(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4894 u78 78) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2029 u111 111),Z5524,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6382,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3547,Z6782,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z756 u111 111),(R Z4514 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1507,(R Z5028 u127 127),Z1507,Z1507⟩,⟨(R u47 Z2413 47),(R Z5724 u127 127),(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨Z248,Z3756,Z6973,Z248⟩,⟨(R u4 Z982 4),(R Z4692 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1724,(R Z5168 u120 120),Z1724,Z1724⟩,⟨(R u53 Z2721 53),(R (R Z5862 u126 126) u127 127),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4015 u78 78),Z7194,(R u65 Z424 65)⟩,⟨Z1137,(R Z4814 u78 78),Z1137,Z1137⟩,⟨(R u117 Z1914 117),(R Z5303 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2921 57),Z6206,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z615,Z4158,(R Z7475 u46 46),Z615⟩,⟨Z1322,(R Z4917 u120 120),Z1322,Z1322⟩,⟨(R Z2079 u120 120),(R Z5546 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3323,(R Z6478 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3606,Z6829,(R u4 Z149 4)⟩,⟨Z811,(R Z4550 u127 127),Z811,Z811⟩,⟨Z1569,Z5057,Z1569,Z1569⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z5755 u106 106),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨Z301,Z3830,Z7058,Z301⟩,⟨(R u53 Z1032 53),(R Z4734 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,Z5203,Z1788,Z1788⟩,⟨(R u117 Z2741 117),Z5990,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4052,Z7301,(R Z487 u78 78)⟩,⟨Z1178,(R (R Z4847 u78 78) u126 126),Z1178,Z1178⟩,⟨Z1965,(R Z5362 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2939 121),Z6260,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z654,Z4230,(R Z7648 u46 46),Z654⟩,⟨(R u91 Z1372 91),Z4940,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2151,(R Z5575 u126 126),Z2151,Z2151⟩,⟨Z3376,(R Z6553 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3651,Z6886,(R u68 Z167 68)⟩,⟨Z887,Z4598,Z887,Z887⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5104,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2560,(R (R (R Z5785 u106 106) u120 120) u127 127),Z2560,Z2560⟩⟩,⟨⟨Z333,Z3874,Z7107,Z333⟩,⟨Z1070,(R Z4757 u78 78),Z1070,Z1070⟩,⟨(R u4 Z1822 4),Z5252,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),Z6058,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4083 u106 106),Z7383,(R u91 Z535 91)⟩,⟨(R u96 Z1216 96),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z1985 47),(R Z5389 u127 127),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2956 57),Z6318,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z708,(R Z4309 u127 127),Z708,Z708⟩,⟨Z1394,Z4974,Z1394,Z1394⟩,⟨Z2224,(R (R Z5668 u106 106) u120 120),Z2224,Z2224⟩,⟨Z3425,(R Z6658 u46 46),Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37282 ok37282)
