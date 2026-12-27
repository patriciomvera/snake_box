import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s15157 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8560027921910960783380) (lf 155659) (lf 155659)) (lf 16980091053) (lf 8389501029) (lf 1490998)) (node (node (lf 12215050386) (lf 8560136028093227171896) (lf 12215050386) (lf 12215050386)) (lf 14564270279) (lf 991349) (lf 9371909859828724056118)) (node (lf 11342766245) (lf 16443482329) (lf 14093884496544902529118) (lf 1022425976460066828)) (node (lf 16174686383) (lf 1876195) (lf 3350935) (lf 1022424880169648188))) (node (node (node (lf 1812045835) (lf 7674593214670058078230) (lf 1812045835) (lf 1812045835)) (lf 12819341489) (lf 925807) (lf 2080894)) (node (node (lf 1269901) (lf 1153049060707205182) (lf 1269901) (lf 1269901)) (lf 14698504331) (lf 8523800663) (lf 9298077849736501100602)) (node (lf 12550774955) (lf 122610110881943) (lf 141304224751857) (lf 1022424877485293588)) (node (lf 11363716799950966112292) (lf 108203214782563847118798886) (lf 3408231) (lf 140752723673156))) (node (node (node (lf 13758472331) (lf 1153018272636338212) (lf 13758472331) (lf 13758472331)) (lf 2105521) (lf 13577312605488510992464) (lf 119858310889516)) (node (lf 12013854883) (lf 8707800064226900869260) (lf 66528440295481) (lf 8855473095452583051340)) (node (lf 6936768500368374268044) (lf 51133398278171) (lf 3162383) (lf 1022418281489170468)) (node (lf 9076653868811560468630) (lf 136904835899561) (lf 3424627) (lf 1153011673955860492))) (node (node (node (lf 1543675923) (lf 7674674293757002055728) (lf 1543675923) (lf 1543675923)) (lf 6912811079) (lf 2056437) (lf 9297996778346138517550)) (node (lf 127005338427555) (lf 131955422757064) (lf 1007707) (lf 9298240002412830916708)) (node (lf 105015105872015) (lf 1810651) (lf 3457327) (lf 1022418282294476848)) (node (lf 9224227824150620029098) (lf 1941731) (lf 3359103) (lf 6789194530728616263694)))) (node (node (node (node (lf 1335435) (lf 1153018271562596372) (lf 1335435) (lf 1335435)) (lf 69823216705583) (lf 16175177957) (lf 139650460008506)) (node (node (lf 3825410071) (lf 8560226100085774745656) (lf 3825410071) (lf 3825410071)) (lf 15638012101) (lf 16980582645) (lf 138550679928886)) (node (lf 11879653541) (lf 16443449493) (lf 141304358887647) (lf 1044959917515800588)) (node (lf 483379) (lf 1876069) (lf 3457357) (lf 999902478013808700))) (node (node (node (lf 11476770955) (lf 7674674279463350894614) (lf 11476770955) (lf 11476770955)) (lf 1564857) (lf 7449927727) (lf 139654083887216)) (node (node (lf 12684845205) (lf 1153035867104346182) (lf 12684845205) (lf 12684845205)) (lf 51132458688581) (lf 7986667575) (lf 139650460008506)) (node (lf 12550758563) (lf 9076798002144061571270) (lf 1157564759124410608) (lf 1022407285433204758)) (node (lf 34638441930775) (lf 9076870067985174806694) (lf 3391851) (lf 1022439175163199568))) (node (node (node (lf 1171471) (lf 7674692301558441803812) (lf 1171471) (lf 1171471)) (lf 13624713411) (lf 132506789224625) (lf 139649520484396)) (node (lf 125905692565667) (lf 6376005703) (lf 136905775456473) (lf 125358956118106)) (node (lf 8707709974640019669132) (lf 104576584825607806998102042) (lf 3195157) (lf 1022425978070679588)) (node (lf 8120639513) (lf 9150666052579048063144) (lf 3408249) (lf 8560117989505461846028))) (node (node (node (lf 10403111059) (lf 7674692308155511570480) (lf 10403111059) (lf 10403111059)) (lf 1035945575462789314) (lf 2056439) (lf 139649654702126)) (node (lf 1035927981128999074) (lf 1761491) (lf 2056411) (lf 9372081021903331885156)) (node (lf 8781505959783715651726) (lf 1826911) (lf 3375413) (lf 1022431476434206768)) (node (lf 1548349) (lf 1958115) (lf 3473791) (lf 7674674275065304383502)))) (node (node (node (node (lf 1597603) (lf 8560136008302017871892) (lf 1597603) (lf 1597603)) (lf 17114325179) (lf 16980484325) (lf 139652339056726)) (node (node (lf 1269787) (lf 7674728343549600366652) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 2072821) (lf 9371972910223507357750)) (node (lf 15637815465) (lf 1098997070428668052) (lf 9445881521099734106302) (lf 1022420479036063758)) (node (lf 12282388627) (lf 107598678076771388835266596) (lf 3359067) (lf 1044959920871243838))) (node (node (node (lf 13624270987) (lf 1153035863883120662) (lf 13624270987) (lf 13624270987)) (lf 2105535) (lf 16175194343) (lf 9371729710346070769708)) (node (node (lf 1810581) (lf 1153042464845299792) (lf 1810581) (lf 1810581)) (lf 44535388872717) (lf 16712130743) (lf 9372080998813587701818)) (node (lf 26941055082509) (lf 1777753) (lf 3227913) (lf 1022420479841370138)) (node (lf 93696104730989123407855638) (lf 66528037642343) (lf 3285391) (lf 140752723869788))) (node (node (node (lf 11678113930) (lf 7674701308757696561188) (lf 11678113930) (lf 11678113930)) (lf 55530505183301) (lf 9445818464107209818288) (lf 9298194935630231552044)) (node (lf 125355601207458) (lf 12322920488879407054918) (lf 141303956054201) (lf 131956697071716)) (node (lf 34637904994343) (lf 9224371956933029675210) (lf 3211543) (lf 140752723410980)) (node (lf 136351858475176) (lf 9150666052578913616040) (lf 3187075) (lf 8560226075896518934540))) (node (node (node (lf 14161240211) (lf 8560145030894435418160) (lf 14161240211) (lf 14161240211)) (lf 5436416071) (lf 2056419) (lf 9298276001523035996206)) (node (lf 3288670247) (lf 14698602707) (lf 14020088513050675347516) (lf 9372063008604333998182)) (node (lf 62125695672361) (lf 8523604055) (lf 3408183) (lf 140752723509296)) (node (lf 8389107757) (lf 1859787) (lf 112161729380396) (lf 7674701296663068655630)))) (node (node (node (node (lf 1646761) (lf 1153035863748902932) (lf 1646761) (lf 1646761)) (lf 140200551866551) (lf 15906480301) (lf 1884262)) (node (node (lf 14698111115) (lf 8560226102284798001212) (lf 14698111115) (lf 14698111115)) (lf 13758980291) (lf 8121147495) (lf 9298276005921082507318)) (node (lf 3154485291) (lf 48934106587207) (lf 17249067261) (lf 1022407285298987028)) (node (lf 4094107685) (lf 9003056068993060733092) (lf 3391845) (lf 1022435875822960708))) (node (node (node (lf 1206988890464952330) (lf 1153042461221421082) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 2105533) (lf 16040911023) (lf 9150422824656682041388)) (node (lf 12684796045) (lf 121510062301381) (lf 16577781975) (lf 8486529206778466173004)) (node (lf 90673421238057828838834188) (lf 136903762043081) (lf 3195149) (lf 1022438072027676698)) (node (lf 9076653869361651925158) (lf 136905372803301) (lf 3457393) (lf 6493893502061884063756))) (node (node (node (lf 5435957263) (lf 8560118003799113007142) (lf 5435957263) (lf 5435957263)) (lf 15369543875) (lf 974899) (lf 9372062976718496792620)) (node (lf 56628540203047) (lf 7583965201) (lf 9445854497302812229816) (lf 139653412798566)) (node (lf 34637770711055) (lf 9224371956382669815962) (lf 3260711) (lf 1022431475763118118)) (node (lf 94905178124558541550665754) (lf 909355) (lf 3416479) (lf 8559955861018387841038))) (node (node (node (lf 1220755) (lf 1153035865627951152) (lf 1220755) (lf 1220755)) (lf 5973352521) (lf 9224480056518695862450) (lf 9371783759039157452854)) (node (lf 7046766629) (lf 14832836819) (lf 9445872513900345131196) (lf 1022413881831981068)) (node (lf 11216124826914795094032) (lf 17047478490) (lf 3391803) (lf 1022438074040942648)) (node (lf 12685107373) (lf 7584194661) (lf 112161863598126) (lf 8560226076996030562318))))) (node (node (node (node (node (lf 286731) (lf 8560036929110215540756) (lf 286731) (lf 286731)) (lf 1564735) (lf 7315693613) (lf 112162668904506)) (node (node (lf 14362534034) (lf 7674701319752812838968) (lf 14362534034) (lf 14362534034)) (lf 15638012103) (lf 8389566565) (lf 119858981978166)) (node (lf 11879653543) (lf 14832836757) (lf 14093884496544902529086) (lf 1022431474018287628)) (node (lf 16174686381) (lf 1892579) (lf 3547567) (lf 1022425979681292348))) (node (node (node (lf 1812062219) (lf 6936768487716607623190) (lf 1812062219) (lf 1812062219)) (lf 1564861) (lf 7584210991) (lf 139653278580836)) (node (node (lf 1548443) (lf 1153035866970128452) (lf 1548443) (lf 1548443)) (lf 981896882577490058) (lf 8523800631) (lf 119859250413626)) (node (lf 11745452195) (lf 119311441649815) (lf 17249050873) (lf 1022425976996937748)) (node (lf 11363716799950966112276) (lf 108203214782563297027211302) (lf 3424615) (lf 1022431477910601798))) (node (node (node (lf 112711552835723) (lf 7010591500505180471332) (lf 112711552835723) (lf 112711552835723)) (lf 1153025970829459632) (lf 13577312605488510992432) (lf 125355869110316)) (node (lf 12013887651) (lf 8707854109071898132620) (lf 13872496543863466164312) (lf 9150621000632472748108)) (node (lf 8707709976289488486564) (lf 104576584825608357357961290) (lf 3211535) (lf 1022420480512458788)) (node (lf 1515577) (lf 136905372803273) (lf 3473779) (lf 7674638245168773726220))) (node (node (node (lf 1812111379) (lf 8191183127821809025072) (lf 1812111379) (lf 1812111379)) (lf 6912925767) (lf 2007267) (lf 9371783754641110941742)) (node (lf 127005875364007) (lf 1728595) (lf 1007675) (lf 9372026978707803340900)) (node (lf 7010555477762724118670) (lf 14832853197) (lf 3178801) (lf 1022420481317765168)) (node (lf 9224227824150620029082) (lf 2056429) (lf 3383707) (lf 6936768483318561112078)))) (node (node (node (node (lf 1597579) (lf 7674674278363839266836) (lf 1597579) (lf 1597579)) (lf 69823216672815) (lf 16980517101) (lf 1671244)) (node (node (lf 3825410069) (lf 1153035866164822072) (lf 3825410069) (lf 3825410069)) (lf 14564335817) (lf 16712114405) (lf 139650191573046)) (node (lf 12416524453) (lf 1098999269854691524) (lf 141304358756543) (lf 140752723214348)) (node (lf 3959873587) (lf 57731139018789) (lf 3457359) (lf 1022439173821022268))) (node (node (node (lf 13624254603) (lf 1153022669743390742) (lf 13624254603) (lf 13624254603)) (lf 17248542905) (lf 1040495) (lf 139654620758136)) (node (node (lf 14832328853) (lf 1153042464174211142) (lf 14832328853) (lf 14832328853)) (lf 42336231399437) (lf 17114800375) (lf 9371972912422530613306)) (node (lf 12550758539) (lf 9076798002144061571222) (lf 3416479) (lf 1022420479572934678)) (node (lf 31339772698647) (lf 1908841) (lf 3441003) (lf 1044959922079203408))) (node (node (node (lf 1215997189231337482) (lf 8117414159328276348964) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 14161600707) (lf 9445818464107210014928) (lf 9150611975841031946284)) (node (lf 125905692598437) (lf 5436399631) (lf 136905641238745) (lf 138553095848026)) (node (lf 8707709976289488437388) (lf 122610379350171) (lf 3277077) (lf 1022431475628900388)) (node (lf 12416639145) (lf 8855486620552901755048) (lf 3424633) (lf 7674692288364302270476))) (node (node (node (lf 12013723795) (lf 8191201142220318539824) (lf 12013723795) (lf 12013723795)) (lf 126458200129735) (lf 2023651) (lf 9371972905825460846638)) (node (lf 1035927981531660455) (lf 1794259) (lf 2056379) (lf 9298240003512342544486)) (node (lf 8781505959783715618958) (lf 6376087639) (lf 3424565) (lf 1022438073504071728)) (node (lf 4094124077) (lf 2056431) (lf 95669054717996) (lf 8560117990604973473806)))) (node (node (node (node (lf 106663500726410) (lf 8560145015501272629268) (lf 106663500726410) (lf 106663500726410)) (lf 12819292335) (lf 15906676941) (lf 1785946)) (node (node (lf 12550627475) (lf 7674737350748855124028) (lf 12550627475) (lf 12550627475)) (lf 630859) (lf 2007269) (lf 9371981917422762115126)) (node (lf 15637881001) (lf 1098999269451923604) (lf 9445881521099733975230) (lf 1022421578547707918)) (node (lf 12550824099) (lf 130307766132933) (lf 3440987) (lf 140752723623998))) (node (node (node (lf 11476885643) (lf 1153049058022850582) (lf 11476885643) (lf 11476885643)) (lf 12685090993) (lf 17114734831) (lf 100067101294636)) (node (node (lf 1548429) (lf 1153043564356943952) (lf 1548429) (lf 1548429)) (lf 51132727140365) (lf 17114783975) (lf 125358016593996)) (node (lf 33538393350157) (lf 1549287205854838808) (lf 3260681) (lf 1022421579353014298)) (node (lf 105015642841255) (lf 66528037642341) (lf 3375473) (lf 1044959923018727518))) (node (node (node (lf 1425551) (lf 6789194543922755797030) (lf 1425551) (lf 1425551)) (lf 1459208065542299714) (lf 974965) (lf 9371981911925203976236)) (node (lf 125355869642914) (lf 1712209) (lf 136904835801273) (lf 139653278580836)) (node (lf 26941189316623) (lf 9224371956933029675162) (lf 3227927) (lf 1022420480646676518)) (node (lf 1531963) (lf 909421) (lf 3219847) (lf 1153035863212032012))) (node (node (node (lf 7748434236364146507923) (lf 7674728336952530599984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7047028807) (lf 1859795) (lf 9372062977818008420398)) (node (lf 3825541159) (lf 14430134419) (lf 14020088513050675216444) (lf 9372081023002843512934)) (node (lf 62125695672337) (lf 140202699612375) (lf 3424567) (lf 1022420481854636088)) (node (lf 12685107373) (lf 1859755) (lf 1409068) (lf 1153030365788028942)))) (node (node (node (node (lf 1638568) (lf 1153043560330412052) (lf 1638568) (lf 1638568)) (lf 140200551833775) (lf 9298240007367613317292) (lf 1966192)) (node (node (lf 14698373275) (lf 1153049060572987452) (lf 14698373275) (lf 14698373275)) (lf 14698520779) (lf 8121147479) (lf 9372062982216054931510)) (node (lf 3959791659) (lf 48934106587159) (lf 141304358969585) (lf 1022418280415428628)) (node (lf 4094107669) (lf 9003074083391570215076) (lf 3424613) (lf 1022438074846249028))) (node (node (node (lf 1207006482650996746) (lf 1153049058291286042) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1515697) (lf 17114718383) (lf 9371783753541599313964)) (node (lf 990895282450497676) (lf 114912724033677) (lf 16577781943) (lf 8855464088253328293964)) (node (lf 95119232770189) (lf 16711885001) (lf 3244301) (lf 1044959918455324698)) (node (lf 9076653869361651925142) (lf 132506789388489) (lf 3482023) (lf 6493920523659648335884))) (node (node (node (lf 3288473613) (lf 7674701309857208188966) (lf 3288473613) (lf 3288473613)) (lf 15369609413) (lf 811059) (lf 9372080991117006307372)) (node (lf 10846928735012546469922) (lf 14027423944) (lf 9187586568371679461560) (lf 139654889193596)) (node (lf 91277957943850287122169894) (lf 1810525) (lf 3440941) (lf 1022439172344627238)) (node (lf 94905178115550791936065562) (lf 811051) (lf 3441021) (lf 1153002877996924942))) (node (node (node (lf 1252030384833749010) (lf 1153043562209460272) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 7047094345) (lf 2007157) (lf 112162400469046)) (node (lf 3825606697) (lf 14564352197) (lf 9445872513900345000124) (lf 1022420478901846028)) (node (lf 11216124826914660876304) (lf 17047478486) (lf 3440955) (lf 1022439173552586808)) (node (lf 16980091067) (lf 8389533805) (lf 1425454) (lf 1153035863346249742))))) (node (node (node (node (node (lf 286739) (lf 7674638249566820237332) (lf 286739) (lf 286739)) (lf 34638576148527) (lf 8389501005) (lf 1523770)) (node (node (lf 14362787991) (lf 8560145035292481929272) (lf 14362787991) (lf 14362787991)) (lf 14027399365) (lf 1024117) (lf 9150566945342316298294)) (node (lf 12416524455) (lf 16443449541) (lf 141304358953199) (lf 1022438071088152588)) (node (lf 16174686377) (lf 1859779) (lf 3227973) (lf 1022431477239513148))) (node (node (node (lf 9597722763) (lf 7674638250666331865110) (lf 9597722763) (lf 9597722763)) (lf 17248542909) (lf 8523735143) (lf 139653412798566)) (node (node (lf 1810587) (lf 1153042464039993412) (lf 1810587) (lf 1810587)) (lf 1679437) (lf 7986798679) (lf 131953878499386)) (node (lf 12550791339) (lf 135804250415255) (lf 17249050865) (lf 1022439171136667668)) (node (lf 11363716799950563344404) (lf 9076870068535266394310) (lf 3457383) (lf 1022439174492110918))) (node (node (node (lf 13758734477) (lf 7674674287159932289060) (lf 13758734477) (lf 13758734477)) (lf 4765294659) (lf 141303419314385) (lf 131952938975276)) (node (lf 1351717) (lf 8707854107422429315212) (lf 13872496543863466164280) (lf 119861129461846)) (node (lf 8707655931444491223180) (lf 104576584825608357357895706) (lf 3244303) (lf 1022421580024102948)) (node (lf 3825655849) (lf 136905372803241) (lf 3539315) (lf 8560081960708442816524))) (node (node (node (lf 10134659219) (lf 8560118009296671146032) (lf 10134659219) (lf 10134659219)) (lf 127008023044291) (lf 2007251) (lf 112161863598126)) (node (lf 819750800968704162) (lf 6107619411) (lf 2072827) (lf 9298276031209849946212)) (node (lf 8781505959783715651750) (lf 1810637) (lf 3211569) (lf 1022421580829409328)) (node (lf 9224227824150619963546) (lf 1941707) (lf 3408255) (lf 7674638246268285353998)))) (node (node (node (node (lf 1335443) (lf 8560117993903508357140) (lf 1335443) (lf 1335443)) (lf 12819325111) (lf 16175177933) (lf 138552156323916)) (node (node (lf 5972893717) (lf 1153049060304551992) (lf 5972893717) (lf 5972893717)) (lf 15638077641) (lf 2040053) (lf 8855464076158700388406)) (node (lf 15637749925) (lf 990910679371776148) (lf 140203773386943) (lf 1022398488803180558)) (node (lf 12550856883) (lf 107598678076773038304280644) (lf 3211609) (lf 1044959920737026108))) (node (node (node (lf 10403045515) (lf 7674692293861860409366) (lf 10403045515) (lf 10403045515)) (lf 1564849) (lf 8523735087) (lf 6715398563727063498796)) (node (node (lf 1220749) (lf 1153043563685855302) (lf 1220749) (lf 1220749)) (lf 51132458688525) (lf 16712130791) (lf 9372026955618059157562)) (node (lf 1417261) (lf 9076770979996205891734) (lf 3383707) (lf 1022424877619511318)) (node (lf 34638307581975) (lf 62129454243941) (lf 3457387) (lf 140752723771472))) (node (node (node (lf 11678113930) (lf 8560136017098110894116) (lf 11678113930) (lf 11678113930)) (lf 8338874188302428700867) (lf 9445818464107210014896) (lf 9371972904725949218860)) (node (lf 94569275629730) (lf 6376005647) (lf 141303956185305) (lf 139652607492186)) (node (lf 1433647) (lf 122610245066907) (lf 3326229) (lf 1022439172210409508)) (node (lf 16711622839) (lf 9150634525732254580904) (lf 3449251) (lf 1153024868095590412))) (node (node (node (lf 14161207443) (lf 8560136023695180660784) (lf 14161207443) (lf 14161207443)) (lf 1646665) (lf 2023635) (lf 9371981913024715604014)) (node (lf 1035927981531652258) (lf 1728707) (lf 2072701) (lf 9372026979807314968678)) (node (lf 1450033) (lf 69825364451415) (lf 3473717) (lf 1022439173015715888)) (node (lf 8389107771) (lf 1958091) (lf 100067101294636) (lf 7674692289463813898254)))) (node (node (node (node (lf 335889) (lf 1153030366190682132) (lf 335889) (lf 335889)) (lf 17114325175) (lf 15906676909) (lf 139652607492186)) (node (node (lf 14698111123) (lf 8117504244514963456060) (lf 14698111123) (lf 14698111123)) (lf 6107537483) (lf 2023543) (lf 9298239977124063477814)) (node (lf 8560118009301034123428) (lf 1098999269854576788) (lf 9445881521099197104318) (lf 1022424877082640398)) (node (lf 12550824083) (lf 9003074085041039229124) (lf 3318163) (lf 1022425980218163268))) (node (node (node (lf 13624369291) (lf 6936714446720102334490) (lf 13624369291) (lf 13624369291)) (lf 17248526521) (lf 16175194287) (lf 9371765739143089799212)) (node (node (lf 1810573) (lf 1153049061915164752) (lf 1810573) (lf 1810573)) (lf 51132458639373) (lf 17114783959) (lf 126457528238156)) (node (lf 33538124849165) (lf 14564384969) (lf 3293449) (lf 1022424877887946778)) (node (lf 100617327796375) (lf 132506789404901) (lf 3408241) (lf 140752723886174))) (node (node (node (lf 1140973581) (lf 8560081975002093977638) (lf 1140973581) (lf 1140973581)) (lf 1459221259950293061) (lf 958515) (lf 9372026947921477763116)) (node (lf 125355869667493) (lf 7583965261) (lf 9445854497302812360920) (lf 131956831289446)) (node (lf 61026184060967) (lf 9224371956933029609626) (lf 3277079) (lf 1022421580158320678)) (node (lf 34638710399003) (lf 892971) (lf 3375485) (lf 1153042460281896972))) (node (node (node (lf 1220629) (lf 1153030368069730352) (lf 1220629) (lf 1220629)) (lf 5436416069) (lf 1859763) (lf 9372080992216517935150)) (node (lf 7046766631) (lf 14698569923) (lf 114852565098911132447113276) (lf 9372081028500401651824)) (node (lf 11215841098488869093392) (lf 14967062742) (lf 3473719) (lf 1022421581366280248)) (node (lf 1548475) (lf 1663147) (lf 138550008840236) (lf 8117504219226196017166)))) (node (node (node (node (lf 1138699) (lf 1153006177068728342) (lf 1138699) (lf 1138699)) (lf 1144019321196298414) (lf 7584211047) (lf 2031736)) (node (node (lf 981886983751221386) (lf 7674728344649111994430) (lf 981886983751221386) (lf 981886983751221386)) (lf 13758980235) (lf 8121147447) (lf 9372080996614564446262)) (node (lf 3959808043) (lf 52232641372183) (lf 17249067257) (lf 1022420479438716948)) (node (lf 3825508373) (lf 57731273252903) (lf 3457381) (lf 1022439174357893188))) (node (node (node (lf 1207006484530069517) (lf 6936768495413189017636) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 17248493745) (lf 1974385) (lf 112161729380396)) (node (lf 11208532131) (lf 8707854109071898132676) (lf 16577650871) (lf 9150611993433217990732)) (node (lf 103915460010125) (lf 136354006221000) (lf 3293453) (lf 1022408385884373028)) (node (lf 9076626847213796245654) (lf 132506789388457) (lf 3359091) (lf 6493929530858903093260))) (node (node (node (lf 5435957261) (lf 1153035864956862502) (lf 5435957261) (lf 5435957261)) (lf 1026932878649893058) (lf 111830139851395718072385586) (lf 6863008546213539004462)) (node (lf 100617059377319) (lf 16107839692) (lf 1024123) (lf 9298194966416557129828)) (node (lf 105015240155303) (lf 68725718605901) (lf 3457325) (lf 1044959919260631078)) (node (lf 105015911276699) (lf 109412288176133264657432618) (lf 3473789) (lf 7674521152677973508110))) (node (node (node (lf 1252047977019793426) (lf 1153049059767681072) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 7047159881) (lf 8389599349) (lf 9150503894947532996662)) (node (lf 7046832169) (lf 14564352149) (lf 9335178535360133824700) (lf 1022421578413490188)) (node (lf 11879702701) (lf 827491) (lf 3473723) (lf 1044959920468590648)) (node (lf 1548461) (lf 7584194637) (lf 139649654702126) (lf 1153043559927758862))))) (node (node (node (node (node (lf 1204363) (lf 8191147083631627206676) (lf 1204363) (lf 1204363)) (lf 69823216705591) (lf 8389500973) (lf 126456320278586)) (node (node (lf 1677910037) (lf 8560181064089500958776) (lf 1677910037) (lf 1677910037)) (lf 14564270277) (lf 958565) (lf 125356540198966)) (node (lf 15637749927) (lf 14564237461) (lf 141304358953183) (lf 1022439170599796748)) (node (lf 450611) (lf 1859747) (lf 3342661) (lf 1022438074309378108))) (node (node (node (lf 10403029131) (lf 1153018271696814102) (lf 10403029131) (lf 10403029131)) (lf 12819308721) (lf 909415) (lf 136355548954736)) (node (node (lf 10403094669) (lf 1153049061109858372) (lf 10403094669) (lf 10403094669)) (lf 44535388921869) (lf 7986798647) (lf 138550948364346)) (node (lf 11745452171) (lf 122609976631447) (lf 17249018097) (lf 1044959918052671508)) (node (lf 34638441930791) (lf 9076870068535266394278) (lf 3359083) (lf 1022438075651555408))) (node (node (node (lf 112161729912970) (lf 8560118002699601379364) (lf 112161729912970) (lf 112161729912970)) (lf 13356277955) (lf 141303419314353) (lf 138550008840236)) (node (lf 6778363941) (lf 8707854109071898083468) (lf 13872496543863466033208) (lf 139652339056726)) (node (lf 8707709976289488486540) (lf 104576584816600607743361050) (lf 3178773) (lf 1022424878559035428)) (node (lf 8120639543) (lf 9150666052579048063176) (lf 3252619) (lf 1153018271025725452))) (node (node (node (lf 10403094675) (lf 7010609521500759752752) (lf 10403094675) (lf 10403094675)) (lf 126457260597442) (lf 2007219) (lf 131953073193006)) (node (lf 1035923583082487970) (lf 5839151123) (lf 2089211) (lf 9372063007504822370404)) (node (lf 8781442908838841073806) (lf 2072797) (lf 3309873) (lf 1022424879364341808)) (node (lf 9224218816401005428890) (lf 1941675) (lf 3441023) (lf 8560081961807954444302)))) (node (node (node (node (lf 1597587) (lf 7674692292762348781588) (lf 1597587) (lf 1597587)) (lf 12819325103) (lf 16175177901) (lf 1753174)) (node (node (lf 5973155865) (lf 8560145037491505184828) (lf 5973155865) (lf 5973155865)) (lf 15638143177) (lf 16980549861) (lf 9150611981338590085174)) (node (lf 12416589993) (lf 1098999269854691476) (lf 9445881521099734106334) (lf 1022418280012775438)) (node (lf 12282388643) (lf 107598678076773038304280612) (lf 3277145) (lf 140752723607612))) (node (node (node (lf 11476787339) (lf 7674701301061115166742) (lf 11476787339) (lf 11476787339)) (lf 17248542897) (lf 909359) (lf 95669054717996)) (node (node (lf 1548437) (lf 1153049061244076102) (lf 1548437) (lf 1548437)) (lf 51132727140421) (lf 16712130775) (lf 9372062984415078187066)) (node (lf 33538393350181) (lf 9076798001593970114710) (lf 3211529) (lf 1044959918186889238)) (node (lf 93696104730989123407855654) (lf 66527500755045) (lf 3539307) (lf 1044959922884509788))) (node (node (node (lf 1171594) (lf 1153024869706203172) (lf 1171594) (lf 1171594)) (lf 1613893) (lf 8892402629997261095088) (lf 9150620983040286703660)) (node (lf 1026915284316102818) (lf 6375923727) (lf 141303956185273) (lf 126459138850916)) (node (lf 26941189349415) (lf 122610245001371) (lf 3162391) (lf 1044959919126413348)) (node (lf 16711622825) (lf 9150666052579047833768) (lf 3473785) (lf 1153029266142167052))) (node (node (node (lf 12013756563) (lf 1153024870511509552) (lf 12013756563) (lf 12013756563)) (lf 4899528773) (lf 2023603) (lf 9372026949020989390894)) (node (lf 1384489) (lf 1728659) (lf 14020088513050675347548) (lf 9298276032309361573990)) (node (lf 62125695688749) (lf 8523604059) (lf 3522869) (lf 1044959919931719728)) (node (lf 68723570860077) (lf 1958059) (lf 102266124582956) (lf 8560136005003482988558)))) (node (node (node (node (lf 1188989886728962064) (lf 8560226080294565445652) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 17114325167) (lf 16980484269) (lf 1867876)) (node (node (lf 12550627467) (lf 8191291220809935880252) (lf 12550627467) (lf 12550627467)) (lf 745547) (lf 8523817079) (lf 9372026953419035902006)) (node (lf 1400875) (lf 1761367) (lf 9408965512754617893054) (lf 140752723230734)) (node (lf 837769598262853778) (lf 9003074085041039229092) (lf 3375461) (lf 1022431477776384068))) (node (node (node (lf 7453250302387237781643) (lf 8560081968405024210970) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 17248526513) (lf 17114718439) (lf 102266124582956)) (node (lf 1810621) (lf 100344827939109294114947140) (lf 17114783927) (lf 139651667968076)) (node (lf 90673421238059478307651620) (lf 16711885015) (lf 3326217) (lf 1022431474957811738)) (node (lf 7010591510958326464662) (lf 136905372803303) (lf 3441009) (lf 140753059471464))) (node (node (node (lf 3288473615) (lf 7674674288259443916838) (lf 3288473615) (lf 3288473615)) (lf 13758931139) (lf 974947) (lf 9298276000423524368428)) (node (lf 1368103) (lf 7583965257) (lf 9445854497302812360888) (lf 138553901154406)) (node (lf 34637904994319) (lf 9224362949183415074970) (lf 3227943) (lf 1022424878693253158)) (node (lf 94905178124558541550665770) (lf 909411) (lf 3391869) (lf 6493920524759159963662))) (node (node (node (lf 151734215417874) (lf 8560226095687728234544) (lf 151734215417874) (lf 151734215417874)) (lf 7047028805) (lf 1728691) (lf 102266795671606)) (node (lf 3825541157) (lf 14698569875) (lf 9445872513900345131228) (lf 124807724097604)) (node (lf 91882494582086001678942224) (lf 139652943790294) (lf 3359035) (lf 1022424879901212728)) (node (lf 16980091067) (lf 9224444023323630321834) (lf 139649520484396) (lf 8191291195521168441358)))) (node (node (node (node (lf 1006739467) (lf 8560027923010472411158) (lf 1006739467) (lf 1006739467)) (lf 12819341497) (lf 8523751535) (lf 2064508)) (node (node (lf 1269909) (lf 8560226103384309628990) (lf 1269909) (lf 1269909)) (lf 14698504387) (lf 8523800679) (lf 112162668904506)) (node (lf 11745468587) (lf 122610110881991) (lf 17249067249) (lf 1022421578950361108)) (node (lf 4093943829) (lf 108203214782563847118798918) (lf 3539301) (lf 1044959921273897028))) (node (node (node (lf 11610988683) (lf 8560081973902582349860) (lf 11610988683) (lf 11610988683)) (lf 2105529) (lf 62129454063665) (lf 9298077842039919706156)) (node (lf 12013838499) (lf 8117504253868195217548) (lf 2039929) (lf 9298185946023162839116)) (node (lf 130303739076749) (lf 52233044189211) (lf 3326221) (lf 1022413883442593828)) (node (lf 9076653869361651826838) (lf 136904835899593) (lf 3391859) (lf 7674584201973245181964))) (node (node (node (lf 5436219409) (lf 6936804530807277813808) (lf 5436219409) (lf 5436219409)) (lf 1630279) (lf 2023669) (lf 9371765740242601426990)) (node (lf 100617059360931) (lf 16107839688) (lf 1040507) (lf 9371981942711529554020)) (node (lf 105015105904783) (lf 14832853197) (lf 3522861) (lf 140752723427366)) (node (lf 102816351084699) (lf 1958125) (lf 3539325) (lf 7674539167076483022862))) (node (node (node (lf 118209782145171) (lf 7674692312553558081592) (lf 118209782145171) (lf 118209782145171)) (lf 13490512069) (lf 8121131109) (lf 117659958689846)) (node (lf 7046897705) (lf 14832836805) (lf 2089087) (lf 1022424876948422668)) (node (lf 132503030849709) (lf 843875) (lf 3522875) (lf 1022421581634715708)) (node (lf 2072765) (lf 7584194605) (lf 119858981978166) (lf 7674584206371291693076))))))
set_option maxRecDepth 524288 in
private def p15157 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe5219cc4af0672006424682e912ae239c144896a8b7f16fc2f2496b86220cb44b4c0650101259e08983ca92cb04840f3495382d205ac09180e8824b04940f0494192820d122e5c4130b95250647b84f4927f07fc48349218926235248cc4131231245e016804e91f710ec460c4ab0a1d178e17583508a2b085c21d85148bb3101427745cd8826124c2e5c25b11a90d0e202835d068623dc27745c7863e0cf21a1c2e506ba0a541a145c582220f2a2e1c069010116f6243895284af065412b439587020e52131c4a504c516ee27389208b17138c2c545b9831a25022d8c41911f50e361be838c873f0dfc1cf45ab89c623021d0c37f074116662ec85988b0b178c2d545598b6215622c1c5c70b09155e2e385568aa7171c2a9456f8b0615ba2afc5830abd16b62dd85ac8b3716ec2dc45958b9a172a2b5c5cd0ad5161e2e6859a8b0316042c345678b2a159a22ec5c508b916be2e1845c8b5716f422e43dd8b5e0f7229bc5ab07b9005e29b80168a6b14d400b452f8a5e005a0ebc4e303ad076627181d883b7138c0ed44ef89ba13ba27ac4dd09e9230e26e88c2868b13841a2434989c20d221a1c4e106850d1e2708346871f0df41c748f589ce23d2489c4e7127d10c61c184309223106448b4465823e1192485c4e712211396272890a8baf139c2eb48bd89ca22f2483c4e5122510ae215890691bf139c46f451389ce144a288c4e70a21145627385148a1f139c287451789ce145a1e4c4e707910d56274835486a713a41a9435989d20d621a8c4e906a10d5e274835689f7139427d424d870a09321d4c38307510e5e1c0839687330e041cc43a787060e9a1d2c3830749078627581e083c713ac0f141e589d607920f3c4eb03cd233626e88cc87370e041cd44fd89ca13f227cc4e509f113de27284f686bf13a41af46b788121ada492c4e91249238628e88e08f8304cc09787c092c711e4039896187e60fc401b890892bf118c23584d4806300c4027495d87721352468c403018e04da1cac48b11a20e524adc4af091a0cdc26c4959824207e4050814692af123419d84d48a5b1374296495586fe10a425380d90741140e26e850292a70df42cb8569071e06841d581c309ad2546241840109e3137427848f5895624fa464c56d0abb16ec2ae44f389ba13ca2c5c11d1191140e27888f50a0515de2dd858a86db0db4280452d8a5a15da4a7c19708f12536271811d040a075a4a5c1a10b3b16742dd856c929304dc4a3c59b0b9a156a4a2c5610af911a62e682e308d1250e06387429273005c49c803c9283073410681b8927f10cc288443188620e9a49ec43503021132474c1cd0962135a35bc38109160ee41ca45d38b761672298c5c70a62005a2e8c59b0b9a176a2a7c5d10a9d16fe2ec85bf08b914ce29980168b1b16342a4c5d30a9114e61ae86b682f714e4474817a8c6f07b431b493b83da18ea49cc3eb0a5d01f6030807c8d8f0dbc1b586c68d8b1b341b8c3710d8915ce2e685728b83121c2a0c5cd08d3170422e44618ba215021f5c5d30a710f1649784d687870f0c1f589390036043c1e2844c878711a41f584610786112c14584d4927311a423088f109ad24de1e1801a91e30f0c1e2801a8a97044c00d45338a6601dc2d8854a8b1f005c478858e926b061400d446582fe10d40b4431589ca0d9c45e430d861a119418a424b8496091c1854933832a064c14c493189ce12cc21b851092432484288492f821e006a2bfc5830afd24b60be816491f305f40b445a58b7616922f0c4e3040e23e2281c5e10aee137c281845903ad24ae46c85d49253110c0b6816487470dfc1d14927893e1094280492587e211cc1ab426384c60e7a12bc46703260c2c12b80129217102c29284f891770a2400d435f85360bac1af8356917313ac45c81e71176064c0ca890a917313ac1fa8129025622e2491c10d079d248623781e0923f107c280491d886a11422d6c5ad07b9175e219850e8a5714ac2eb452d8a5a1754278491b89d6049410781e49233096c15e49158832245248bc12103f2245602281468b23178c2c8491389220d9c27d491188661452176c2ed05de004a105c42d09be128c1058502921f0e0c1c380e68b4f14b42d383dc921b0f742ea85e30b4d242e150829f00250a6614e8299002524261c283870025241e25083710a0116262dd8588920b175c2ec85b4908703fc07c88429207137c281490191ea17822d1c5cd0b4516a62d483dc8747098c1d148ff8306050a47ec1fd028523ee022814891f3062c0eb450189be140247bc59111eb178c2ea45618b761582479c4b1039a136a478c5b10a6523be123826691db040405e80d091d7020425e8082916f12ec45b48e98ba61592473c283003523961c184e7096611e2471c101017a03a20aec15d020603aa470c4e70956237e21d82170a2123760e7801a91b712bc19c832891b3178c2bb48d789d604840f981e487230df424384030721231e27288c691ab0e041ca48d3897a11e2468c28709a9233e1c0825b07352336242840703e213c2465c5e50af317642bc48c98312075a463c36709f90e460638390918b13ac0fa81e08b5317642d448c388fa101427848c18316076a45fc5e30bc122f624884fc91770d5c23b81e691730d5c17a82f7002522de1c1843901c60ea21e4c4b70a2d0f1e1e380190791) (q (ReplayFast.packedGroup 6 0xec422146e18dc20ebc3754a1d87661bba2e5c3f90b95286e1ef83ed05792856132801289770eb437941c1897607024fcc3b10dbd27be040832e879f278c1e788d487370e6c4f180cc8aeb060c20784508ac304740c580d9035e056c2b08574939310e40b289c9074d2786032808289071004241838e92ff25fc04a835306aa0bdc150801292ff0bd414f835089df0a541ae897f09dd24a621c89bb01c60eac494417f886a047c0bf840f02ca23b40a149dd823e103c1fb49d1890e0ecc4d849af883227844d7814692830a541ae89408b6f16dc22149c58806121c1d989b1138a26624e5c1f1023205bc46688d10abe177a480c9011205271e4e1892b12f526e60c481eb139526c60e3849d0989095e23b8256931b0fec4d8426f93de26e200bc26f002d0c36249830c8b03125c50a4457822616021ebc3d708ad2616258898c91df0fe44e345b987c227e2131c42704c5158e0fe89848a6b12c42dc446180ae05e4230856281cb040407243e3896614d21e1c3e3078509fe13f88ee843308644e84933853224cc04981e6936324044ee44f38afe177c27945d78956175a489c1ff09c90f4e1e983d51361002e12e800b008d0e662498398872f122c1cb43d187a20f1a01ac3df07de050a019c03500660fda15bc405052a0d7415b4615896a244a2ebc51b0bad184604b8093121105ae308836b0c29058e0b583ef02c50266208809886e7047c0be89e7028d0bc6178837306a12866120844e942f0fec4e14a1588fa14022a3c0610a8d233e28f89128a9f10241cb407180e2153a01dc01f0075219e20988ce8077015401d485f90ce06a442f49b985020c7c4dc826882970a3c00d414182820f9c0a54a13819a23ac0684a1180ba0ac401d49f385d60d5a2a3c0870a8e27ca507c3b908121132506c36106e923d628d88f4941712dc2894a0985d60d4a18ec31d00f9281e145833c940b02fc0cb4a03858e0c9a500c28b05b5005e12280168057044c1e64029805200ac1fb458d8642268205ec1010179023604682790a650cce14582e0864f0c840414077811a01dc2c6833280db0c9c036808293ff08541bd49fd8226042c1cb407d810e01f2206c2df05b6103416249fb805a24224fcc3f313f11c6e38c87410ee6067c38d49f9829227d40a348c7882e118c10088c693e7018403d46c3875a1b0a13ac9f30f3e09d43d549f7804200e24fac381070e26ba38cc9f50e3a066438c49f5833606743a149f384f609dc3cb4051804a01424f6c43f13d927be14089ee88c31184025437187020e1c1b846d593e61b3c1d986d493e70ebc1d886d093e30e041c3810d01a127be1c18385063e09a24f6c15302ed0ae615c828504b927ae3a78727033a1df227fc28b05bd123e074816486e3042c068406789fe1b1c1b8402780ce009c4844099891e13f204ac099012a004a4f4c41f092e240a2c7c58f0665279e1ef83e702d123ae20a88d4820b041407441b591d606d404040bd817a03324f2c193025207821dfc3a9077e0e924f1c39b021a23524f0c4190291271e23f89c693bf060c22649dd8946240a280c9010a0123de0fb84e484c70dfc131434791ee0d1a194c4b71339097e1cf84c304be0cc419449db86e6145a1b6c4a106d92766258899c93af0ecc26149d58a4e0edc474499d89d62672467c493119d15964e2838e82eb016c0ba803907d615924e9c90307b2075a2dbc4c50b2a16da4e8c18d03c1273e06385af0ba60e3a2c2c1870b092736144825c9397046c0eb49c9875605b422146b784b61ada072c0bd01c916662cc85b48b970ecc1c789c509890c361b2825b0b960c34189828f05d20cf24e3c3b3071927162cc85c8938712140f684f08993132c2648478858f01b40358478857f0b1c1f282be8a9b064c09481e684a709bc12280770a9a094a4e0c415072d26f61f383f505851606269828f079a0e6c26989bd08120f3229ac4370a2d05de29a856702ed14fe12985810a7d001603d800501b526fe1ef83ed058515362c0854c937b134c1e7453184e614c24ddc4bb0872038c1d341bf87ca0fd40a141b7837e11bc0db49b9867a12342568478936f0bec18284788bff05bc2f94551867e17fa2a7c06f08f1152605f80d0836b06d423c45478aa2152403b407d80c201dc2a3854f00f9150e1f58542936b009402749b388ea11ac0de445788ae116c4d8c9031197232c0eb49af821203424d6c727033e1d3a4d5c365061d26a6275818d11a5269e2b581a2934b063410681e2934708440fa81e303ca11bc1f785108383038c0e049a180d2020a4cfc187036126760c684789337063410681e09333031c243838e932f061c2a0497b83da162a0f9c1f312f5265624c85409327063c0734991839a256a4c7c0c70341263624681cd09b1261e2428407130d262e28e89898956144a4bec43b12f9261e0f884f4930b011420c811f02fa051a4c1c5850ba926061fa814692ff23dc1a2496583f225924bec2170a2d25ee09081e086c70a6c1b1835689df100424184ee92f304a409582ec92ef12cc21b850e824b083c09249758832011416149738756097c1d24901920213c24b8c0bf019922e604d81f5117125be147833c83b313c449581d892db10dc2598281051e0e921e8c43709660ea41d2810707a125ae174830a877f041c072401784a6160400b4395877e) (ReplayFast.packedGroup 6 0x14e4239838508c6133418889ab13992476314846311d2294a29cc53911e70e04369453988d611d41c083830a720f1c48786cd099a278446d88e7846206e246dc38307020f1c2398463020e0f2c47388bb11b60c2c1b083788d9b243c1c18381078e26444f0453989da297448e80791212118c4798303060e29443d780410a721b32020c3f107c2010252ec62907060eb436c4a51870e0e14528490f88d611d40dd89b30426243a48ec529123906860c481ed0341296e235847308ea11c423180b1014a258a52cc0c70e9d295e3a8877102621c2a0b5c16b0f69243e083890e94ab01940094a53923a27e61c189f894a30254492455987020e0c2ac49f993f20ecc1d686f093f30e041c189f90dcd293e21f8770821304240674a4d818e1952464c189090e046c06388d111920682512c47308c60a1c18749fb875e24724f7c4d9051e1712034c06913f5273e23583810706118c1e3810709b226a614783ca92f704644e74945851a1152465c2e91195234e19b84d4915b064446947fd916622b416587fc921b0eb430349038a4e23a2237c46f13dd232e24689a88eb70b945124453870e03b43ad43a3885a114a1a9c35d0bb10d261728348854312941d1429f924a13a41a98357053e0a841bd8191096e11e20d7c4a7035d010602082c48a5b0df4200890d12a1140e29681da88ab0e0c1c083cc8417082c2ea44538a06114c22a88ca88a7240c2298502927f146449f44f187f613c20adc2050bce03644a2815a882306244bd81ed090a1042496c11f1259292e08981d0877f15340f181e508ce11bc0ca83e707de04ac1cd83bf048e004a524c2590625291e06387448747109c1d145bb8866084428f85ba925b10ec4964a2987560ecc1d286e08b6724ac4a8442f86fa10bc2d98421145110be271842e84bf126412f49df881e277a522c21507c5082e45f820a94530ecc5144a438272016c09b4a41823a155251dc217119d28e621a8181089d28c61d883ad0dc90e56245843309560e5248ac1fd030624520bfc1fd02fd282e18580b106210f16291893e8773085451c439588120ee450783950789265e19b837492bb00cc4cb491f8a3e0de22abc2151415152e146854a86d7128448f434386d60d0a2a9c493095e0cdc293895c86570ba419b832a800b154c2ab8004942b007c0254933810a020425782c68913122427b45b1883204840fc85b1008a096c0648933058927a64c381f1018e28542ed49d7849e26c603a8312933f166c2be499980c214ca4a6c2950b59252e2018a30923b0e0451d46bf87f61afa45ec4031331105e2018999018e252a100c3670402105c45e490b875e1b8a0d7c18b035e179a477c93d147a24721d2c4b3074917f610285fc8da307ac32d46458a3e242a2f4c4e7096a0cbc16380808bcf062c4a645e1823a075a1ecc49311d50b4620f844084fb0ff431f407780ee07b413e40778c3e138c0c5849d0bc2081c4f485e70bd2174c248836707b201dc18a841701320b4432143d98b2a0f62168c20705a2178603b8315082e0d9c04c89070a4a081c36884690c8915ce1f682c488d311fc0c581c7018e26e40f58411942a15ea1ecc37d08fe11a41ec43db88220c521ecc8ef07ae093c198830a87af11fc4eb43d3850e0c4a13ec49d08fa0f4a03bc48100ed06c61d8826280ef07a424e820703160f5c1ed85950ae615ac0e389b10346131c0d8806104fa0c6c03b43d38316081c1e984f107b217820b3c11f02cd0a76020829d058524060e3899e8bc30f4c48043d98baa0f6446c85e0947f103c2264a278766289a4c6c41f131928562b581a0875328541d449a787be269a47cc43b11f1269e4df82c5050a0b7a4b9c09b06e917964d385da85a317944f441af81b215ec2b981ae85270a4c220897305a110ae2ea88bf0855038609180e0947b0a3416d442f823a10ba0ecc09103b10db620f836c94770e0c1e387b6939f0fe40b78999128f251c468459d818e26642ce81a4923b060448e44df892e137c1be83b3139d26f646c859685e326f41f682f08bcb17942bc89b8885f10bc14985a68aab0a5c2aa4a39896e28de1ba8512946b10b42c04a3388122352518c3af133128be08e81da8d9f0ecc36740df823e10ec0be816902ca26d406e80df028e050420a80d089e707b427949838312260c4e14a2d896e08544674191831e06424eec9b502cd276e25a847893a710ec4dec4b513b5162e216890087af137c1eb4541885a240a17ac92505ea0d5a22ec41f07f624021edc57b07b50f5e1eb845d0a8215fc1edc5e713a50f5e1ed83d689e713cc2c5436f8c420dbc30942f7886a277217ac2f505ee26f41fb49c9942a0efa10cc1210431161624e8584874b10dc1d242f380fe0bcc03949bb876a26ea4cac37f132915be2b785de88b70f6c22d81d681c303844e445598c9a0eb43294555885e16b206dc0db0ab21552375c41d0dd528ae20e83b109320e82262c3b109321312512c37f1449253e0078011129d26f609381230025172e02289bd122906460c8801288b30ffc06383b30b960e3c22c894a94530b542204a2791de16662cc8440944b12942a04a2387621b7229bc5870a6d0e9e21b84b3074d28861f283f50291287e1f183c6843710ec10d83c88d7f0ff41fc86be932f01c404e42a3893a265a124c24905450d2614b83488dd7))) (q (q (ReplayFast.packedGroup 6 0xe0c3488693075e0eb434d85270d2d070e1028148830b044c1f4810f047a0fcc0558105045605941c0838309aa19b43358527075e1bc20a4c60701b2198a089c475021e08d41f9822b03c20fa411e80ab020a0594089875d0f1a1dbc3c881510cc6197c0ea81ad0e76170c397410f82261edc10f80ab020a044c1f483f307020f841c18233021e052422686ed0d2e03641b8873d028619a20a4c10f0466087c0e180ab07e611d41c1816d044e07840a486ed0d2e1ab42538429040a15820a4c18507c2044c1f4844b051624d2087c233039e11d410f83f3044e0784087816d08c60f8427c81c301560e044fa814903a216dc371866f0d5a05f40f688c90ca916de1f0818502260fa42258559851623720e7c23308c60f8410f84f90156041408983e907e60e041c3844d0db61bd433781cf11b60344356814303da19a43a1423388c60f8410f84f9015604141f483f307020e1c21e89f9039e034411984d511b61dc40b28143040616dc2ac477188c60f8427c81bd02fa1dc2119c9f9070e0e040e780d108c60f8410f84f9037a0fcc23a83830466089c0f088e903da243435548e9843e1e3a3b8c7090f1d08ce1f983e1028615643b881f10ec5087e08987b701560414474821f0466044c47984d50db31d7c36c87928deb06f437a477182de156226ac381070619b433783ad0cd50616089846b08c613540c287708de31bc434d80d90ce523a61f483f30466087c0b248db87d20fcc23a8125041e08cc0b2418582260f841f4844d030a118c23584d5015607423b8c7b70db727e41c083830c4e242c37642b987020e1415c410587060e1c08241bd87020e0c0de46d38f6e1e841c587508cd32934371464987e611d41b144178d3a07b433c4149870219d4358817d11b5044e47483e90cd20fcc1c180ab070e044c07481650d160e043698149099e0eac0e1847507c2118c119817d09f207843248187090e1b6c38484168cd30e0c0558387022603a447489f10cd11b660a887708cd302ac23a838107061b6436986690d1603643aa873d040a031c35481f30c9123a60a484cf0756070c05583f307020f842318227043e27c427c81430da61a2c36d8649030e121c0f884168293292c055c0ab0292118c48946cd8abe04e232dc8bd137a26e2326c28f08ab044422a453587020e0c29a864c82130e041c381088c231bfc159879682931b340a4811301560fcc0e6894506e223a432d899b0c221c241b888e90e86196c1c086d3018e1922474c3e907c208cc11a84508c231b341b880ab07e60e0432d899b12f5052636686110156052447988e90f1923fe295895082931b34055814911e70fa41f08233046a11320a4c6cd0c2202ac1f9847507021e341b8874f0292029c0f3865b06f70dec384c1f11275196e1f983e111fd052630886cd06e21d3c3c683f307c21c240a481350cb6266c49d48e986e226b21e6c3810706044c1e648e78df61e041588784879b0a241e64775851e1152366c0ab08d611d43ba86cd0472088c47981b88d9b02ac3ba88e90d9a0fcc1c083e11336239a4bdc8db0d611dd623584750eea08b40dc48e98d9a02ac235847511d206e44798239123a0f841f981430bed23a636683f307020f841018223042608340a188e9123b1c6c0f880ad121f1d0c3b181310df523ce1f4838107c20e0c228844d051a041c47883cc8eeb0e0c1c381850302039a38fc7450eea067438f45b7870223cc358837b0b6d23ce1c088cd03e217543a188d9018e26e435548e98c9a196c318863b0e4f10044e346e98efa1d3c0cc878c8d9b02ac23583e908ea0e041f089f511da27c40dc82310899184605584630756240c30840dd81ba045215dc2bb04b909a61c18385064609a2308c8f30c3a0ebc1c186d88a7307c44a145358cb20ebc32944bb86620c421b1c61103cd05ae056809f12c102ae1c0838308c618a40b580ab075627e44748523037b12ec37440ab81560e041c383630efa06f446380d30e9e06640ff878c837b02ac1b1877d02d611ac23a8381037a06e4476874f06f606640fe878c837b05ac1b1820d0d6206f411287b6837b05ac05583630efa11ac23a8381070e0e143c6819b033207ac393874f0cb623b42dc81bd007e29521b1c0ab02d618a423583f308ea0e041f08383078e27c41b181b90a6a084c29c871b0d9a0c5411788e78d62050c46dc37b0cb616de0f587428a730e040f481fd03fe196c374897b0ce90d8e055890f07060e041e3847308c6273c08384cd11760c4446d89e0815718a40e689f907060e041e380ab046a1eda055c383070207341e3862913f20dc43a7816b07e60f84231899b0f1a26b41b1837b09f213f4115823d01561e443b7873b025e075431d437b8dd2031c32d43638f1a0fcc1f088c7028605243588227004e1e440ea873a82d718a41f9838107c20e0c1fd816b038607341b883c713f212141b1899b0f1a07b40f886070d5e18ec20e8499028605b42db436382d607341c18381078e08d448e416b8a7205ac1b1877d0e4e27ac1c0838701a607f40cd878c86c718a40b5846b08ea0e0423189f911d20d8c47688e686c718a44fc846302d623a429c82390e3505ae29c89cd08d60e0c1c083c708c61364147890f08e626444d0837b06c60ddc0b5437b88e60e041c2846304ba0c4c1bd836102d527361c18381078e) (ReplayFast.packedGroup 6 0x1940a886090bfa043c1f983e102fa23f20a8c02704060fcc23a88c4821f0fa41f9838311c627d40b240ed826205d206cc443120a13c2040c7410e9e069c040873c80cb02ac0768065118e18d408480d9046e056c0c281eb0cf1036605583810d220194463863508060544076816d07c2118c27c81e903ee058433c88bd02362522032c0ab01b2197c076869d037a01940c186350232043c0f4816d07061a4c1c08691020a11ac23180c711a2156c2c3848312960eac26b869a837b02ac34e80ed046e056c33c81bd0d2e060c31a810903de06120dec0ed02b602ac1c1869301b2197c21483810d221a74200816d075a110c2da852b082e254206cc0ab01da05f40c086350212019411b815b082e0612032c0ed020a0364032418581560e044a1869082a302ac1c1869307021a44082846b08c60eac1d683af0d2e1a6c29084d681db03b405583830d260e0434881c30d3a06f434b85270d360ebc0a888e3047206120dec0ab03861a740de83830d260e04348810508d6118c1d68151039e1264252869b0d020cdc26d4151837a1dbc013820301560fa41f981650eba054432f41cf81560e0c349841d07021a441d680d711c60e840c285a103d223fa0e1c1bd01da009c10180ab07d20fcc1c188c70a4a148c31a86970db61dbc0b7865f02ca238c0b0874e837b03b40558381070606f434e85250a460f1a0dec1bd047203b6055802704060e0c1c381c301da1b6432f41c3820a009c10180ab08d60fa41f983e108c6059404084d7089a01920dec9f1030b02ac1c0869107e60f840c240278156009c3454185828614e431a416181560e0434888c7018e18d2087c10508d6118c08784d701b2044449b410f8156118c1f084f90d3a1e3c032818303e218d2032c0ab07061a4c1c0869113f61a6a013c02700ca088411b879281b311ac1c0838308c627bc26b4065821e0364013810501560e041c381f503fa1aac069863b018e1d043a281c7044a0584357806501021cf40d5872912b602120b0c22502b90366087802701b204141c0838703fa034c0b0815d044a1d9438f8745108602e405486fd0e6604c4010817482c30e0401381fd02c1019608281cf00c905862fb865b0c450576082846b07c2118c1d5893d09ae1b6a087c02703fa052406c8631070219ac01383e907c207d4331810f0cb61d141d584d5044a11320a4c381070e034a087c66b018e18c2040c383070e041c0744065820a11ac1c083e108c6135c49e86af0dce196436d865a804f036408781490efe04143b980ab07060e1c0e280650ea603a4076816102ba238c08387110ec61d0c38d878d01021cc401386fb0262007c0ba40818702008c23083ad0c4501960828773015606ac3958081020a1dcc1c08383070e0e14032871913e203443c68019073a099c3c1414981b202ac1f483f307c20e0c0a481bd0b72070c0be81850285073e0e3877c83870fcc23a867503da0d8c33141bd87e611d41b187090da21ac20a4c10507020f841c1838708c6231c27c852501a6148c1e386db0dd1043e1c1810f0de603643368149037a0e0c32983810dbe0e1c0698942837b0e0c05583e907e60f840be8143028e061647189dc82930e0c23a8125022707b4303410f81b20e0c336847507c2118c46384f9024a149429186070db606f206cc0d903ea192206cc0d9021e0e0c1c380ab029a03b40a4875e81b3043c1c1838701560534076811301b21d5411286490d51044e08783830c0e044c1c183810dbe11d41c381f30ca6034c523415b87e611d4117823703c1044e1128648821f043c08981850385044e0ad8383070e02ac0a680ed01b2044a0e1c18b07060e0436f86f303da16cc2f0415b821e062c1c1838102b607a42f0857d0afe16942ef89550dbe070c0c2c8c70379056e08281d30156053410e846307c213e42358105030a135c26c828f021e04740e98383070e02ac0a680ed070205b42e28183021206f421480d902b60dec39e41bd87020e0c0e786de830b0f841c18463030a03640de8793044213e43c781ed0de506f6055814d03a604140de821d843a090a0dec383015606140a686f10702036436f810f031607a42f0857d0af615fc2e9856b0bbe06f40e7c65b0ca5070e4a886f2837b07a41c183810dbe11fc2398463118e1bcc20084f5038e068c1c6835b13ad06161c1838701560534076875e821f0e0c1c380ab029a03b4087875f08d6118c08283ab021e135c36d83e107d211340c18535029a02ac1c0838301b21bc423486de821f05341c08383021e148c29386f5030a036439386de830b0e0c1c380ab01da044a087c383070e02ac0a680ed0db61494087811384621d52087c3810706036436f87270de504160558105021e08ac0e781bd022608140c287548227044c1f4810f047a0fcc0558105045605941c0838309aa19b43358527075e19ca0dec11308ea043c11a83f3045607841c083830d56181c1d783ad0d5e149c3564185839e11d4087823507e608ac0f083e9047a02ac0828165070606140e1877f030a073c06c838307d2043c11e83f301560414115816508ea08d40f081490226087c36d86ed0a4607b40de421f821e08ac1c183e9047a0fcc055810502ca11d411a81e1030a073c0e1876502a61c4c06c814907c2118c27286f303de194c0288146839f044c08780ab0702)) (q (ReplayFast.packedGroup 6 0x23342b78187038e04f20bbc6210c02081c30241758bce24ac461416b8fce21c40ac885482c308144e3415b9372031c46c85bc82a321bc3e38135108105361fc842e827b121c4c7407b80f622040cf880c8273066c400407b833201ea087c1ed01f3082407c408f811e163a084c1f1080a0df4063810f072204e44c385dd0aba04242d6413985520ad436683dc821f07c420285970b3e161c2d3855f0bb604e4156898682130aac09c40f9823a0e8a07bc1f51335036e0c380da81db261c2e8839081b70df42e040ab880a250204ac477062500e622f846d0625007e00f805500722852040c8bd03d6251a03dc19d102101ce1f08463021d01a600e824f08e6118c1894067803a093c2398463062101264fa871a8083036c03d402d81fa03fc07c802d0ec100ee1c08383088a03da016c3710e7d009603185328047121c2ce401d80820e0c0248067004601cc11f827f004a00b405780ad0b720f8423184fd08d60fa41c08383070e136c06982410dd20074142844f0a5200ec03486e11452288a034c38101021b9201dc3810706247409e86270c9e0eb4325401d84620f8423180af09fa02b4528846b07d200ec00d80ef00d2145c00e852880d3247c16f402d80d200961838239009e009401680ba80e7012402082b905fe0e041c380b1016e00ec00c823f01a21c6a011c049004605543868239047e1c440cd870e80cf019c0aa804100460124033807305120e041c2825d08e6118c4d54073851202543878385070209741f883e107060c1c17f84cd0e1a0f1c22282c30166066c388406780920104144807307020e1412e83e907e20fcc1f080ed00ce0bfc16188bb004a041c055804c80cf010403380ed8092010414480cf888a0b7a055c23102c9025626783cc80e70e041c180aa80d311cc231830e8093008c0244067851200ee1f8847307020f841c2846304ba26ac1b2803a803b11ac0278053003a053451d837906de1c1c3a680ed0ed9012638b846b122e014c46f804906f20dbc3da404986c2249201dc0ad0585009e1fc8a2680470104024802702b60e0c13f8069021211cc1c0838508c600ec1878365014a02dc1b080b504ba00641ba8379004611ac1f4822d04821442011c38707020f841f98147019e0e0c13f847308d60cb4024896100fe03a403382cb0e6e1d643b487850e06008c078813302a605d2033c7230e92067c3c1403b870609fc034810907e20e041f08385050e0bfc12e82c3014211cc23a83f106ae054403983e1070e0e1414e8012804f010415c816114a211cc15c8463061e00ec14282df070609fc235806706d2009c19785d70679019e23982b908c60c3c01d828505be019c239846307020e1412e804908d60fcc23a8471070e258c051891501a60254114871a812b11ac46783790e4a1e2c0cf874c80770a1416f806705720e1c1c2801b01de00ec2c680950b86028c51681cb06de1c943bd819b0f1500ee21e8381070a0974152838304fe012423583e907e211cc23a835712c205440bb8055007614f42b3816b05e602ec49a82230a2e0dbc3b6817d02f105ae231833d11e205aa0bec04907d20fcc1c181690eda054c22941778e020b3c383416b920602120b0c04902a9056e05680b102b50576043899882b70fc41c083e1070a0b0c12e8a2502ab01e40b5415186420dd20a7c7b7149e1eb2087c4f7047213f2033c381070a0a1415d4027804e11ac239838304fe0cbc03341098f520b2c3d240f7899a0f1a034c2cd059e1e8a01cc543007101060a7810f02121e6c034872100f20cd44848041015a02bc37f85b90f020b6c07b86110c79043e0848a5106ea043a0a7c10908e6118c185413d87020e0c36a410f87e204243ce879b021e1cd419f847306a20e041c3813d01a61d1c36480c70c8104f60348721027a02bc2dc413d8f3a04243cd810f0e6a0cfc1f8847306a201a439083f308ea0f8423180b90f02079c27e86a303da1b2a087c069013e1c82084c06901621c8207bc13502661d1c084876680d301a40ae877701f603dc3b389f50e8d01a603486ff02ba1ddc1c08387033a066c3a38781027a034a034c0690e5a05843cb815d0eee022c37b83e907020f841c3805d033a066c3a389f511da27c406987670eae26cc3cf8275089e04b446381ab087e24e434681770d2a0a9c0aa814f0a5901a60ae877702fa05843cb8151021e01a438a815d13ea1d9c3bb808b07020e1c47689f101a61d5c3cf812d13d901a60b0879702a2043c0ae877701160e041c381850ece06f43a380690e6a066c47689f101a61e043ab879f025a04f40ad86ff07d605b20dec15d033a1dda0c2c15d0eee27d40bec19d0e8d054602f81510ecd043e136827904e2043c3cc416d8042016c01c416182da1cd40ae877702fa022c1c08383070e0e140ce819b0e8e1e044fa80d113e2034c09e876700321e7c09686ff00b627dc0b0853a82fb0e041c180ef01fe03ec3cf876708920a341e541618a6205820b6c07508e6118c052831282c3099c3ca415d847e1e820adc0f50a5d054612087a0821f09a43ca410584da115413a40ab8222111c1e5408187060e041e386270dde195c5188a5880cb0ebc1d68626804f0e04013806502a2188c101810501560e0c31286090bfa043c0ad85f7018e1d0404081c7075a057431585270c51056e05580270406) (ReplayFast.packedGroup 6 0x20c192897d00a6145c1f783ed07d200dc1f18335003610f416f893f048208e408a83af078e00d4433819f06460d3c221819d013900de1748309060e027c4b480ad049a00dc456411581060c9428b83ed07de0f7c19a83e300420cc421e811508ce124c18281e107a605340ed8101033d076e0a681b90c3a0f340e381b584e2222208ac51707d20fb417483e309ce0b1c18985e9047a06d4127899d022a076c1398237088e1084065861d004e185a139c43d08920ab412d82bb0c3a09f4191844304e613041df444992ea032c0a641db87de0f7c04880a1137e051c0ed8237088f0f24223862f03e207ac330444782de11162f781ed0be90f2644b8893059e1fb2166c2cd03e205bc33842cd8cae07b431c4237900a21a40cd886083b709f421e83230576076c30e83b1046e07ac0f68650846f1f8c166886a81070cf40428083003212dc1e4800d00d608dc0dc444390c60b343f0442f85f20bfc05a8479049a00dc0c8442380260bb4126441784e20bbc442886502ae1faa1ffc4cd12dd0346509849301a10ebe26683ae87d7281411e413982720faa0cfc3ff033e203c0ce884887ff067c0cd81990ffd04e6138813887d709c41f5413980f604e442343eb80f6213213ec3fb07fe09f21eeca31143a1b721e9c36505be0af21e8c48509e1067e422880b033e21fa1e7c97108f10f3613886770d1207b444c43438c3a1a24341867f0cf612041a143bf8c3a0e561ca83b105aa1ad21d7c28f12450bce24980390626145c17483df12de235212aca130a9209520edc2b903b607ac0f682f287470b5430541db85720bbc0c48423023a110c4cf81da87430dd401889f2873b0a3c0d683d0807b0ad401e43958572120426185cf0b92166c29586eb142e1b5a0d9c97d050612d418b40c1874e239406081b3032d0e3600e81410df21d8c3b781350e7d06b614085c683530c4c1758374834f069c441882f0356216a0d3c1a91052069c41041a9835206b442b435d8c160d74309409588ce02521aec35d0c3d0e1630586050bf6187c1fe89c686f71fa43f887df0fea1f743fb81a90aa1070e25b81c2820b09b408285e90679053615c82ef0c2e18740a6860a865f0e144a743238bfe0bba18bc01906790c2e05e83d911d90a1618b837485070f8c21d821b12a509fe25a83e304fe0cba0bac61d0c3e17ec2f9860b0c0a18040f881748017093c00e828709ce002c1c9802904ef141421b850912de0a0c1974055940a11e201ec2770716015401e427b855a034c12ac38708f102760cd883c80b30c2c04e405584aa14ea00ac01500aa01620eac43d057609c441d88a103aa226a12ac58304a9056613882ef10261f640ac880284e720dc43681d510e109c6191861c81ff201443b887310c2209407f828480bb017445a82731151017613d8271115d015602a805d0fc901663dd87b90f8a1f0c3de805904f605721a7c8050fae0b34403432387621b3a06cc3fb08fa036218ec8751012209c18e887a862308a451b42f385aa18fa177c43d05e6199201ec13100790b8609882ee850b09dc0ae424585c20a14145831080fb0cf418b807c80430a04191833c800b1f5445288390042091400240fd87c20fc416040f5864227fc0e540f381e603d407e80f110b103d6079885301ea2192079c0f301fe03ec42a422f87ee0d3c4ae41f7832a08ba0a9c1f707b500060a9800086c727cc4cb408b811614ca1abc0b1015e13ea159c35705661f5415787ce85670ac415988a486af228c3e982b51161094e3fe82cd05921fca0a8c1510f82094a1a8c7db102a0b3c40d4283878e0a0c13f83ce850b0a1417043478a360e5214bc8cd026f17742e98137117908ce14b842104650a3604b812b04620792067c28d019d0cb626e898286170024185432b8c0a17cc32d86168633227c428838b11390c2e0038196820f041c00d42ad817e034a0adc1eb02b504be09782ac85e70b543334135826a0bbe1c5864285b712bc19542bb8d4a0ae616a869e855b212409887ca855718b40f5865c803f055c00f42a98d8e1b120afc15f00620fda153c49111ed0a9604889f28547126c2d18595132a0e7c18c84c2853b071c24e84c68533246c1df41bd87a60c3a025c3370c3901060f681bc800b2844158853e80070e042458478800303c40028545009600040018040852718641b48a44808f0a541a9835d068d00a60148046851313844a64275808a28844ba4269842223d2097c133025e1efa129c7cd0262213a11ec4e713b508de21d843701cd087e201821e821313740844235816a296a119c4dd0a5908be23b846e845713845204227890a27a2112c51f11dd008e20180228103046c04041a1890a06820d7c205035d088610b892c823f085c08f421f8902137a06fc21701bd08761f689a68417120422c4207890a13ca0f7c4e10aa907a6240858483a71204151411f823e23e20e7c28f0223044400d41bd8a5615e40c489c307aa075a064c20b0bb1010e20a849304b6219c06280c9034a26c412d82ef05da0a6402182c4810f0ba419b81bc80c30184043825283970c84042416d826605b20e1c1b7132606ea0dec48d061d0616210859b0aee0b54149417d895e1234469413783d6046c0c480c7090e100c2ee85db0baa174c2ae856b11b20e4409b8a43034206940ed827701f60096045802482f3)))) (q (q (ReplayFast.packedGroup 6 0xce418881900ba0572006c00d06020be417f80fd08f10036034800c805f0f841f882bc804f24841cb8971136d008616a86b2803f0f944c0401587660ec435c4011850209aa006c9b7057d002e20c82c280130fe423f856507ad001e11f843d000e08e400482e9066a002c1b3836506060c0417f80b5014a09141208231001a003e00d810d0021003625a800d001e078c2a6819503ca0fbc1fa812b0a2e0c7c211400f804e12d419a833705d2139c00780bd04f606dc49083df07ce05941d18035034e0354041400f873204e2006c027066e23ac46b8141061606dc11080e6801708c4005809f015a0c1c1848009066a0cdc11c8007087a003400f8099048213fc083801b057e06dc08689e302820f7c1f381e502ca05d2006c0090016027c0568079060e0c2425a8239000e10f4013800d048224fc27f800f03ca0fbc28b831f0029003e25a82e909ce003c05e827b036e0e041f5400f857e009c25a8335066e139c21e83990836003c0108033087625f418f8037009e00c401783f700fa007201bc16907ea048c09384228067014c00c812f0c5e190c18c8157059a0ecc3fc401984e221da007c271006e003c19180dd0035003627388d70482015406f806c8017002425a8335066e0ba411c800709ce10f4034823105e20b7c006814b021a006400f8493061a08f4189800b072602ec13b80330182077c4ae401f873a287a00cc03d00230e8c0cf400d887a002419a800704720cdc11882df048201a417484e7001a004400c80bb136a00d400f80bd036e069c0b1808300f6035200fc43d003d006621e82df122e067c05e81b7034e058c11b8083009a0352008c00d04720024118806909ce006401f80bb002201ee0f181e5055a0f9c1f785cd00510046003823900120cdc19a800d003202f4118893f007e02ec4da802707460c34069861d0022099c13881b700f6071c3f582cb110d00fe21e833505be12d419b82e909ce028401f83a2809b025c04989e501a6124c5248012807f0c3415f830504f500660048239066e08c400c8027813a0e9200cc3a3061a04e2006c43d00120cd40038239066e08c416f82f1127e09041748019009a003410c81f31222235c04a80910142245c4ac824f04fe0dcc20a836901ca069c210803f004e1a1a01fc6850d321a3c277867c801b001c11c8009066e0cd412082310032013421e82df05e224fc03484b505d2003405d803f008a04fc09d80bf0183139c13f82490a120fda006c019009a10f419a82df127e01a425a83370142245c1b9800d017f0f6404a830b03760e9c0d383cc809b10f419a801f85be067a00cc335066e006405d88d7136a011408f801f029a032c00d401f866e053424989c0803310f419a82df00d212d419b80a1122e05041b9801912b208640f98911012e024c0c983df082a272447182ef04e2105c0ac816b03361fbc0ab888e80330cdc00683d9057e0532006c4b505d2139c18289b700e202fc060806d032d002628e8007067a00644b682410462003400f80b106120bf404f804d01a210ec004804e806f01ec01b800f0c3a071c3e48881108e04c42224009801200bc24740d180a6003203ec7ab0e9604d4381404d896e0a7c0e1837512f9007e006823104820cf44b680190472007a01bc3dd087e01f40f681f1006e18e200fc053122e013c4da843b01760024017836102ca0dd410d80e8801b24fc1188241067a25b414382810032281c00f83ff0472001c00680b106120bf403c80ad013e055400a83ff0662013421d81b312a60a7c1ba404d857e139c0e180eb009a069c1e6892107ca27cc1a1404d829a03441cc8495079d005614689e503ca0fd4211400d927e0cf44b68287050209b400c8a0709ce0cc4026836106ca0c0417c80b5014a08d41ba8283038603ac006839912e211e40f1849501a2069c00a83c901ab0aac0b785ec81a309f430e83230729003607980d50019013619e896d050e09b400c8a07012a00e40dd804d01a210ec4a940d181aa00e404a81bb01d603cc006c00d033d013624981a905e5003616c80d504e2003200fc51d07fe03fc18383d9013e02b417e8309016204b411c800709ce0cf45038241046200644b682bf0282235c18580d104aa08840db80090a0e0134504814d04e20dec44f87d1003e21da07fc23901fe147419e801912da014c027822101be002407440ff8a3a0ffc07f82ff07b210f4180836505f2091405280b50472139c19e82410462047c00c828112da050446b82550a0e053413883c9036a066c40b40ff8a3a0ffc11c8007067a281c1208231023e0a1c4b685cb07b200640e180eb012a07cc10080e7829a069c0a683cc81830e94060809d863e0f8a041c80f0a8e20b203ec85f104501ee34386770c660a5c344406d838606dc08181010281005600a80fe80ab02ec0a085b905fa01e402a406b85f60cbc12e403d86ca09d201ac82500fa2012010c7cb11322124448889510d2016c01e400f907e21b40cc8864801b01ec400815d103d001e28e802106420ffc193806b00da139c007826f074a141c0e5850b0372001c0068509067a006412080e7009e00d201bc3dd0762044a01ac3210b1a05a44f383f307ea280c18082f506e90086273851d0462008404182e9064a25f428b805307de0fb41f480350602029421785e8806b139c28e80210462) (q (ReplayFast.packedGroup 6 0x2a426984d100d20dc4056808e8033028c32480a908d6118c00c81cf0476027612084d6803302d405883f307020f841c381470032034c05c83c5006900661f983e1028e13442698019013902e638e8743033a1dca059c01d07021ecc38381350e9902a6231801d049e11cc50540a3816e02bc03440a1803a1d0c1c5878c813b00741c0878f0f6e1c2c09a8750812b11ac1f4838107c20e0c2318451012a135a047c3f307c2051400e824f0702023a04cc01d07021bec3a182e10f1900661c38018812b04344d4408f8da6295c321408b88120e6a044c3750c2a0de200dc01b0b99021608680cc810709e42c7407d85d60c3a03dc481053900461fc801080f30dfc214828880e312a406d406f891a0bb44ec400987660022036c4970a8101ae1fd847d0762126427880d90bba176c2d2859b0b2a28ac1cf8441098a130c078826105b2023a031c5d5117e249c2ee859b0b4a127c1cf82c905a101862498a3280b3104c02c405f8a3a261202ec4850155016612d84930735015e1fe8184801b0604150826301ae0eac006893c80ab10d40c08527141d014e242832c80a3046c084404f803a093c07e404d88c611ac26d403f80b603ec01c401b877a0eec00d4039826605ec0b6403783e217ca01ac03503e218da01ac64703d61a9a001c18f0962000a013c407004d00ce00e82b5055e1c0a014c57b0ad615f42e980c70722275c0d240278802190a010c3650b61007e0c681f68033042c066401789720ea200ac9d9126500462cc838e801f004c17682470625001600a8004801b0f7c1f38164801707c40f586a0800b1b0c35e4001802e001c0058001001e0034181809f14120c241ab8307140e0afc17e897700220ee408280048003000400bc0ad001900060068303001e00cc0078a07000e002c28a8053001a2784181800f12ee02bc04f831700aa08a4000400f801e0034056800d060600340058007002e23041f783df09ce0fa425580a9028e262447d848904060c1c18482fd004211e40ee8018802f002c00388c107da0d541ef8489001a0c1c010843d05ba0d741d188b0801f001c005822d13110036006800b000e00a2006c00f0016001c006822d0a26262400f400d801e002c003800d002e08a4289801f88be11b405a804e802f0034503800f0016001c00b80b5067a0a1c50d80390a1d005e005800712ee14540068a07001e01440598243062e000610a80eb07460002006c00f000e002c28a805112ee10f42558989118208a400884ff07be0fb400b80a1016a0af4143848d1232135c1e5810701de000418e805f05ae003200bc007001612ac4c482290676123426b8107042a005a006c351004e0574031881c80030034000400f800e002c28a800f12ee281c008805304a6007a014c5570109009e0ae808b1055007e45488b3059e1fea00cc43d05ba00da007c43d000e002c460800f06ca0872007c00b000e230400c84ab091a10f416e833b07da028c05285e30622003c26b401980320d9c246800b000e23041f682f906b20d6c19d8989040623ec25580b70622084411684d7003e006a00cc00b000e00a44c44017887a0b741d18601001b20c442e81ab1115002e00c809f0032028421e84ff0032002c006833d014a0a1c15f400d801a002c18b8a0700321634003833d014a08b44b781ad12da0a1c10b8215045203ac0798375069a06f424982b304e2005a006c00b000e25bc0068a070032163419e80a5035a0a1c01c851111be0f7c49082b3029a22a440c883100c2228a006c9730031002e005828b087a0b7a005c0190142009c1d584ab0032139c01f8211042a013401a800d0016015c1a5891904060caa02bc06f00b1013601f82150422143401384ab0032139c265828f06ea0d341a58069062601c4264806b032e0e4c061822e807f009c269800700320a3c05181110485009e2558019000e0284013803f146e14441a589be804f009c01fc0070956123411484d6807b05442f84027800e00642558a370a220fbc1ef834b069a139c4ab848d0626135c11d8973014602840a38027039a01aa013c48d07d20f7c4fe8026806b0a6c1ba401980320d7c1ba4033940e0c1c15f4029844602ea005c41900160bfc1604017911a21f445a88af114e20cc044805f002d00861ef8572800321e442e888b10621fec02b8089000100665068018803f04340a881410bde17ac10385f4803300fc5038035000e241c19e896f035a25b414389a3003208b40268039015a007c4f983e51242075401e401f84da001200cc007134600fc19e828712da0c5c0d6896f140e00d448384e7029e0dd417589f307420f9414883ed12421afc02a8203042a085c07a822901d603cc00f80ad005206f40df847b018a008400c87fb00ae00ca010c42105720bbc010827109c604741be8537071d007e00f8271065501560268243096e074201fc4ab06ea123419d89f3000e01341018035045a268c11484d70756006c1e0810d037e0caa002c35d11620014455403d84e222d201bc27d056600fa01ac035000e00dc5038303060e02e4159860a806b283401b8007007a124427b83df067a0a1c01c8034807b00dc01e845f08da013e0de833c807b001c02688df134600f2026c511146e0fb44f9403f8c1a180c4e385f8807b080c1c24037800e0dd4255836106c60fb401ac2230a21) (ReplayFast.packedGroup 6 0x1e30d861f090a00140038017042a12dc30980050c0a07b40c4848507f6270c2ee859b003e1864149843707c60a14307842100ae005430585fb06ca008c08e82330c2d007e2ed85dd09c61d6c20e837f07f608ac03585fb11c2187200bc613000a18141fd8621083e270c08785dd0baa17ec2cd88bf04260db430780150c320dbc4934015897a24a407188b7087203840938265002e064403f81c0800f187c30281ed0c361804003801382ee263431040078c3e186c1fd8007001f05842fd40078c3e186c1fd88e1042e10ec30e81c7138617742ed856b0b2a06844e884c5018a185c30c886707c612cc305836900ad001601280a5004a025c049800503f2080400a861b0066279400981f308ce026c30980210c160a5430f848506ba0244023835305ca17543078591068a0da400f800f0496091c1b782dd014e001c1594015800a00940c1840f12b100162f980050c02061c012809b0c2602440fa8027078a187c24281f1080e005430d803313ca00ac016898b0a3a24c41b4817d0672256c055808512ce219c305402d890a009404d86210946107c01b402b8c261384307803905520ddc17284a90c420dac3c485be802b0f1430f8485004a026c30984e1012e0244134802b0c2e0054055860b06ca00b430782e500e2164c1a4402d897e13ac016804b04ad00561b48015055100ae1e2861f0c261adc2a9860b05520172013c1f50be600143008025012e024c30e8481093a009c153861f03e2101c01586170076064c09489e5024a16ec10185fb0b16188201dc49300260964045402b8c3e07c40bc402783ea0014300861b0056054c01386168057186c00286010c3a071c0c38025012e024c30f803303e200ec1e889e5041601d42ed82ed0026185c2ca849304b212ec03d4005804a025c04d818d03ea049407b85fb07ce04a44bc8315000a187c24281f1080e00f4516802b0c36124c4e58616807b187430f8621092e10b401bc36f0a010096012861f03f60f6c18a82010c2e0f9c20585f303ce186c0c68601004f0f144e2861c804b016c2768485004a07e4090802111ae2594305835d0066063430d8601123616ec2fd80c90c4100962f981f1080e121402d861309c207d44d2891b0a9a18042fd8187023200dc30e80270c2e034c1be80c7106a00941ad8341007a15b42d781a5095201d4043860e807b0df408c81ee804b031c0c381f1080e12144c380ed044e212c2ee85db038a0d942ae856b0c16290c0d282510049009e02d81f5006e18742f9891b0bf604642a689a5080e13b4013861300b2182c1ae89870bba01e430c84ad053200fc019861a806f17cc48d85fb02322694300854d080e13b430980370c2e0164305835d130e17742ea8079117e186414c8203042201b43104037838e061c0f884e106fa0e240638227009a034c2b48835068207a2013c05b0c26119c24684930922259430e86170c3e17cc01380c703e207d44d2891b0a9a078c30085fb01a608440c381c7106a1884113833f146900ce30f84850406083c108820d00b617ec3108601007a00cc0108036807b187c305835d019100ce22e898d007a1284300861d0066183a022c6050c0205dc10288e10bf500860fc8911004208b44f24021824207e40228021135d016e1b088b8809f23b40b3404d83e204f2024c1c9010500fe1da8431017a153a011c49304b6104c2e689e3029625aa00ec18903d6120420f84a10766031c040820b043e008c004801101f605cc00e403d88fa125c22e40398a3a0dd401c402d895e1234174802c8077121446681f10bc900e61088988806300bc0188464800b00140374035800a057a019c005119500be00282f6805b001423c4015800a0ba4275848d002a0b6a015c00506510076173808c803312f412f400b8806056a002c0350152007412783f1000a0a2c03480ad08190016002801907d20f8450c844a800b00d400580730009002e27f80a8800b00d400c8005003a093c1c08387005e01a405780ad0b721924019863d01a6002c01e40198152001401a801d00d202b400c82b5006600ec3854019806a007412783f107c200640548069015a0b14057864908c613f42dc804d021a193431e800b121d001601a80a900561ebc002843d0092013c057809f015a00b439c4005806a00ac3d7801d049e0fc41f0804f015a0b143828333000a0ac43d3402b806a00641c08383078e1934147843d0ed600ac0348779015e027c05687870e7200fc382402d848200d438287870ed600b402d8038809f00d4034404d80321dd2002c01907060e0400286bb00ca1b02024c7b1006b00d405880b70476012201ac0b106ce019c00e824f07d20fcc1c083e107060e1c23180b70c9202d40a3803506ca2804069844f08ae1c6a01ac3f307c202d40a3801907020e0c1e38149071a00d404c403d809e006400e824f07020e0c47380a10f1a001435d4019809a00f400c828b0a4e0b7a01ec03d009a0064235846309ae23c427f404d807a0064235846309b2033c026403d8032156400c854b047e257a00cc46b08c602a400c81cf013a02a400c833b125d006600c8a5101460f8405483f307020e1c047803d099a147404a8069015a051c069409587c20fcc0a1833700d20dd415480ad01661e2a01ec01d049e00bc1f083f3012a050c03480ad0f6200cc01e408f8032))) (q (q (ReplayFast.packedGroup 4 0xd1c30e8225038e17ec0d784110c3203141da854e801f1804003836105d6187c0008003090a001430281ed031610cc28f800f0be626e42348029091a1872007c575147a277a006c485000a18140f683d5080a101c20081d70c1617cc30b857b06ca15ac02140078c3e000424280050c0a07b40c580070bf6179c2bd856b001a101420384010c1617cc30b83650085003630f800f000f147c10b80890a29000e002860503da139c10182050bf6191428f80310be6101c04480050c0a139c28f80310be6046c51d84b30c320dfc25a860f09c60d84213800d0b4215e42d485ab05220a92000c61f000a181430d83fb090a06240f6800706c2000c30080131386058400a85db0bf6080c022856b0b2a274c30e8001038e27440d1861700ea124c03e401583da138c4e181610082176c2ea85fb0ae2172446c88e1042e274c22d861d0c1e074c24e807b06362402009c0130c01000e00382eb06c213a430f80050c0a186c0f6848507f6005c310841f1386043c2ee85d50bf6166c45f8213003e183c00a861900c6249c03583ad06d2187430b800312fd007e002860507f610ac4e140178c3e07b40c4861b07f612dc10a82f10842183c000805f0c3a270c2ee85d50b4a166c46c81b10c3210dc1f1836900ae182c1af80910a0628bc08b89290bf5) (ReplayFast.packedGroup 3 0xf0c0058619084a060430b8435000a181402885f303fa103c0bf802f006a013c0df400b8a4e18144ea84ad076e18040bb8a3f0316002c2f9400f8c3e001c00080030c42003c02a861c801f1024249860b080a001430284e300ee11f424b8601137618641bf8425031207b44e180530b0217742ed82e306d216242d2856b001e0eac2a780611472031412782d3034a0adc03a861314020d8403e400f8b2a0a8c00c860e800f0004003801b0c2d001e00286050c3e158c14b85f28007000451680050c0a18040c580010c3e07b42428003001a001c00781d906bd003e300861f000a1814000800303da003c30b84930812)) (q (ReplayFast.packedGroup 2 0x149428c820107b6186c31085f30c2e107c1d9849708fe02040f580c7041600740b88173001201240084001800a18140018621000217ec104861f031207b400680f88003003c30b861f000e182c20280030c42000400286050016187403b8601042605fc4e181370be5002e0c08617086a1884002848d0a4e) (ReplayFast.packedGroup 0 0x80050c0a07fc1e289070c3a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15157 : (runProg 6 (evenMask 217) (s15157,get4 s15157 0) p15157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h80 h90 h96 h103 h106
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u96 (R u80 (R u78 Z787 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4093 u15 15) u48 48) u79 79) u112 112)
  have u66 := (R (R (R (R Z4094 u15 15) u48 48) u79 79) u112 112)
  have u3 := (R (R (R (R Z4095 u15 15) u48 48) u79 79) u112 112)
  have u67 := (R (R (R (R Z4096 u15 15) u48 48) u79 79) u112 112)
  have u26 := (R (R (R (R (R Z4945 u15 15) u48 48) u79 79) u90 90) u112 112)
  have u39 := (R (R (R (R (R Z5005 u15 15) u48 48) u79 79) u103 103) u112 112)
  have good : Claims4 f s15157 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z7093,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u78 Z1546 78),(R u53 Z2758 53),(R (R (R (R Z4959 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z7695,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R u68 Z1853 68),(R u57 (R u26 Z2950 26) 57),Z5480⟩,⟨(R u68 Z999 68),(R u106 Z2174 106),(R Z3232 u64 64),Z6002⟩,⟨(R u96 Z1217 96),(R u121 (R u117 Z2538 117) 121),Z3613,Z6538⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7221,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u96 Z1634 96),(R u53 (R u39 Z2809 39) 53),(R (R (R (R Z5041 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z7796 u64 64),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,(R u117 Z1917 117),(R u57 Z3011 57),Z5530⟩,⟨(R u117 Z1058 117),Z2222,Z3301,Z6138⟩,⟨(R u26 Z1310 26),Z2635,Z3786,(R Z6626 u64 64)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z7511 u64 64),(R u78 Z263 78),(R u78 Z263 78)⟩,(R u96 (R u80 Z1652 80) 96),(R Z2880 u64 64),(R (R Z5165 u48 48) u112 112)⟩,⟨(R u65 Z851 65),Z1973,Z3061,Z5698⟩,⟨Z1123,Z2302,Z3382,Z6358⟩,⟨Z1393,Z2707,Z3837,(R Z6805 u64 64)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z7637,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u39 Z1771 39),(R u121 Z2931 121),Z5233⟩,⟨Z956,(R (R Z2082 u72 72) u112 112),(R u57 (R u53 Z3122 53) 57),Z5858⟩,⟨Z1172,(R u106 (R u78 Z2381 78) 106),Z3540,Z6450⟩,⟨Z1495,(R u117 Z2738 117),Z3880,Z6971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7117 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1568,(R u117 Z2780 117),(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R u4 Z554 4),Z7721,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1860 68),(R u121 Z2973 121),(R (R Z5492 u48 48) u112 112)⟩,⟨(R u68 Z1008 68),(R u106 Z2178 106),Z3245,Z6022⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2560,Z3675,Z6557⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7242,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u96 (R u80 Z1638 80) 96),(R u53 Z2819 53),(R (R Z5053 u15 15) u79 79)⟩,⟨⟨(R u78 Z684 78),(R Z7822 u64 64),(R u78 Z684 78),(R u78 Z684 78)⟩,Z1929,(R u57 Z3015 57),(R (R Z5571 u48 48) u112 112)⟩,⟨(R u117 Z1067 117),Z2236,(R Z3311 u112 112),Z6178⟩,⟨Z1347,Z2665,Z3803,Z6662⟩⟩,⟨⟨⟨Z281,Z7525,Z281,Z281⟩,(R u65 Z1692 65),Z2904,(R (R Z5177 u48 48) u112 112)⟩,⟨Z897,(R u39 Z1982 39),Z3086,(R (R Z5817 u48 48) u112 112)⟩,⟨Z1127,Z2321,Z3413,Z6374⟩,⟨(R u26 Z1410 26),Z2714,Z3859,Z6837⟩⟩,⟨⟨⟨(R u65 Z424 65),Z7646,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1815 u67 67),(R u121 Z2935 121),(R (R Z5297 u48 48) u112 112)⟩,⟨(R Z967 u67 67),(R u121 (R u106 Z2112 106) 121),(R u121 (R u117 Z3148 117) 121),Z5862⟩,⟨Z1179,Z2401,Z3563,Z6470⟩,⟨Z1500,(R u117 Z2742 117),Z3884,Z6986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1583 96),(R u117 Z2784 117),(R (R Z5028 u15 15) u79 79)⟩,⟨⟨Z599,Z7742,Z599,Z599⟩,Z1871,(R u121 (R u106 Z2978 106) 121),Z5498⟩,⟨(R u68 Z1015 68),(R u106 Z2186 106),Z3259,Z6062⟩,⟨(R u121 Z1277 121),Z2585,Z3733,Z6594⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7282 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u96 (R u80 Z1642 80) 96),(R u117 Z2833 117),Z5072⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z7839 u64 64),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,Z1937,(R u121 Z3029 121),Z5586⟩,⟨Z1088,Z2242,Z3353,Z6254⟩,⟨Z1364,Z2671,Z3823,(R Z6698 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u103 103),Z7533,(R (R (R Z330 u67 67) u72 72) u103 103),(R (R (R Z330 u67 67) u72 72) u103 103)⟩,Z1724,Z2909,Z5185⟩,⟨(R (R Z914 u66 66) u90 90),(R u39 Z1998 39),Z3097,(R (R Z5839 u48 48) u112 112)⟩,⟨Z1134,Z2342,Z3424,(R Z6398 u64 64)⟩,⟨(R (R Z1444 u76 76) u90 90),Z2718,Z3866,Z6872⟩⟩,⟨⟨⟨(R u65 Z431 65),Z7658,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u4 Z1825 4),(R u121 Z2939 121),Z5310⟩,⟨(R u4 Z976 4),(R u121 Z2121 121),(R Z3180 u64 64),Z5867⟩,⟨Z1195,(R u39 Z2418 39),Z3574,(R Z6490 u64 64)⟩,⟨(R u26 Z1518 26),(R u117 Z2747 117),(R (R Z4909 u15 15) u79 79),Z7003⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),(R Z7162 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1592,(R u117 Z2789 117),(R (R (R (R Z5037 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u78 Z634 78),Z7757,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u117 Z1903 117),(R u57 Z3001 57),Z5506⟩,⟨(R u53 Z1027 53),Z2191,(R u96 Z3294 96),Z6114⟩,⟨(R u26 Z1299 26),Z2610,Z3776,Z6610⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z7394 u64 64),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,(R u96 (R u80 Z1648 80) 96),(R u117 Z2845 117),Z5112⟩,⟨(R u78 Z695 78),Z1961,(R u121 Z3039 121),Z5693⟩,⟨Z1101,Z2276,Z3373,Z6278⟩,⟨Z1389,Z2703,Z3829,Z6719⟩⟩,⟨⟨⟨(R u4 Z341 4),Z7586,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u106 Z1746 106),(R u57 Z2922 57),Z5191⟩,⟨Z935,(R u39 Z2040 39),Z3101,(R (R Z5846 u48 48) u112 112)⟩,⟨Z1146,Z2347,Z3503,Z6426⟩,⟨Z1470,(R u53 Z2729 53),Z3875,Z6899⟩⟩,⟨⟨⟨(R u106 (R u78 Z473 78) 106),(R Z7677 u64 64),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,(R u4 Z1836 4),(R u121 Z2945 121),Z5430⟩,⟨(R u4 Z986 4),(R u106 Z2163 106),Z3206,Z5982⟩,⟨(R Z1207 u32 32),(R (R (R Z2451 u79 79) u103 103) u112 112),Z3591,Z6518⟩,⟨(R u78 Z1534 78),(R u53 Z2754 53),(R (R Z4925 u15 15) u79 79),Z7025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z7105,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1553,(R u53 Z2760 53),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z7699,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R u68 Z1854 68),(R u57 Z2951 57),(R (R Z5481 u48 48) u112 112)⟩,⟨(R u68 Z1002 68),(R u106 Z2175 106),(R Z3233 u64 64),Z6006⟩,⟨(R u96 Z1223 96),(R u121 (R u117 Z2544 117) 121),Z3620,Z6542⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7228,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u96 (R u80 Z1635 80) 96),(R u53 Z2810 53),(R (R Z5046 u15 15) u79 79)⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z7807 u64 64),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,(R Z1919 u103 103),(R u57 Z3012 57),(R (R Z5559 u48 48) u112 112)⟩,⟨(R u117 Z1062 117),Z2224,(R u96 Z3303 96),Z6142⟩,⟨(R u26 Z1311 26),Z2639,Z3787,Z6630⟩⟩,⟨⟨⟨Z264,Z7513,Z264,Z264⟩,(R u96 Z1654 96),(R Z2881 u64 64),(R (R Z5172 u48 48) u112 112)⟩,⟨(R u65 Z854 65),Z1974,(R Z3073 u64 64),Z5699⟩,⟨Z1124,Z2316,Z3384,Z6362⟩,⟨Z1394,Z2709,Z3839,Z6823⟩⟩,⟨⟨⟨(R u1 Z392 1),Z7640,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u39 Z1782 39),(R u121 Z2932 121),Z5234⟩,⟨Z961,Z2083,(R u57 (R u53 Z3123 53) 57),Z5859⟩,⟨Z1176,(R u78 Z2383 78),Z3545,Z6454⟩,⟨Z1496,(R u117 Z2739 117),Z3881,Z6972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7122,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1571,(R u117 Z2781 117),(R (R (R (R Z4995 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u4 Z560 4),(R Z7722 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1862 68),(R u121 Z2974 121),(R (R Z5493 u48 48) u112 112)⟩,⟨(R u68 Z1010 68),(R u106 Z2183 106),Z3247,(R Z6026 u64 64)⟩,⟨(R u57 Z1248 57),Z2576,Z3684,Z6558⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7247 u64 64),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u96 Z1639 96),(R u53 (R u39 Z2820 39) 53),(R (R Z5055 u15 15) u79 79)⟩,⟨⟨(R u78 Z685 78),(R Z7829 u64 64),(R u78 Z685 78),(R u78 Z685 78)⟩,Z1931,(R u121 Z3026 121),Z5576⟩,⟨(R u117 Z1069 117),Z2238,Z3331,Z6194⟩,⟨Z1349,Z2666,Z3805,Z6666⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z7527,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,(R u65 Z1700 65),Z2906,Z5180⟩,⟨Z903,(R u39 Z1984 39),Z3092,(R (R Z5821 u48 48) u112 112)⟩,⟨Z1128,Z2325,Z3417,Z6378⟩,⟨(R u96 Z1425 96),Z2715,Z3860,Z6842⟩⟩,⟨⟨⟨(R u65 Z427 65),Z7649,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1816 u67 67) u103 103),(R u121 Z2936 121),Z5302⟩,⟨(R Z968 u67 67),(R u121 (R u106 Z2115 106) 121),(R u121 (R u117 Z3149 117) 121),Z5864⟩,⟨Z1180,(R u39 Z2412 39),Z3566,Z6478⟩,⟨(R u26 Z1505 26),(R u117 Z2743 117),(R (R Z4904 u15 15) u79 79),Z6990⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z7143,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u96 Z1584 96),(R u117 Z2785 117),(R (R (R (R Z5029 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u78 Z631 78),Z7748,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u53 (R u39 Z1874 39) 53),(R u121 (R u106 Z2980 106) 121),Z5502⟩,⟨(R u68 Z1016 68),(R u106 Z2187 106),Z3260,Z6066⟩,⟨(R u121 Z1279 121),Z2598,Z3737,(R Z6598 u64 64)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7292 u64 64),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u96 Z1643 96),(R u117 Z2834 117),(R (R Z5095 u48 48) u112 112)⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z7841 u64 64),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,Z1939,(R u121 Z3036 121),(R (R Z5687 u48 48) u112 112)⟩,⟨Z1090,(R (R Z2264 u42 42) u48 48),Z3355,Z6258⟩,⟨Z1378,Z2677,Z3826,Z6702⟩⟩,⟨⟨⟨(R (R (R (R Z332 u67 67) u72 72) u79 79) u103 103),Z7567,(R (R (R (R Z332 u67 67) u72 72) u79 79) u103 103),(R (R (R (R Z332 u67 67) u72 72) u79 79) u103 103)⟩,(R (R Z1734 u2 2) u42 42),(R u57 Z2914 57),Z5186⟩,⟨(R (R Z915 u66 66) u90 90),Z2030,Z3098,(R (R Z5842 u48 48) u112 112)⟩,⟨Z1135,Z2344,Z3425,Z6410⟩,⟨Z1447,(R u53 Z2721 53),Z3868,(R Z6873 u64 64)⟩⟩,⟨⟨⟨Z436,Z7661,Z436,Z436⟩,(R u4 Z1828 4),(R u121 Z2942 121),Z5311⟩,⟨(R u4 Z978 4),(R u121 Z2125 121),(R Z3181 u64 64),Z5868⟩,⟨Z1198,Z2439,Z3575,Z6494⟩,⟨(R u96 Z1528 96),(R u117 Z2748 117),(R (R (R (R Z4914 u15 15) u48 48) u79 79) u112 112),(R Z7021 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u68 (R (R Z174 u66 66) u67 67) 68) u72 72) u76 76),(R Z7171 u64 64),(R (R (R u68 (R (R Z174 u66 66) u67 67) 68) u72 72) u76 76),(R (R (R u68 (R (R Z174 u66 66) u67 67) 68) u72 72) u76 76)⟩,Z1597,Z2805,(R (R (R (R Z5038 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u78 Z635 78),(R Z7768 u64 64),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u117 Z1905 117),(R u57 Z3002 57),Z5507⟩,⟨(R u53 Z1032 53),Z2193,Z3295,Z6126⟩,⟨(R u26 Z1300 26),Z2611,Z3778,Z6614⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z7397 u64 64),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,(R u96 (R u80 Z1649 80) 96),(R u117 Z2847 117),Z5114⟩,⟨(R u78 Z703 78),Z1963,(R u121 Z3040 121),Z5694⟩,⟨Z1108,(R u106 Z2282 106),Z3375,Z6286⟩,⟨Z1390,Z2704,Z3830,Z6736⟩⟩,⟨⟨⟨(R u4 Z346 4),Z7599,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u106 Z1755 106),(R u57 Z2927 57),Z5192⟩,⟨(R Z938 u3 3),(R (R (R Z2078 u72 72) u103 103) u112 112),Z3102,(R (R Z5852 u48 48) u112 112)⟩,⟨Z1151,Z2348,Z3530,Z6438⟩,⟨Z1472,(R u53 Z2732 53),Z3876,(R Z6900 u64 64)⟩⟩,⟨⟨⟨(R (R Z514 u3 3) u15 15),(R Z7686 u64 64),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u4 Z1837 4),Z2946,(R (R Z5447 u48 48) u112 112)⟩,⟨(R u4 Z987 4),(R u106 Z2164 106),Z3207,Z5990⟩,⟨(R Z1208 u32 32),(R (R (R Z2452 u79 79) u103 103) u112 112),Z3593,Z6522⟩,⟨(R u78 Z1536 78),(R u53 Z2755 53),(R (R (R (R Z4930 u15 15) u48 48) u79 79) u112 112),(R Z7026 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7112,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1564,(R u53 Z2761 53),(R (R (R (R Z4972 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z7703,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R u68 Z1857 68),(R u57 (R u26 Z2953 26) 57),Z5485⟩,⟨(R u68 Z1004 68),(R u106 Z2176 106),Z3242,Z6014⟩,⟨(R u96 Z1226 96),(R u121 (R u117 Z2550 117) 121),Z3635,Z6546⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7232,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u96 Z1636 96),(R u53 Z2817 53),(R (R Z5050 u15 15) u79 79)⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z7814 u64 64),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,Z1924,(R u57 Z3013 57),(R (R Z5568 u48 48) u112 112)⟩,⟨(R u117 Z1064 117),Z2225,(R u96 Z3305 96),Z6158⟩,⟨(R u26 Z1313 26),Z2660,Z3789,Z6642⟩⟩,⟨⟨⟨(R u78 Z274 78),Z7516,(R u78 Z274 78),(R u78 Z274 78)⟩,(R u1 Z1663 1),Z2902,(R (R Z5174 u48 48) u112 112)⟩,⟨Z864,Z1975,(R Z3074 u64 64),(R (R Z5789 u48 48) u112 112)⟩,⟨Z1125,Z2319,Z3385,Z6366⟩,⟨(R u26 Z1396 26),Z2710,Z3841,Z6827⟩⟩,⟨⟨⟨(R u65 Z415 65),Z7641,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1805,(R u121 Z2933 121),(R (R Z5251 u48 48) u112 112)⟩,⟨(R Z964 u67 67),(R u57 Z2095 57),(R u121 (R u117 Z3136 117) 121),Z5860⟩,⟨Z1177,(R u106 (R u78 Z2392 78) 106),Z3546,Z6458⟩,⟨Z1497,(R u117 Z2740 117),Z3882,Z6976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1580 96),(R u117 Z2782 117),(R (R Z5000 u15 15) u79 79)⟩,⟨⟨(R u4 Z561 4),(R Z7732 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1863 68),(R u121 (R u106 Z2975 106) 121),Z5495⟩,⟨(R u68 Z1012 68),(R u106 Z2184 106),Z3257,Z6030⟩,⟨(R u121 Z1274 121),Z2581,Z3726,Z6562⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7251,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u96 (R u80 Z1640 80) 96),(R u53 Z2821 53),Z5058⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z7831 u64 64),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,Z1933,(R u121 Z3027 121),Z5583⟩,⟨Z1076,Z2239,Z3341,Z6202⟩,⟨Z1358,Z2667,Z3806,(R Z6670 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u79 79),Z7529,(R (R (R Z328 u67 67) u72 72) u79 79),(R (R (R Z328 u67 67) u72 72) u79 79)⟩,Z1706,Z2907,Z5182⟩,⟨(R (R Z911 u66 66) u90 90),(R u39 Z1986 39),Z3095,(R (R Z5822 u48 48) u112 112)⟩,⟨Z1129,Z2334,Z3420,Z6390⟩,⟨(R u96 Z1427 96),Z2716,Z3861,(R Z6847 u64 64)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z7650,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1818,(R u121 Z2937 121),Z5306⟩,⟨(R Z969 u67 67),(R u121 (R u106 Z2117 106) 121),Z3158,Z5865⟩,⟨Z1182,Z2413,Z3568,Z6482⟩,⟨(R u26 Z1507 26),(R u117 Z2744 117),(R (R Z4906 u15 15) u79 79),Z6995⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R Z7157 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u96 Z1586 96),(R u117 Z2786 117),(R (R Z5035 u15 15) u79 79)⟩,⟨⟨(R u78 Z632 78),Z7755,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u53 Z1879 53),Z2999,Z5504⟩,⟨Z1018,(R u106 Z2188 106),Z3261,Z6070⟩,⟨(R u121 Z1280 121),Z2607,Z3756,Z6602⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7310,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u96 Z1645 96),(R u117 Z2836 117),Z5101⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z7842 u64 64),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,Z1942,(R u121 Z3037 121),(R (R Z5688 u48 48) u112 112)⟩,⟨Z1093,(R u106 Z2270 106),Z3357,Z6262⟩,⟨Z1381,Z2693,Z3827,(R Z6706 u64 64)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7576,(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1738 u2 2) u42 42),(R u57 Z2918 57),Z5189⟩,⟨(R (R Z916 u66 66) u90 90),(R u39 Z2033 39),Z3099,(R (R Z5843 u48 48) u112 112)⟩,⟨Z1136,Z2345,Z3427,Z6414⟩,⟨Z1450,(R u53 Z2725 53),Z3873,(R Z6880 u64 64)⟩⟩,⟨⟨⟨Z440,(R Z7672 u64 64),Z440,Z440⟩,(R u4 Z1831 4),(R u121 Z2943 121),Z5312⟩,⟨(R u4 Z980 4),(R u121 Z2126 121),Z3183,Z5871⟩,⟨(R Z1203 u32 32),(R (R (R Z2449 u79 79) u103 103) u112 112),Z3577,Z6498⟩,⟨(R u96 (R u78 Z1529 78) 96),(R u117 Z2751 117),(R (R Z4919 u15 15) u79 79),Z7023⟩⟩⟩,⟨⟨⟨⟨Z175,(R Z7187 u64 64),Z175,Z175⟩,(R Z1605 u79 79),(R u53 Z2807 53),(R (R (R (R Z5039 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R Z651 u79 79),Z7770,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u117 Z1907 117),(R u57 Z3003 57),Z5508⟩,⟨(R u53 Z1038 53),Z2207,(R u96 Z3297 96),Z6130⟩,⟨(R u26 Z1302 26),Z2623,Z3780,Z6618⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z7502,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,(R u96 Z1650 96),Z2859,(R (R Z5131 u48 48) u112 112)⟩,⟨(R u65 Z840 65),Z1971,(R u121 Z3041 121),Z5695⟩,⟨Z1119,(R (R Z2293 u76 76) u112 112),Z3378,Z6350⟩,⟨Z1391,Z2705,Z3833,Z6752⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z7622 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1761 u66 66),(R u57 Z2929 57),Z5208⟩,⟨Z948,(R (R (R Z2080 u72 72) u103 103) u112 112),(R u57 (R u53 Z3110 53) 57),Z5855⟩,⟨Z1160,Z2356,Z3531,Z6442⟩,⟨Z1485,(R u53 Z2736 53),Z3877,Z6911⟩⟩,⟨⟨⟨(R (R Z515 u3 3) u15 15),(R Z7687 u64 64),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u4 Z1838 4),(R u57 Z2947 57),Z5451⟩,⟨(R u4 Z989 4),(R u106 Z2166 106),Z3209,Z5994⟩,⟨(R u96 Z1210 96),(R u57 (R u53 Z2512 53) 57),Z3594,Z6526⟩,⟨(R u96 (R u78 Z1540 78) 96),(R u53 Z2756 53),(R (R Z4936 u15 15) u79 79),(R Z7035 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z7115,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1566,(R u53 Z2762 53),(R (R Z4974 u15 15) u79 79)⟩,⟨⟨(R u4 Z548 4),Z7716,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1859 68),(R u57 (R u26 Z2955 26) 57),(R (R Z5488 u48 48) u112 112)⟩,⟨(R u68 Z1006 68),(R u106 Z2177 106),Z3243,Z6018⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u121 (R u117 Z2551 117) 121),Z3641,Z6554⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7237 u64 64),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u96 Z1637 96),(R u53 (R u39 Z2818 39) 53),(R (R Z5051 u15 15) u79 79)⟩,⟨⟨(R u78 Z683 78),(R Z7817 u64 64),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1928,(R u57 Z3014 57),(R (R Z5570 u48 48) u112 112)⟩,⟨(R u117 Z1065 117),Z2228,(R u96 Z3308 96),Z6162⟩,⟨Z1346,Z2661,Z3801,Z6658⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z7520,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,(R u65 Z1689 65),Z2903,(R (R Z5176 u48 48) u112 112)⟩,⟨(R u26 Z882 26),Z1976,(R Z3075 u64 64),(R (R Z5801 u48 48) u112 112)⟩,⟨Z1126,Z2320,Z3412,Z6370⟩,⟨(R u26 Z1398 26),Z2713,Z3854,(R Z6828 u64 64)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z7643,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1814 u67 67) u103 103),(R u121 Z2934 121),(R (R Z5294 u48 48) u112 112)⟩,⟨(R Z966 u67 67),(R u57 Z2099 57),(R u121 (R u117 Z3142 117) 121),Z5861⟩,⟨Z1178,(R u106 (R u78 Z2393 78) 106),Z3550,Z6462⟩,⟨Z1498,(R u117 Z2741 117),Z3883,Z6980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7131,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1581 96),(R u117 Z2783 117),(R (R (R (R Z5022 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u4 Z566 4),Z7739,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1864 68),(R u121 Z2977 121),Z5496⟩,⟨(R u68 Z1013 68),(R u106 Z2185 106),Z3258,Z6058⟩,⟨(R u121 Z1276 121),Z2582,Z3729,(R Z6566 u64 64)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7259,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u96 Z1641 96),(R u53 (R u39 Z2822 39) 53),(R (R Z5066 u48 48) u112 112)⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z7832 u64 64),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,Z1935,(R u121 Z3028 121),Z5585⟩,⟨Z1087,Z2241,Z3352,Z6226⟩,⟨Z1363,Z2668,Z3809,Z6694⟩⟩,⟨⟨⟨(R (R (R (R Z329 u67 67) u72 72) u79 79) u103 103),(R Z7530 u64 64),(R (R (R (R Z329 u67 67) u72 72) u79 79) u103 103),(R (R (R (R Z329 u67 67) u72 72) u79 79) u103 103)⟩,Z1712,Z2908,Z5184⟩,⟨(R Z913 u66 66),(R u39 Z1995 39),Z3096,(R (R Z5838 u48 48) u112 112)⟩,⟨Z1130,Z2336,Z3422,Z6394⟩,⟨(R u96 Z1438 96),Z2717,Z3862,(R Z6862 u64 64)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z7651 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u4 Z1822 4),(R u121 Z2938 121),Z5309⟩,⟨Z970,(R u121 (R u106 Z2119 106) 121),(R Z3179 u64 64),Z5866⟩,⟨Z1186,(R u39 Z2415 39),Z3570,Z6486⟩,⟨Z1509,(R u117 Z2745 117),(R (R Z4907 u15 15) u79 79),Z6999⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z7161,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R u96 Z1588 96),(R u117 Z2788 117),(R (R (R (R Z5036 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u78 Z633 78),Z7756,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u53 (R u39 Z1885 39) 53),(R u57 Z3000 57),Z5505⟩,⟨Z1023,Z2189,Z3263,(R Z6098 u64 64)⟩,⟨(R Z1282 u90 90),Z2608,Z3775,Z6606⟩⟩,⟨⟨⟨Z225,Z7341,Z225,Z225⟩,(R u96 Z1647 96),(R u117 Z2843 117),(R (R Z5108 u48 48) u112 112)⟩,⟨(R u80 (R u78 Z694 78) 80),Z1945,(R u121 Z3038 121),(R (R Z5692 u48 48) u112 112)⟩,⟨Z1098,(R u106 Z2271 106),Z3359,Z6270⟩,⟨Z1388,Z2697,Z3828,(R Z6710 u64 64)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z7582,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u106 Z1743 106),(R u57 Z2920 57),Z5190⟩,⟨Z917,(R u39 Z2036 39),Z3100,(R (R Z5845 u48 48) u112 112)⟩,⟨Z1137,Z2346,Z3501,Z6418⟩,⟨Z1469,(R u53 Z2726 53),Z3874,Z6889⟩⟩,⟨⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z7676,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,(R u4 Z1834 4),(R u121 Z2944 121),(R (R Z5424 u48 48) u112 112)⟩,⟨(R u4 Z984 4),(R u121 Z2128 121),Z3205,Z5923⟩,⟨Z1205,(R (R Z2450 u79 79) u112 112),Z3589,Z6502⟩,⟨(R u96 Z1530 96),(R u117 Z2752 117),(R (R Z4920 u15 15) u79 79),Z7024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z176 1),Z7213,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u96 Z1633 96),(R u53 Z2808 53),(R (R (R (R Z5040 u15 15) u48 48) u79 79) u112 112)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z7785,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,(R u117 Z1914 117),(R u57 Z3010 57),(R (R Z5525 u48 48) u112 112)⟩,⟨(R u117 Z1053 117),Z2220,(R u96 Z3299 96),Z6134⟩,⟨(R u26 Z1305 26),Z2634,Z3783,Z6622⟩⟩,⟨⟨⟨(R u78 Z262 78),Z7510,(R u78 Z262 78),(R u78 Z262 78)⟩,(R u96 (R u80 Z1651 80) 96),Z2878,Z5136⟩,⟨(R u65 Z845 65),Z1972,Z3052,Z5696⟩,⟨Z1121,Z2299,Z3380,Z6354⟩,⟨Z1392,Z2706,Z3835,Z6800⟩⟩,⟨⟨⟨(R u4 Z353 4),Z7633,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1765,(R u121 Z2930 121),Z5221⟩,⟨Z954,(R (R (R Z2081 u72 72) u103 103) u112 112),(R u57 (R u53 Z3116 53) 57),Z5856⟩,⟨Z1169,(R u106 Z2379 106),Z3534,(R Z6446 u64 64)⟩,⟨Z1490,(R u117 Z2737 117),Z3879,Z6926⟩⟩,⟨⟨⟨Z535,Z7691,Z535,Z535⟩,(R u68 Z1848 68),(R u57 Z2948 57),(R (R Z5474 u48 48) u112 112)⟩,⟨(R u4 Z990 4),(R u106 Z2173 106),Z3211,Z5998⟩,⟨Z1212,(R u57 (R u53 Z2518 53) 57),Z3596,Z6534⟩,⟨(R u96 (R u78 Z1542 78) 96),(R u53 Z2757 53),(R (R Z4958 u15 15) u79 79),Z7089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15157 ok15157)
