import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s41121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144050661371723990) (lf 8191345242015231868948) (lf 90117)) (node (lf 87650737709102135901454371) (lf 1008905279020367879) (lf 990906273405468732) (lf 87650737709102135901454371)) (node (lf 8523341879) (lf 1144050653250650166) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701903) (lf 96763667513392) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1384593) (lf 3326217) (lf 7969930271034297679894) (lf 1384593)) (node (lf 12416589993) (lf 1035947770123173978) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 8265123247394833252438) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 1130525566220091472) (lf 1859747) (lf 1859747))) (node (node (lf 1204243) (lf 3326265) (lf 855771894291857440) (lf 1204243)) (node (lf 96218744414351) (lf 981879282807193644) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 1022408384407977998) (lf 15101206729) (lf 15101206729)) (node (lf 9150666052578913616040) (lf 6789077437138304417806) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6107127819) (lf 3424615) (lf 8560118003799113007142) (lf 6107127819)) (node (lf 1098979476296319124) (lf 102266661453876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 1022425977399590938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507191877809) (lf 8191246159524894654478) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1204359) (lf 136905641238745) (lf 7010483406417541988374) (lf 1204359)) (node (lf 125905424130211) (lf 131950455947318) (lf 8560226103384309628990) (lf 125905424130211)) (node (lf 1450145) (lf 125356808634426) (lf 1450145) (lf 1450145)) (node (lf 140202699612375) (lf 1022425979412856888) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403045515) (lf 3277079) (lf 8117288053041151606810) (lf 10403045515)) (node (lf 11745452171) (lf 15033171975) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 131956025983066) (lf 6107521035) (lf 6107521035)) (node (lf 9003074083391570215076) (lf 6051171644292049518604) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 8191246169420499304480) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 126455380754476) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 1130488178797658132) (lf 14430134419) (lf 14430134419)) (node (lf 1941707) (lf 7674539167076483022862) (lf 1941707) (lf 1941707))) (node (node (lf 14832328845) (lf 3359091) (lf 8560118009296671146032) (lf 14832328845)) (node (lf 93696104730988573316399126) (lf 9371927873127721943092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 792721501991600160) (lf 136904298930391) (lf 136904298930391)) (node (lf 811091) (lf 8191029990041315360788) (lf 811091) (lf 811091)))) (node (node (node (lf 1613957) (lf 14093884496544902529086) (lf 7305658333195195957270) (lf 1613957)) (node (lf 56628540137507) (lf 1144016568860000314) (lf 8117540284307098763344) (lf 56628540137507)) (node (lf 55531042054213) (lf 1144031961552699470) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555735073) (lf 124809334456380) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1417357) (lf 3162407) (lf 999883785980313626) (lf 1417357)) (node (lf 90673421238059478307602444) (lf 15435874309) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832771213) (lf 136354877866086) (lf 14832771213) (lf 14832771213)) (node (lf 1908841) (lf 8191075021639542636556) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 3391829) (lf 7010555471708161441828) (lf 118207768879251)) (node (lf 16174686353) (lf 102266258800686) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632852) (lf 1044959918052671508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177957) (lf 6493992582353198022670) (lf 16175177957) (lf 16175177957))) (node (node (lf 4228128791) (lf 3383707) (lf 8117540266714912718896) (lf 4228128791)) (node (lf 136901614280857) (lf 136351522422836) (lf 136901614280857) (lf 136901614280857)) (node (lf 50033349713947) (lf 1130524463487221792) (lf 50033349713947) (lf 50033349713947)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795)))) (node (node (node (lf 204817) (lf 1974497) (lf 8560117995003019984918) (lf 204817)) (node (lf 3288670247) (lf 688133) (lf 3288670247) (lf 3288670247)) (node (lf 118210990497987) (lf 14630469716) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709890961569) (lf 1022435875822960708) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5435957263) (lf 3244337) (lf 6494001599448057430048) (lf 5435957263)) (node (lf 26941189316623) (lf 17046741118) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 124803965485068) (lf 52232104501263) (lf 52232104501263)) (node (lf 108807751488355205487591464) (lf 8560145011103226118156) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5973155865) (lf 3490139) (lf 8560145024297365651492) (lf 5973155865)) (node (lf 33538930286629) (lf 125356003328046) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 1022435872735952918) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449731119) (lf 7010591488410552565774) (lf 7449731119) (lf 7449731119))) (node (node (lf 10551960982613844508686) (lf 11543830572) (lf 7969930289725995352120) (lf 10551960982613844508686)) (node (lf 1126004372998013082) (lf 1035945568885194806) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 1022439172210409508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523817079) (lf 8117396136133673811988) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 548871) (lf 66527500640313) (lf 693636810013884438) (lf 548871)) (node (lf 11476983971) (lf 12080021509) (lf 1044953867785797692) (lf 11476983971)) (node (lf 17114325167) (lf 981886979388588090) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 1022424879364341808) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1646761) (lf 3260685) (lf 8117540252421261557782) (lf 1646761)) (node (lf 1400875) (lf 14630469639) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 9371954913417183887446) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280612) (lf 999917871176597592) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5570207763) (lf 3473723) (lf 999887084515196960) (lf 5570207763)) (node (lf 131404458745999) (lf 1116987273641623596) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948497) (lf 124804099702798) (lf 16174948497) (lf 16174948497)) (node (lf 892971) (lf 7305586271203111387150) (lf 892971) (lf 892971))) (node (node (lf 14698111123) (lf 3359083) (lf 8117423167627042734118) (lf 14698111123)) (node (lf 34638441930803) (lf 1026919677798547508) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526426882133) (lf 972862188551864346) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507057660081) (lf 8191327224318187470862) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597579) (lf 16712016057) (lf 8117288050842128351254) (lf 1597579)) (node (lf 99517413531813) (lf 442375) (lf 8191345265104976052286) (lf 99517413531813)) (node (lf 5570601027) (lf 9372026955618059157562) (lf 5570601027) (lf 5570601027)) (node (lf 139653010940122) (lf 1022435875017654328) (lf 139653010940122) (lf 139653010940122))) (node (node (lf 13624369291) (lf 3440927) (lf 6494001596149522546714) (lf 13624369291)) (node (lf 1417261) (lf 1035953267547095140) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 9371972933313251541088) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 7674485122781442850828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182981044251920580612) (lf 3211591) (lf 8191291205416773091360) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 139649520484396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076883) (lf 1022413882368851988) (lf 51133264076883) (lf 51133264076883)) (node (lf 1958091) (lf 8559982882616152113166) (lf 1958091) (lf 1958091))) (node (node (lf 14832279693) (lf 3506547) (lf 936845484885508144) (lf 14832279693)) (node (lf 66524279136297) (lf 9371954894725486215220) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930377) (lf 124805307662368) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023669) (lf 6493974571253223391252) (lf 2023669) (lf 2023669)))) (node (node (node (lf 319495) (lf 17114783967) (lf 6789194535126662774806) (lf 319495)) (node (lf 88859811120682653817520134) (lf 123154362794062) (lf 8560280156475442823248) (lf 88859811120682653817520134)) (node (lf 11953940565910847266820) (lf 1144034160575987790) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 12986944728738600452128) (lf 127558583386172) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 3154239499) (lf 3309863) (lf 8117423161029972967450) (lf 3154239499)) (node (lf 130304007577765) (lf 1144040758115811430) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906414733) (lf 139654083887216) (lf 15906414733) (lf 15906414733)) (node (lf 57731273498665) (lf 8191093036038052151308) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117657945956486) (lf 3424599) (lf 7010591500505180471332) (lf 117657945956486)) (node (lf 3959857203) (lf 1035923578652573742) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 15906676909) (lf 7010510423617259749390) (lf 15906676909) (lf 15906676909))) (node (node (lf 6375858209) (lf 3506559) (lf 936849882932019256) (lf 6375858209)) (node (lf 1531963) (lf 1008908577555300406) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1130531060557086752) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007157) (lf 6789149498030877360148) (lf 2007157) (lf 2007157)))) (node (node (node (lf 598041) (lf 3227907) (lf 999881586957058070) (lf 598041)) (node (lf 3825541157) (lf 139646903238740) (lf 3825541157) (lf 3825541157)) (node (lf 1035937878814244998) (lf 1144037459110920276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709622460577) (lf 1044959921273897028) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3288604689) (lf 3375413) (lf 6789194540624220913696) (lf 3288604689)) (node (lf 91277957943850287122169870) (lf 8264925065921484406828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 1022431474018287628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128108608659625) (lf 5534689832924518449166) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14563877015) (lf 3375457) (lf 8191345250811324891172) (lf 14563877015)) (node (lf 93091568025198314593337380) (lf 131953073193006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1130525562327777302) (lf 119311441649815) (lf 119311441649815)) (node (lf 16040911023) (lf 972855590743670798) (lf 16040911023) (lf 16040911023))) (node (node (lf 6509830161) (lf 963865986829303854) (lf 8560262128882793775160) (lf 6509830161)) (node (lf 1423171021246464044) (lf 15033172022) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101305051) (lf 1022418281623388198) (lf 15101305051) (lf 15101305051)) (node (lf 8523800679) (lf 936830091722719252) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 286739) (lf 13872496542763149099064) (lf 8117261029244364079126) (lf 286739)) (node (lf 1351717) (lf 1144013269854748677) (lf 7969876249829001691198) (lf 1351717)) (node (lf 12819308705) (lf 1116994970223018042) (lf 12819308705) (lf 12819308705)) (node (lf 8523604059) (lf 1022438073504071728) (lf 8523604059) (lf 8523604059))) (node (node (lf 1812045835) (lf 3178773) (lf 8560280124589605617686) (lf 1812045835)) (node (lf 3959775267) (lf 1026943867054456839) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 126458199326806) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644037) (lf 1022439175968505948) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403094675) (lf 3244349) (lf 7674701306558673305632) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 119858310889516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 909355) (lf 8191029986742780477454) (lf 909355) (lf 909355))) (node (node (lf 120409073868947) (lf 3539307) (lf 8191291208715307974694) (lf 120409073868947)) (node (lf 34638441930775) (lf 1144013269855010868) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 1130524463084568602) (lf 66526963769429) (lf 66526963769429)) (node (lf 16174948529) (lf 5682272796012252938260) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 7158066364012550996100) (lf 1040507) (lf 738672806287671318) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 102263641767994) (lf 7969930297422576746566) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 117653516222542) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 1044959920468590648) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1206973497100812292) (lf 3244321) (lf 7010555466210603302938) (lf 1206973497100812292)) (node (lf 26941055082509) (lf 1080989263955099748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415693) (lf 136354475212896) (lf 14027415693) (lf 14027415693)) (node (lf 135805324288167) (lf 5903633720499123699724) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12147925139) (lf 3342663) (lf 8560262115688654241824) (lf 12147925139)) (node (lf 132503030849709) (lf 98967723868206) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 1130507970007253012) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056395) (lf 720654009731645454) (lf 2056395) (lf 2056395))) (node (node (lf 120957017735308) (lf 3424633) (lf 1044931877553012784) (lf 120957017735308)) (node (lf 11511025036863824265240) (lf 125356405981236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454570648) (lf 1130511269347491872) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007219) (lf 7305631310497920057364) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1368199) (lf 17114587327) (lf 7969786155846221561878) (lf 1368199)) (node (lf 127005338427555) (lf 1105998) (lf 8560289168072744091736) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 15435874382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179345) (lf 972881979761164350) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 783705509597364358) (lf 3457325) (lf 8191291202118238208026) (lf 783705509597364358)) (node (lf 1062946280693907620) (lf 1144046255204073479) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963874826322060) (lf 1022398488668962828) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 66528037642341) (lf 7010555458514021908492) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214797335) (lf 3227993) (lf 8191183121224739258404) (lf 2214797335)) (node (lf 12148170915) (lf 8043744282121173909550) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 137998776107030) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523751535) (lf 6789194530728616263694) (lf 8523751535) (lf 8523751535))) (node (node (lf 4228079631) (lf 1008900883457245228) (lf 7969849224932702535736) (lf 4228079631)) (node (lf 94905178124558541550665754) (lf 5637783606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1022418281489170468) (lf 121510733373595) (lf 121510733373595)) (node (lf 7852564565) (lf 792714902304587796) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1253511) (lf 3514795) (lf 8117423158830949711894) (lf 1253511)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 15301640276) (lf 1646665) (lf 1646665)) (node (lf 1859683) (lf 1022439174492110918) (lf 1859683) (lf 1859683))) (node (node (lf 10805715087) (lf 3408183) (lf 7969786161343779700768) (lf 10805715087)) (node (lf 105015240155307) (lf 8412526040109193527340) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434513) (lf 1130525561656688652) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905372803301) (lf 7010429358823966933006) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12416458905) (lf 3490145) (lf 7969786164642314584102) (lf 12416458905)) (node (lf 101716973740181) (lf 139649654702126) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 1022408385213284378) (lf 135804653068487) (lf 135804653068487)) (node (lf 13577312605488510992464) (lf 7969849201842958352398) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1319057) (lf 11678031918) (lf 936853181466918972) (lf 1319057)) (node (lf 34638576148527) (lf 15301640246) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1022425978204897318) (lf 1826911) (lf 1826911)) (node (lf 7986798647) (lf 7674701299961603538964) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1138821) (lf 136905775325369) (lf 6125039690877872898070) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 102263641554998) (lf 8191246185913173721150) (lf 88255274378863047984037892)) (node (lf 1564833) (lf 117660227125306) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 124806918275128) (lf 8523604047) (lf 8523604047))) (node (node (lf 9597722763) (lf 3293461) (lf 720660606801412122) (lf 9597722763)) (node (lf 12550774955) (lf 1080987063388209159) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 123159932829786) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229124) (lf 1130531064717836382) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12013723795) (lf 3547567) (lf 8560145022098342395936) (lf 12013723795)) (node (lf 26941189365801) (lf 9371954890327439704108) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586627) (lf 1130525561790906382) (lf 6107586627) (lf 6107586627)) (node (lf 109412288176133264657432618) (lf 6493947546356924235790) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805797005) (lf 3441009) (lf 8191345251910836518950) (lf 10805797005)) (node (lf 34638307581975) (lf 9371909858729212428340) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 1022407286104293408) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 958515) (lf 675621311992741908) (lf 958515) (lf 958515)))) (node (node (node (lf 565253) (lf 2056411) (lf 8191093041535610290198) (lf 565253)) (node (lf 8412526040113757855876) (lf 12482723845) (lf 8191327255104513048646) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 981902372551442510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 124807857881148) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155211) (lf 3195173) (lf 7010591495007622332442) (lf 1155211)) (node (lf 90671650296583557193433100) (lf 15301927012) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832771269) (lf 131956697071716) (lf 14832771269) (lf 14832771269)) (node (lf 9076870068535266394278) (lf 6051252709085342334988) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5838675991) (lf 3211601) (lf 8191102056431446442020) (lf 5838675991)) (node (lf 11879686313) (lf 981880382318624814) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610133) (lf 1130517865612050452) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941613) (lf 7969714093854136991758) (lf 1941613) (lf 1941613))) (node (node (lf 2214813711) (lf 3187075) (lf 8191210149419573297200) (lf 2214813711)) (node (lf 12416622761) (lf 126455917625396) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1130517866417356832) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 6493992585651732906004) (lf 2023603) (lf 2023603)))) (node (node (node (lf 204807) (lf 2089201) (lf 7674674279463350894614) (lf 204807)) (node (lf 1035923583082487942) (lf 123154362794068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 17046683726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025113761) (lf 1130525565012131902) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3457327) (lf 6789140497428692369440) (lf 1187857)) (node (lf 1062946280693858444) (lf 16643981319) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523139599) (lf 1022407284762116108) (lf 44535523139599) (lf 44535523139599)) (node (lf 66527500738601) (lf 855760899175579660) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3825410069) (lf 3359067) (lf 990882084149493796) (lf 3825410069)) (node (lf 837768498751226002) (lf 119858445107246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7449927759) (lf 7969786151448175050766) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375530511) (lf 1035922481355735084) (lf 7969876246530466807864) (lf 6375530511)) (node (lf 105015911276699) (lf 123151745450038) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 1022425978070679588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114357) (lf 7010591491709087449108) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1253509) (lf 3211529) (lf 8191237156723686408214) (lf 1253509)) (node (lf 15637749927) (lf 14362402902) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1117024657037197396) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 1130522267685158992) (lf 811043) (lf 811043))) (node (node (lf 11879456909) (lf 3211577) (lf 7010591498306157215776) (lf 11879456909)) (node (lf 131403519221927) (lf 11543167020) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632502259728) (lf 1022401787338113038) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9150666052579048063144) (lf 5682272792713718054926) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1269787) (lf 3424613) (lf 828753594928267302) (lf 1269787)) (node (lf 134702591025301) (lf 837768492375031860) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 124804905009178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312604388730732592) (lf 7674728318260832927758) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2617548835) (lf 1144009971924451374) (lf 972885277557686332) (lf 2617548835)) (node (lf 69823216705583) (lf 1144040757645852726) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338139) (lf 1022438072832983078) (lf 6510338139) (lf 6510338139)) (node (lf 16712130775) (lf 8191237155624174780436) (lf 16712130775) (lf 16712130775)))))) (node (node (node (node (node (lf 90119) (lf 2039929) (lf 5903651740395191353366) (lf 90119)) (node (lf 11208532131) (lf 1026919680147488820) (lf 999913472794427452) (lf 11208532131)) (node (lf 8523341871) (lf 17046683702) (lf 8523341871) (lf 8523341871)) (node (lf 6510338127) (lf 124806381404208) (lf 6510338127) (lf 6510338127))) (node (node (lf 1646737) (lf 3178765) (lf 8117504223624242528278) (lf 1646737)) (node (lf 15637815465) (lf 1080983766396960858) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 119861129461846) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 1044959922079203408) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3359035) (lf 936836688792485920) (lf 1543675923)) (node (lf 105015105904783) (lf 11543363628) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948553) (lf 792711606386950158) (lf 16174948553) (lf 16174948553)) (node (lf 909421) (lf 675618013457858574) (lf 909421) (lf 909421))) (node (node (lf 6107389979) (lf 3457383) (lf 855775192826740774) (lf 6107389979)) (node (lf 9002839869819446395028) (lf 9371783757939645825076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1130512368456482842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856721) (lf 7969930266636251168782) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597575) (lf 136905641238713) (lf 7231844335302459260950) (lf 1597575)) (node (lf 99517413499043) (lf 136348368306230) (lf 8117540274411494113342) (lf 99517413499043)) (node (lf 104465954111648) (lf 9371972912422530613306) (lf 104465954111648) (lf 104465954111648)) (node (lf 1144037465621479638) (lf 1022431476971077688) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 11476787339) (lf 3293463) (lf 8191075029336124031002) (lf 11476787339)) (node (lf 12550758563) (lf 15033491552) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 136354072559706) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3293509) (lf 8560181050895361425440) (lf 1220629)) (node (lf 62125695672361) (lf 131952938975276) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1022405086275698708) (lf 14698569923) (lf 14698569923)) (node (lf 1941675) (lf 7969687072256372719630) (lf 1941675) (lf 1941675))) (node (node (lf 10805747853) (lf 3391859) (lf 855780690384879664) (lf 10805747853)) (node (lf 1515577) (lf 8412724202890844700724) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 1022413883174158368) (lf 123709622509721) (lf 123709622509721)) (node (lf 811059) (lf 5903651739295679725588) (lf 811059) (lf 811059)))) (node (node (node (lf 1105927) (lf 14093884496544902398014) (lf 7674593214670058078230) (lf 1105927)) (node (lf 56628540203047) (lf 1144016568994218042) (lf 8191327260602071187536) (lf 56628540203047)) (node (lf 11953868501719538221060) (lf 1008926169741606990) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332287299617) (lf 138003473989692) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1171471) (lf 3211559) (lf 7231979445490303877146) (lf 1171471)) (node (lf 97318390292645) (lf 15436128358) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513037) (lf 9372063008604333998182) (lf 15906513037) (lf 15906513037)) (node (lf 62129454243941) (lf 8560009903114404757516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83573018345606) (lf 3424597) (lf 8191147092427720228900) (lf 83573018345606)) (node (lf 8855234388183685070992) (lf 9371783754641110941742) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974708232082422267924) (lf 1022401787874983958) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974509) (lf 738668408241160206) (lf 1974509) (lf 1974509))) (node (node (lf 6375612439) (lf 3408255) (lf 8191327243009885143088) (lf 6375612439)) (node (lf 16711622825) (lf 9372062981116543303732) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 1022439171941974048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1859763) (lf 8117306064141126238228) (lf 1859763) (lf 1859763)))) (node (node (node (lf 335889) (lf 139654621692128) (lf 855766396733718550) (lf 335889)) (node (lf 3825541159) (lf 1089620) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 1026943867054456916) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305041) (lf 1022438074846249028) (lf 15101305041) (lf 15101305041))) (node (node (lf 2214731789) (lf 3260721) (lf 6789149504627947126816) (lf 2214731789)) (node (lf 34637904994319) (lf 17046683655) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 1022421578413490188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 108807751488355205353373736) (lf 8191246158425383026700) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268893333) (lf 3539291) (lf 8191246171619522560036) (lf 10268893333)) (node (lf 33538930286613) (lf 9371972905825460846638) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 1022438071759241238) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194343) (lf 8191183109130111352846) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613441822734) (lf 1144008872278605868) (lf 8191291218610912624696) (lf 10551960982613441822734)) (node (lf 1126002723126591642) (lf 1117010363385823286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810525) (lf 1130525563267301412) (lf 1810525) (lf 1810525)) (node (lf 8121147495) (lf 8191183112428646236180) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 155659) (lf 13872496543863466164312) (lf 7010456384819777716246) (lf 155659)) (node (lf 12013854883) (lf 12080685108) (lf 999920069864292412) (lf 12013854883)) (node (lf 140200551866543) (lf 12482887738) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376087639) (lf 1022425978875985968) (lf 6376087639) (lf 6376087639))) (node (node (lf 7379454317793767374980) (lf 3293453) (lf 8191327228716233981974) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 14630838362) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 8486529212276024311894) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 1022439175700070488) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812127763) (lf 3506491) (lf 1044923081459990560) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 11543412780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 1022421578547707918) (lf 132506252353737) (lf 132506252353737)) (node (lf 909411) (lf 7674521152677973508110) (lf 909411) (lf 909411))) (node (node (lf 12550627467) (lf 3391851) (lf 8191210143922015158310) (lf 12550627467)) (node (lf 31339772796967) (lf 1035926877187506228) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 1022435873004388378) (lf 48934106603545) (lf 48934106603545)) (node (lf 16175145169) (lf 8191345238716696985614) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1335443) (lf 16711884985) (lf 8191075027137100775446) (lf 1335443)) (node (lf 125905692598437) (lf 1105974) (lf 8560289153779092930622) (lf 125905692598437)) (node (lf 5033746499) (lf 136351925076026) (lf 5033746499) (lf 5033746499)) (node (lf 139653010940118) (lf 1022438074040942648) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7010510430214329516058) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 1035953265466703879) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 126458870415456) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 8190993956846249820172) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 83418980840614172431630340) (lf 3227975) (lf 8560226086891635212320) (lf 83418980840614172431630340)) (node (lf 11216124826914795094032) (lf 810743594062610478) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369477) (lf 1022418280415428628) (lf 48933972369477) (lf 48933972369477)) (node (lf 1958059) (lf 6051252710184853962766) (lf 1958059) (lf 1958059))) (node (node (lf 87971266199692) (lf 3252619) (lf 972874282441343024) (lf 87971266199692)) (node (lf 66524279136281) (lf 8486529193584326639668) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930329) (lf 1022421579755667488) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056437) (lf 6789122476433113088020) (lf 2056437) (lf 2056437)))) (node (node (node (lf 581639) (lf 17114783935) (lf 792716001816215574) (lf 581639)) (node (lf 88859811120685952419553286) (lf 136348368306254) (lf 8560289163674697580624) (lf 88859811120685952419553286)) (node (lf 13490495683) (lf 15033172046) (lf 13490495683) (lf 13490495683)) (node (lf 12986944728738332016672) (lf 1022424880303865918) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5301985295) (lf 3326247) (lf 8191210137324945391642) (lf 5301985295)) (node (lf 130304007577741) (lf 1144040758250029158) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611341) (lf 139654620758136) (lf 15906611341) (lf 15906611341)) (node (lf 66528037642343) (lf 7010510422517748121612) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117657878806662) (lf 3473751) (lf 7674674287159932289060) (lf 117657878806662)) (node (lf 3959873587) (lf 1080959575597367342) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1022413882503069718) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941677) (lf 7305658328797149446158) (lf 1941677) (lf 1941677))) (node (node (lf 1812127759) (lf 3539327) (lf 972878680487854136) (lf 1812127759)) (node (lf 34638710399003) (lf 1026922976333217846) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022408385884373028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121131109) (lf 7010510426915794632724) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598057) (lf 3260675) (lf 7231979443291280621590) (lf 598057)) (node (lf 7046766629) (lf 139647037456468) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1035953265466703956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272225) (lf 1022431477910601798) (lf 15101272225) (lf 15101272225))) (node (node (lf 5436088337) (lf 3424565) (lf 792721499374354464) (lf 5436088337)) (node (lf 91277957943850287122137102) (lf 95669054717996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1022435872064864268) (lf 1712209) (lf 1712209)) (node (lf 136905372803303) (lf 5682263785514463297550) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805780629) (lf 3408225) (lf 6789194543922755797030) (lf 10805780629)) (node (lf 93091568025198314593337364) (lf 9372026949020989390894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 1044959918186889238) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114718383) (lf 999877188910546958) (lf 17114718383) (lf 17114718383))) (node (node (lf 1297089471455625232) (lf 1008901982968873006) (lf 8191345261806441168952) (lf 1297089471455625232)) (node (lf 173726931304500) (lf 1144037459110920246) (lf 173726931304500) (lf 173726931304500)) (node (lf 15101305051) (lf 124805710315558) (lf 15101305051) (lf 15101305051)) (node (lf 8523800663) (lf 972858889278554132) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 548883) (lf 16712130777) (lf 8191048005539336503318) (lf 548883)) (node (lf 55528357437477) (lf 1144013270325116980) (lf 8117450202418946539582) (lf 55528357437477)) (node (lf 1564857) (lf 12482936890) (lf 1564857) (lf 1564857)) (node (lf 69825364418639) (lf 999895880944042032) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 5033271307) (lf 3195157) (lf 8560289131788860375062) (lf 5033271307)) (node (lf 3959775243) (lf 1026943869403299936) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 131955757547606) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644005) (lf 1130525567025397852) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12013707411) (lf 3277117) (lf 7969849211738563002400) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 9371927868729675431980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1022435872199081998) (lf 5839167571) (lf 5839167571)) (node (lf 811083) (lf 8559964868217642598414) (lf 811083) (lf 811083))) (node (node (lf 120409073868939) (lf 3285391) (lf 8560226090190170095654) (lf 120409073868939)) (node (lf 65425170178103) (lf 8043744285419708792884) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526426865737) (lf 1022439171539320858) (lf 66526426865737) (lf 66526426865737)) (node (lf 8892402629997261095088) (lf 5903633724897170210836) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 106501) (lf 1007707) (lf 7010501420816051503126) (lf 106501)) (node (lf 8412490009117514285188) (lf 963872583899070522) (lf 8117504250012521594950) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 119852807913550) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051153) (lf 124807320944700) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1206988890464952324) (lf 3277089) (lf 7674638252865355120666) (lf 1206988890464952324)) (node (lf 33538393350157) (lf 15301640197) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832722117) (lf 139653010145376) (lf 14832722117) (lf 14832722117)) (node (lf 128108608413863) (lf 6051207673089068548108) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12147957909) (lf 3408207) (lf 8191345248612301635616) (lf 12147957909)) (node (lf 11879702697) (lf 9371756733043346669614) (lf 11879702697) (lf 11879702697)) (node (lf 51133264076869) (lf 1022424877485293588) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056363) (lf 7010483402019495477262) (lf 2056363) (lf 2056363))) (node (node (lf 120956615032972) (lf 3449251) (lf 7674701315354766327856) (lf 120956615032972)) (node (lf 94300641405253634983526424) (lf 9371972909123995729972) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1117012018962432152) (lf 1022425977802244128) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056439) (lf 7674566191972782178324) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1630343) (lf 9408965512754617893054) (lf 8191147084731138834454) (lf 1630343)) (node (lf 783718705347707014) (lf 139647037456462) (lf 8560289170271767347292) (lf 783718705347707014)) (node (lf 1630279) (lf 1144040757645852750) (lf 1630279) (lf 1630279)) (node (lf 15101321433) (lf 1022435875420307518) (lf 15101321433) (lf 15101321433))) (node (node (lf 79174434898054) (lf 3359023) (lf 8191327230915257237530) (lf 79174434898054)) (node (lf 8707655931444491223180) (lf 1144046255808168048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472298791052) (lf 1022399588180606988) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 62129454227529) (lf 7674638245168773726220) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3825410071) (lf 3277145) (lf 8560118002699601379364) (lf 3825410071)) (node (lf 12148170899) (lf 117659421818926) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 855766399216762902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211023) (lf 792711603769704462) (lf 7584211023) (lf 7584211023))) (node (node (lf 6375563279) (lf 1008900883591462956) (lf 8117423177522647384120) (lf 6375563279)) (node (lf 94905178124558541550600218) (lf 117653516173366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 124805576097828) (lf 122610245066955) (lf 122610245066955)) (node (lf 7852564533) (lf 7010555462912068419604) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1384583) (lf 3547567) (lf 8191210135125922136086) (lf 1384583)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1080990361923141716) (lf 4899528773) (lf 4899528773)) (node (lf 827491) (lf 1130525565549002822) (lf 827491) (lf 827491))) (node (node (lf 11879456911) (lf 3424567) (lf 8117360113933724549152) (lf 11879456911)) (node (lf 97318524510351) (lf 8486313016404165951532) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 1044959917515800588) (lf 62128917192777) (lf 62128917192777)) (node (lf 136904835899593) (lf 7674512145478718750734) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14563942553) (lf 3514795) (lf 8117360117232259432486) (lf 14563942553)) (node (lf 99517816152213) (lf 1116991671687888948) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1022413882771505178) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312605488510992432) (lf 8117423154432903200782) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15100813457) (lf 11677319175) (lf 972881979022753852) (lf 15100813457)) (node (lf 4228341815) (lf 1144039658134208566) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034775) (lf 1022431475763118118) (lf 53332690034775) (lf 53332690034775)) (node (lf 7986667575) (lf 7969849205141493235732) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204357) (lf 16712114409) (lf 6493974572352735019030) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 9060384822) (lf 7969930293024530235454) (lf 88255274414891845003001860)) (node (lf 12416589985) (lf 119859250413626) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 1022421581366280248) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 10403029131) (lf 3326229) (lf 7010483408616565243930) (lf 10403029131)) (node (lf 11611234443) (lf 1117015861816655968) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9371954915616207143002) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229092) (lf 5534662810227242549260) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14161207443) (lf 3178821) (lf 7674728328156437577760) (lf 14161207443)) (node (lf 26941189365777) (lf 125355869110316) (lf 26941189365777) (lf 26941189365777)) (node (lf 6107586579) (lf 1044959917650018318) (lf 6107586579) (lf 6107586579)) (node (lf 1958125) (lf 6789095451536813932558) (lf 1958125) (lf 1958125))) (node (node (lf 14832378011) (lf 3457393) (lf 828759092486406192) (lf 14832378011)) (node (lf 93696104730989123407855654) (lf 8265123228703135580212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048106303450790821912) (lf 1130493677161185312) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 974947) (lf 7010438369321756573716) (lf 974947) (lf 974947)))) (node (node (node (lf 1155205) (lf 2056379) (lf 6494001593950499291158) (lf 1155205)) (node (lf 1368103) (lf 12483338298) (lf 8560262136579375169606) (lf 1368103)) (node (lf 1613893) (lf 1008923970718318670) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 124808529051708) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11610988683) (lf 3227941) (lf 8191183115727181119514) (lf 11610988683)) (node (lf 90673421238059478307651620) (lf 1080990363332509798) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906513093) (lf 136354743648356) (lf 15906513093) (lf 15906513093)) (node (lf 8781695141208057757862) (lf 6493974566855176880140) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3691175955) (lf 3244369) (lf 8560036937906308562980) (lf 3691175955)) (node (lf 11879686289) (lf 1116988373153005614) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 1022435872601735188) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194661) (lf 8117288046444081840142) (lf 7584194661) (lf 7584194661))) (node (node (lf 4228128795) (lf 3219847) (lf 8191246178216592326704) (lf 4228128795)) (node (lf 12416622745) (lf 9371981916323250487348) (lf 12416622745) (lf 12416622745)) (node (lf 52233044189211) (lf 972865487086747680) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056419) (lf 738671706776043540) (lf 2056419) (lf 2056419)))) (node (node (node (lf 335879) (lf 2089185) (lf 7969822184643240591382) (lf 335879)) (node (lf 1035923583015338118) (lf 126452897726548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 981902372551442516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321377) (lf 1044959920871243838) (lf 15101321377) (lf 15101321377))) (node (node (lf 1140973581) (lf 3506479) (lf 738678303845810208) (lf 1140973581)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 1022408384273760268) (lf 52232238784583) (lf 52232238784583)) (node (lf 66528037642313) (lf 972854491232043020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5972893717) (lf 3391835) (lf 999889283538452516) (lf 5972893717)) (node (lf 1482805) (lf 9371927869829187059758) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 1022431474689376278) (lf 122610110882003) (lf 122610110882003)) (node (lf 7449927727) (lf 8117360104038119899150) (lf 7449927727) (lf 7449927727))) (node (node (lf 6375858199) (lf 1080958476085460999) (lf 8117450199120411656248) (lf 6375858199)) (node (lf 105015911211163) (lf 126450682986550) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1022431475628900388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 7231952420594004721684) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1384581) (lf 3227913) (lf 7969885235038023893014) (lf 1384581)) (node (lf 11879653541) (lf 1144031962022789206) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 16107044948) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 1022438075651555408) (lf 1876195) (lf 1876195))) (node (node (lf 14026940557) (lf 3227961) (lf 7674674284960909033504) (lf 14026940557)) (node (lf 105015240155279) (lf 837764093925867564) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540187664) (lf 1022405085873045518) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8855486620552901755048) (lf 5903633721598635327502) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3959644179) (lf 3457381) (lf 7674674288259443916838) (lf 3959644179)) (node (lf 134702322458773) (lf 7896044232040197341236) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 137999044542490) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192074449) (lf 8191237152325639897102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2885984291) (lf 98965106638900) (lf 990899676335603772) (lf 2885984291)) (node (lf 8523341883) (lf 16107044918) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001999) (lf 1130525563401519142) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783975) (lf 8191291198819703324692) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155655) (lf 66528440295481) (lf 6493947550754970746902) (lf 155655)) (node (lf 11476967587) (lf 1035926877187244039) (lf 990910671452045372) (lf 11476967587)) (node (lf 12819325103) (lf 102260219166778) (lf 12819325103) (lf 12819325103)) (node (lf 8523620447) (lf 96765278126128) (lf 8523620447) (lf 8523620447))) (node (node (lf 1384601) (lf 3195149) (lf 8191291199919214952470) (lf 1384601)) (node (lf 15637881001) (lf 14630469637) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 9371927891819419615318) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 990910671921840216) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812111379) (lf 3391803) (lf 972865486348320800) (lf 1812111379)) (node (lf 105015105872015) (lf 963864884029325356) (lf 105015105872015) (lf 105015105872015)) (node (lf 16175079633) (lf 1022413881966198798) (lf 16175079633) (lf 16175079633)) (node (lf 893027) (lf 7010438366023221690382) (lf 893027) (lf 893027))) (node (node (lf 50031738707979) (lf 3506535) (lf 999890383050080294) (lf 50031738707979)) (node (lf 1098977826827436180) (lf 12080234548) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 1022431474957811738) (lf 1777753) (lf 1777753)) (node (lf 16175177937) (lf 8117504219226196017166) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1204363) (lf 136905641107641) (lf 7674566193072293806102) (lf 1204363)) (node (lf 125905692565667) (lf 442373) (lf 8191327250706466537534) (lf 125905692565667)) (node (lf 1597507) (lf 126456320278586) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 1130517868027969592) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 13624270987) (lf 3326231) (lf 8560009910810986151962) (lf 13624270987)) (node (lf 12550758539) (lf 1144037459580928096) (lf 12550758539) (lf 12550758539)) (node (lf 1794251) (lf 139652607492186) (lf 1794251) (lf 1794251)) (node (lf 57731273252903) (lf 639588116927201292) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801155093) (lf 3342661) (lf 7969930276531855818784) (lf 46732801155093)) (node (lf 62125695672337) (lf 136350985551916) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1022407285298987028) (lf 14698569875) (lf 14698569875)) (node (lf 1958115) (lf 8117261024846317568014) (lf 1958115) (lf 1958115))) (node (node (lf 14832378005) (lf 3424627) (lf 882802288551755824) (lf 14832378005)) (node (lf 31339772813353) (lf 8486511179185817124916) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043081) (lf 828750299010629664) (lf 136903762043081) (lf 136903762043081)) (node (lf 679987) (lf 8191048004439824875540) (lf 679987) (lf 679987)))) (node (node (node (lf 122887) (lf 14093884496544365527102) (lf 8117315072439892623382) (lf 122887)) (node (lf 88858040197222780681601030) (lf 117656804573262) (lf 8560262142076933308496) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 1117012562409111630) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738600517712) (lf 124809468690492) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3154255887) (lf 3227943) (lf 7674701303260138422298) (lf 3154255887)) (node (lf 95119232770189) (lf 15435874311) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611397) (lf 139653412798566) (lf 15906611397) (lf 15906611397)) (node (lf 66527500755045) (lf 6789140486433576091660) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 963853893275631750) (lf 3359063) (lf 8560081973902582349860) (lf 963853893275631750)) (node (lf 1466419) (lf 1008901980485697582) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 1022405086409916438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177901) (lf 7010501416418004992014) (lf 16175177901) (lf 16175177901))) (node (node (lf 4228128783) (lf 3441023) (lf 8191345257408394657840) (lf 4228128783)) (node (lf 16711622809) (lf 139650057355316) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 1130525562998865952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1728691) (lf 8191093040436098662420) (lf 1728691) (lf 1728691)))) (node (node (node (lf 598033) (lf 3162371) (lf 936831191234347030) (lf 598033)) (node (lf 7046766631) (lf 688135) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 1035951066443415636) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101304993) (lf 1022439174357893188) (lf 15101304993) (lf 15101304993))) (node (node (lf 3288473613) (lf 3309873) (lf 7010510433512864399392) (lf 3288473613)) (node (lf 34637770711055) (lf 17046757502) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1022424876948422668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789404901) (lf 8191327223218675843084) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805780631) (lf 3195229) (lf 7969930278730879074340) (lf 10805780631)) (node (lf 31339638464533) (lf 126455514972206) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1130524462816133142) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194287) (lf 855761998687207438) (lf 16175194287) (lf 16175194287))) (node (node (lf 1318945) (lf 1144008872412823596) (lf 8117540271112959230008) (lf 1318945)) (node (lf 9224227823600260169882) (lf 14362001462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 1044959919126413348) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147479) (lf 855765297222090772) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 286731) (lf 13872496543863466164280) (lf 7674539171474529533974) (lf 286731)) (node (lf 12013887651) (lf 12080021511) (lf 1044957166320730172) (lf 12013887651)) (node (lf 139650796044462) (lf 963872580610719802) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451407) (lf 1022431476434206768) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1138699) (lf 3326221) (lf 8560262110191096102934) (lf 1138699)) (node (lf 3959791659) (lf 1144034161046044762) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 125358687682646) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 1130525566756962392) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3422773267) (lf 3522875) (lf 7231979448788838760480) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 9150548925446248644652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 1022424877082640398) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007727) (lf 7969669057857863204878) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 3441003) (lf 8191246172719034187814) (lf 14698111115)) (node (lf 31339772796951) (lf 1116991671688134708) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 1130522264061280282) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175145137) (lf 8560280120191559106574) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1597587) (lf 136904835801273) (lf 8560009908611962896406) (lf 1597587)) (node (lf 125906229469349) (lf 139646903238710) (lf 8191327254005001420868) (lf 125906229469349)) (node (lf 13356277955) (lf 9372062984415078187066) (lf 13356277955) (lf 13356277955)) (node (lf 139652943790294) (lf 1022439173552586808) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 1155085) (lf 3522847) (lf 8191102050933888303130) (lf 1155085)) (node (lf 24741897609229) (lf 1035953267681312868) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 9371981940512506298464) (lf 14027415749) (lf 14027415749)) (node (lf 131407277777095) (lf 6051198665889813790732) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10182981059645284720644) (lf 3260743) (lf 8117540257918819696672) (lf 10182981059645284720644)) (node (lf 11216124826914660876304) (lf 6862999539014284247086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 124804502355988) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859787) (lf 6493974567954688507918) (lf 1859787) (lf 1859787))) (node (node (lf 990879889287708812) (lf 3375481) (lf 990888681219260464) (lf 990879889287708812)) (node (lf 66524279119913) (lf 8855464075059188760628) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454570696) (lf 1130507970812559392) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007267) (lf 720657308266528788) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1171591) (lf 17114718431) (lf 7010555464011580047382) (lf 1171591)) (node (lf 96218610196643) (lf 1089614) (lf 8191345279398627213400) (lf 96218610196643)) (node (lf 15369543875) (lf 1144037459110920270) (lf 15369543875) (lf 15369543875)) (node (lf 123710025212121) (lf 1022431477373730878) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 81605370723237347941498886) (lf 3375405) (lf 8560145018799807512602) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 16107217008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298791108) (lf 124807724097604) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 62129454243913) (lf 8191102043237306908684) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1253401) (lf 3490135) (lf 7969822192339821985828) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 11677581358) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232775720983) (lf 1022418280549646358) (lf 52232775720983) (lf 52232775720983)) (node (lf 1957999) (lf 8117315068041846112270) (lf 1957999) (lf 1957999))) (node (node (lf 4228079639) (lf 1105925) (lf 990893079265771576) (lf 4228079639)) (node (lf 33539064487979) (lf 12482723894) (lf 33539064487979) (lf 33539064487979)) (node (lf 122610379350227) (lf 792723701014855716) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121131093) (lf 8191102047635353419796) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 79791760605869320014184452) (lf 3293443) (lf 7674701301061115166742) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 1008923973335646294) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575462789254) (lf 1080989262411497556) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15101206689) (lf 1022435875957178438) (lf 15101206689) (lf 15101206689))) (node (node (lf 5436219409) (lf 3473717) (lf 7010555469509138186272) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 7896017206044386557996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 1022438071088152588) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506789404841) (lf 5903624714399380570126) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12416393365) (lf 3440993) (lf 792724797909237798) (lf 12416393365)) (node (lf 93091568025196665124454420) (lf 136351119769646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 1022405086678351898) (lf 122609976631447) (lf 122609976631447)) (node (lf 1974385) (lf 7231979438893234110478) (lf 1974385) (lf 1974385))) (node (node (lf 1319065) (lf 1008901983103090734) (lf 8560289150480558047288) (lf 1319065)) (node (lf 173726931255340) (lf 1035953265466703926) (lf 173726931255340) (lf 173726931255340)) (node (lf 1810651) (lf 1022421580158320678) (lf 1810651) (lf 1810651)) (node (lf 8523800631) (lf 990873288056471572) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 548899) (lf 16712130745) (lf 8559982887014198624278) (lf 548899)) (node (lf 55528894341157) (lf 1144013269854748679) (lf 8191237178713918963774) (lf 55528894341157)) (node (lf 12819243169) (lf 8043744288718243676218) (lf 12819243169) (lf 12819243169)) (node (lf 6376054863) (lf 1130525564072607792) (lf 6376054863) (lf 6376054863))) (node (node (lf 1812062219) (lf 3227925) (lf 6493974574551758274586) (lf 1812062219)) (node (lf 11745468587) (lf 1035951066443415559) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 136353804124246) (lf 14564335817) (lf 14564335817)) (node (lf 128108474179749) (lf 1044959922884509788) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161191059) (lf 3309885) (lf 8117423164328507850784) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 8486511174787770613804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 1022438071222370318) (lf 6107603027) (lf 6107603027)) (node (lf 811051) (lf 5903651735997144842254) (lf 811051) (lf 811051))) (node (node (lf 981886983751221386) (lf 3375473) (lf 8117540261217354580006) (lf 981886983751221386)) (node (lf 31339772698647) (lf 8265105214304626065460) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865689) (lf 1130525562596212762) (lf 66526426865689) (lf 66526426865689)) (node (lf 958563) (lf 6124994653782087483412) (lf 958563) (lf 958563)))) (node (node (node (lf 172037) (lf 1007675) (lf 7674584207470803320854) (lf 172037)) (node (lf 8412526037914533249156) (lf 1080966174210916410) (lf 8191291226307494019142) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 136347495596110) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051105) (lf 138001460478012) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 9731940491) (lf 3457315) (lf 7969786158045244817434) (lf 9731940491)) (node (lf 33538124849165) (lf 15301910628) (lf 33538124849165) (lf 33538124849165)) (node (lf 13624713357) (lf 9150621013826612281444) (lf 13624713357) (lf 13624713357)) (node (lf 131407143297191) (lf 7010438364923710062604) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 810731505810817156) (lf 3457359) (lf 8560280130087163756576) (lf 810731505810817156)) (node (lf 11879702673) (lf 837765192095285294) (lf 11879702673) (lf 11879702673)) (node (lf 51133264076821) (lf 1022425976996937748) (lf 51133264076821) (lf 51133264076821)) (node (lf 1663147) (lf 7231844330904412749838) (lf 1663147) (lf 1663147))) (node (node (lf 120957017686156) (lf 3473785) (lf 7969849220534656024624) (lf 120957017686156)) (node (lf 11511308765289750265880) (lf 8855473082258443518004) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 1130512368859136032) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023651) (lf 7969714097152671875092) (lf 2023651) (lf 2023651)))) (node (node (node (lf 57349) (lf 17114800369) (lf 828744798835245078) (lf 57349)) (node (lf 8486285992611741450374) (lf 117656804573268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151012419) (lf 16107044942) (lf 56630151012419) (lf 56630151012419)) (node (lf 123710025179297) (lf 999903577525436478) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95667176464518) (lf 3408175) (lf 8560289133987883630618) (lf 95667176464518)) (node (lf 1062946280693907596) (lf 16643981317) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062970471896088716) (lf 1022401787203895308) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129454227497) (lf 8191147079233580695564) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5972893719) (lf 3293529) (lf 855774093315112996) (lf 5972893719)) (node (lf 12550824099) (lf 9371909855430677545006) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1022421579084578838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584210991) (lf 7010555459613533536270) (lf 7584210991) (lf 7584210991))) (node (node (lf 6375858203) (lf 1026915279751708679) (lf 8191210153817619808312) (lf 6375858203)) (node (lf 94905178115550791936065562) (lf 119852807864374) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 1022421580024102948) (lf 122610245066907) (lf 122610245066907)) (node (lf 7852433461) (lf 7969786154746709934100) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1646727) (lf 3383707) (lf 8560145016600784257046) (lf 1646727)) (node (lf 11879653543) (lf 1117010364392734806) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1117019159478976596) (lf 5436416071) (lf 5436416071)) (node (lf 843875) (lf 1044959921408114758) (lf 843875) (lf 843875))) (node (node (lf 14026940559) (lf 3473719) (lf 8191147090228696973344) (lf 14026940559)) (node (lf 105015240155303) (lf 98967589650476) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192721) (lf 1022398488803180558) (lf 62128917192721) (lf 62128917192721)) (node (lf 136904835899561) (lf 8117234003248553295886) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14564139161) (lf 3375461) (lf 8191147093527231856678) (lf 14564139161)) (node (lf 101716973625493) (lf 12080037940) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 1022418280818081818) (lf 135804653068439) (lf 135804653068439)) (node (lf 13577312605488510795824) (lf 8191210130727875624974) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1843361) (lf 11678048302) (lf 999903577189630012) (lf 1843361)) (node (lf 69823216705591) (lf 1117019159478976566) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 1022435873809694758) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114800375) (lf 8117423157731438084116) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1335429) (lf 16712114393) (lf 6789122477532624715798) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 117656804573238) (lf 8117504245614475083838) (lf 88255274414894044227608580)) (node (lf 1515697) (lf 123157785346106) (lf 1515697) (lf 1515697)) (node (lf 140202833862875) (lf 1130507972423172152) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 11476770955) (lf 3162391) (lf 7674566195271317061658) (lf 11476770955)) (node (lf 11745452195) (lf 15033171973) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 125358956118106) (lf 6107553867) (lf 6107553867)) (node (lf 8707908163813707907236) (lf 5682236762817187397644) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 12013756563) (lf 3195205) (lf 8191237162221244547104) (lf 12013756563)) (node (lf 62125695688749) (lf 8855473077860397006892) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 1022399588717477908) (lf 14698602707) (lf 14698602707)) (node (lf 1941731) (lf 693632411967373326) (lf 1941731) (lf 1941731))) (node (node (lf 10403094669) (lf 3482023) (lf 7010591507102250238000) (lf 10403094669)) (node (lf 93696104730989123407855638) (lf 9150566944242804670516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 747685505717813280) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974931) (lf 7674521155976508391444) (lf 974931) (lf 974931)))) (node (node (node (lf 1220741) (lf 2089087) (lf 747680005542428694) (lf 1220741)) (node (lf 30239724216359) (lf 12482723847) (lf 8191345269503022563398) (lf 30239724216359)) (node (lf 55530236715075) (lf 1117010363385823310) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332555800657) (lf 138002668585020) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11611021453) (lf 3260709) (lf 855768595756974106) (lf 11611021453)) (node (lf 90673421184014633310388236) (lf 1080990363466727526) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027366541) (lf 139653278580836) (lf 14027366541) (lf 14027366541)) (node (lf 9076843046387410583718) (lf 7010483400919983849484) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5838921751) (lf 3342673) (lf 6789194542823244169252) (lf 5838921751)) (node (lf 16174686381) (lf 11677384750) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632900) (lf 1022438071625023508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194605) (lf 8191075022739054264334) (lf 7584194605) (lf 7584194605))) (node (node (lf 6375612443) (lf 3416479) (lf 7969930285327948841008) (lf 6375612443)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 1022435873407041568) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056403) (lf 7010501419716539875348) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598023) (lf 2040049) (lf 8117396137233185439766) (lf 598023)) (node (lf 1384489) (lf 131950455947348) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1026938369496236116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 1022425980218163268) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2214731791) (lf 3522863) (lf 7010501426313609642016) (lf 2214731791)) (node (lf 26941189349391) (lf 1144050653720461432) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 1022413881831981068) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528037642281) (lf 999876089398919180) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3825475609) (lf 3440987) (lf 7231979450987862016036) (lf 3825475609)) (node (lf 33538661834773) (lf 123156980039726) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748167) (lf 1130517865746268182) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735119) (lf 8191147080333092323342) (lf 8523735119) (lf 8523735119))) (node (node (lf 6375858191) (lf 11543085061) (lf 7674737348549831868472) (lf 6375858191)) (node (lf 1126004372998078634) (lf 136347495596086) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 1022435873675477028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136355885383860) (lf 7674674278363839266836) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 1646725) (lf 3260681) (lf 8117459187627968741398) (lf 1646725)) (node (lf 12416524453) (lf 1144031962157006934) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 16643981396) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 1130524466708447312) (lf 1892579) (lf 1892579))) (node (node (lf 14027071633) (lf 3277113) (lf 7969822190140798730272) (lf 14027071633)) (node (lf 131404458762415) (lf 102266124582956) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473473078771728) (lf 1022407284896333838) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9150634525732254580904) (lf 6124994650483552600078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6107127827) (lf 3359079) (lf 8117396146029278461990) (lf 6107127827)) (node (lf 828761849185206420) (lf 8412553066105004310580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 1022421579353014298) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194321) (lf 7674737325460087685134) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422855203) (lf 98961684070407) (lf 999906875724562492) (lf 3422855203)) (node (lf 4228309039) (lf 1144046255204073526) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701911) (lf 1044959919260631078) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783959) (lf 8191327227616722354196) (lf 17114783959) (lf 17114783959)))))) (node (node (node (node (node (lf 286727) (lf 66528305946681) (lf 6789095455934860443670) (lf 286727)) (node (lf 12013838499) (lf 1035926879402246196) (lf 999917870841004092) (lf 12013838499)) (node (lf 17114325179) (lf 963872580610670650) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 138000520937520) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1646745) (lf 3244301) (lf 8560226081394077073430) (lf 1646745)) (node (lf 8560118009301034123428) (lf 14630821978) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 123159664394326) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 1022438076188426328) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3422724115) (lf 3440955) (lf 990879885126238240) (lf 3422724115)) (node (lf 131403384938639) (lf 1008900880974118956) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 1022418280012775438) (lf 15101206673) (lf 15101206673)) (node (lf 893003) (lf 7231799294908138962958) (lf 893003) (lf 893003))) (node (node (lf 12550627475) (lf 3309929) (lf 7674701309857208188966) (lf 12550627475)) (node (lf 1098979476296204436) (lf 1008905279020630068) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 1130517866014703642) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175177905) (lf 8191291195521168441358) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1335435) (lf 16712016089) (lf 7969714098252183502870) (lf 1335435)) (node (lf 125906229436579) (lf 1089590) (lf 8560262132181328658494) (lf 125906229436579)) (node (lf 4765294659) (lf 131953878499386) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479638) (lf 972878681226281016) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 11476885643) (lf 3408159) (lf 8191093043734633545754) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 1144037459715145824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663115) (lf 125359358771296) (lf 1663115) (lf 1663115)) (node (lf 108203214782563847118798918) (lf 7010402336126691033100) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182836929063844724740) (lf 3162439) (lf 8117504229121800667168) (lf 10182836929063844724740)) (node (lf 11215841098488869093392) (lf 9372062976718496792620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 1022408384810631188) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056431) (lf 8191048001141289992206) (lf 2056431) (lf 2056431))) (node (node (lf 14832377997) (lf 3473779) (lf 891809487940714544) (lf 14832377997)) (node (lf 66524279136309) (lf 123157382692916) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043033) (lf 1022418281220735008) (lf 136903762043033) (lf 136903762043033)) (node (lf 111830139851395718072385586) (lf 6051252713483388846100) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 188423) (lf 115457101795695841518534718) (lf 8191102048734865047574) (lf 188423)) (node (lf 88859811084653856798556166) (lf 119855827861582) (lf 8191345275000580702288) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 14630469710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517664) (lf 138003608223804) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 5301739535) (lf 3260711) (lf 7969849208440028119066) (lf 5301739535)) (node (lf 97318390243469) (lf 15436144742) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832672909) (lf 136355548954736) (lf 14832672909) (lf 14832672909)) (node (lf 57731273498697) (lf 7010501415318493364236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 963853893275631750) (lf 3408215) (lf 828752495416639524) (lf 963853893275631750)) (node (lf 3691421747) (lf 1026916379263615022) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 1022407285433204758) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941733) (lf 8191093037137563779086) (lf 1941733) (lf 1941733))) (node (node (lf 6375612431) (lf 3473791) (lf 855785088431390776) (lf 6375612431)) (node (lf 1116994424494424216) (lf 102259816349750) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357895706) (lf 1044959918857977888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9224480056518695862450) (lf 6494001592850987663380) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 335897) (lf 3195139) (lf 972859988790181910) (lf 335897)) (node (lf 3288670245) (lf 1106004) (lf 3288670245) (lf 3288670245)) (node (lf 963880284776317062) (lf 15033172052) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101272273) (lf 1130525565414785092) (lf 15101272273) (lf 15101272273))) (node (node (lf 5435957261) (lf 3277107) (lf 8191102054232423186464) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 783720896786710572) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929432590) (lf 1022425976460066828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835916005) (lf 8191345237617185357836) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416393367) (lf 3318163) (lf 8191327236412815376420) (lf 12416393367)) (node (lf 33538661720085) (lf 9371981913024715604014) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1022439171270885398) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114718439) (lf 936826793187835918) (lf 17114718439) (lf 17114718439))) (node (node (lf 6509830169) (lf 95666571755566) (lf 8191327247407931654200) (lf 6509830169)) (node (lf 33539064504365) (lf 14630469686) (lf 33539064504365) (lf 33539064504365)) (node (lf 191321466445914) (lf 1022413883576811558) (lf 191321466445914) (lf 191321466445914)) (node (lf 8121147447) (lf 882786895388966932) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 548875) (lf 13872496543863466033208) (lf 7969687076654419230742) (lf 548875)) (node (lf 8338730055520019054755) (lf 12080701492) (lf 7674728344649111994430) (lf 8338730055520019054755)) (node (lf 12819308721) (lf 1008908577555513402) (lf 12819308721) (lf 12819308721)) (node (lf 6376087631) (lf 1022435874480783408) (lf 6376087631) (lf 6376087631))) (node (node (lf 1006739467) (lf 3244303) (lf 8191345243114743496726) (lf 1006739467)) (node (lf 3959808043) (lf 1144034161180262490) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 9150621006130030886998) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132901) (lf 1044959922616074328) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10134659219) (lf 3195197) (lf 7305766425083811184672) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 117659287601196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080987069898621072) (lf 1022425976594284558) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 909387) (lf 8117243010447808053262) (lf 909387) (lf 909387))) (node (node (lf 14698373275) (lf 3457387) (lf 7969930279830390702118) (lf 14698373275)) (node (lf 34638441930791) (lf 12080283700) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 1022438072027676698) (lf 53332287332425) (lf 53332287332425)) (node (lf 132506789224625) (lf 8560289127390813863950) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597603) (lf 9187586568371679461560) (lf 6789140491931134230550) (lf 1597603)) (node (lf 125906229502117) (lf 139647037456438) (lf 8191345268403510935620) (lf 125906229502117)) (node (lf 13624713411) (lf 139650460008506) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130525564609478712) (lf 1843297) (lf 1843297))) (node (node (lf 9887652990688889487364) (lf 3211553) (lf 792718200839471130) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 1080989262411497477) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832771275) (lf 131956428636256) (lf 14832771275) (lf 14832771275)) (node (lf 135805324288199) (lf 8191020978444014092300) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10268876947) (lf 3293511) (lf 8191327234213792120864) (lf 10268876947)) (node (lf 11879702701) (lf 8486313017503677579310) (lf 11879702701) (lf 11879702701)) (node (lf 51132995625029) (lf 1022421578950361108) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859755) (lf 6789122473134578204686) (lf 1859755) (lf 1859755))) (node (node (lf 120957017735316) (lf 3408249) (lf 999895880608219184) (lf 120957017735316)) (node (lf 66524279119897) (lf 9150611980239078457396) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008925627905540248) (lf 1022424878290599968) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007251) (lf 7010483405318030360596) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1237127) (lf 17114718399) (lf 7674638250666331865110) (lf 1237127)) (node (lf 127005338443943) (lf 638983) (lf 8560280160873489334360) (lf 127005338443943)) (node (lf 15369576645) (lf 15301640270) (lf 15369576645) (lf 15369576645)) (node (lf 15101321437) (lf 1130517868430622782) (lf 15101321437) (lf 15101321437))) (node (node (lf 96216999387275) (lf 3440941) (lf 7969930273233320935450) (lf 96216999387275)) (node (lf 792728653582860428) (lf 16107233392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280788394124) (lf 1022395190134030348) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 62129454243881) (lf 792710504258076684) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1677910037) (lf 3211609) (lf 8117396144929766834212) (lf 1677910037)) (node (lf 12550840499) (lf 11677630510) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 124804636573718) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211047) (lf 8191102044336818536462) (lf 7584211047) (lf 7584211047))) (node (node (lf 6375563287) (lf 810742494416699399) (lf 7674701319752812838968) (lf 6375563287)) (node (lf 94905178124558541550665770) (lf 1144016568389681206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350171) (lf 1022413883442593828) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121131061) (lf 6789194534027151147028) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1187975) (lf 3416479) (lf 7969849206241004863510) (lf 1187975)) (node (lf 7046832169) (lf 1026938371845161046) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575395639430) (lf 1117018059967332436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8302034753247350751392) (lf 1022438074980466758) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9731956877) (lf 3359031) (lf 7674638256163890004000) (lf 9731956877)) (node (lf 97318524510375) (lf 8043591158634331406380) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192783) (lf 1022439170599796748) (lf 62128917192783) (lf 62128917192783)) (node (lf 136904835915945) (lf 666610814203101198) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14563877013) (lf 3473761) (lf 7674638259462424887334) (lf 14563877013)) (node (lf 101716973740197) (lf 9372062977818008420398) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1022407285701640218) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129454063665) (lf 7674701296663068655630) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15100813465) (lf 11677319173) (lf 891817184522125372) (lf 15100813465)) (node (lf 1564735) (lf 1117018059967332406) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1022424878693253158) (lf 1843421) (lf 1843421)) (node (lf 7986798679) (lf 7231979442191768993812) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775456473) (lf 6051252714582900473878) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1144013270459334708) (lf 8117459209618201296958) (lf 88253503491431971867082756)) (node (lf 1564849) (lf 9150548933142830039098) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 1044959919931719728) (lf 8523604055) (lf 8523604055))) (node (node (lf 5033385995) (lf 3277077) (lf 6789122479731647971354) (lf 5033385995)) (node (lf 11611234467) (lf 1035951068658057312) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 139652339056726) (lf 15638077641) (lf 15638077641)) (node (lf 134705543946405) (lf 1044959923018727518) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403111059) (lf 3350935) (lf 8191210140623480274976) (lf 10403111059)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1022439170734014478) (lf 6107619411) (lf 6107619411)) (node (lf 614443) (lf 6125012664882062114830) (lf 614443) (lf 614443))) (node (node (lf 10805797013) (lf 3408241) (lf 8191327237512327004198) (lf 10805797013)) (node (lf 65424767508503) (lf 117659824472116) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769417) (lf 1044959918455324698) (lf 66526963769417) (lf 66526963769417)) (node (lf 958547) (lf 6789077440436839301140) (lf 958547) (lf 958547)))) (node (node (node (lf 303109) (lf 2089211) (lf 7969732112650693017622) (lf 303109)) (node (lf 8412526040113556504708) (lf 1116994971095728186) (lf 8560226107782356140102) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 688206) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 124807723647036) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11610988683) (lf 3178789) (lf 8191147086930162090010) (lf 11610988683)) (node (lf 59926403915789) (lf 15301640199) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832722061) (lf 126459138850916) (lf 14832722061) (lf 14832722061)) (node (lf 9076870068535266394310) (lf 8191029985643268849676) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1237015) (lf 3490127) (lf 8560289137286418513952) (lf 1237015)) (node (lf 16174686383) (lf 95662746550318) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 1022431474555158548) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224444023323630321834) (lf 7674566188674247294990) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214813719) (lf 3506553) (lf 8117423173124600873008) (lf 2214813719)) (node (lf 11511308765289616048152) (lf 9150620987438333214772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454455960) (lf 1022431475360464928) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023635) (lf 8191075026037589147668) (lf 2023635) (lf 2023635)))) (node (node (node (lf 139271) (lf 2089209) (lf 7010591492808599076886) (lf 139271)) (node (lf 1035920284480454790) (lf 123151745449991) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 16643981390) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321425) (lf 1022439173955239998) (lf 15101321425) (lf 15101321425))) (node (node (lf 95667109314694) (lf 3440943) (lf 6493992592248802672672) (lf 95667109314694)) (node (lf 1062944631225090188) (lf 16644087928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472298741900) (lf 1022405085738827788) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 66527500738633) (lf 8191183108030599725068) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214797333) (lf 3342681) (lf 936838887815741476) (lf 2214797333)) (node (lf 12550824083) (lf 8265123225404600696878) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 1022424877619511318) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523735143) (lf 7674638246268285353998) (lf 8523735143) (lf 8523735143))) (node (node (lf 4228046863) (lf 1035922479140667399) (lf 8560145035292481929272) (lf 4228046863)) (node (lf 94905178124557991190806554) (lf 639030) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 1022424878559035428) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712114405) (lf 8191147083631627206676) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1187973) (lf 3178761) (lf 7674728322658879438870) (lf 1187973)) (node (lf 12416524455) (lf 14362386518) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 15435874388) (lf 5973286983) (lf 5973286983)) (node (lf 811075) (lf 1022435876628267088) (lf 811075) (lf 811075))) (node (node (lf 10805715085) (lf 3178809) (lf 828750296393383968) (lf 10805715085)) (node (lf 97318524477583) (lf 9371756731943835041836) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078771784) (lf 1022399588314824718) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9150666052579048063176) (lf 8191020979543525720078) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 8560081975002093977638) (lf 7969822190145161576596)) (node (lf 134702591025317) (lf 1144013269854765108) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1130504671874973722) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488242360368) (lf 8560145012202737745934) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1335331) (lf 1144009971790233646) (lf 1044939574134423612) (lf 1335331)) (node (lf 4228341807) (lf 15435874358) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701915) (lf 972868787232243750) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712130791) (lf 8191210134026410508308) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1138823) (lf 16712114361) (lf 720658407778156566) (lf 1138823)) (node (lf 99517145063587) (lf 123154362794038) (lf 8191291221909447508030) (lf 99517145063587)) (node (lf 1515681) (lf 9371954898024021098554) (lf 1515681) (lf 1515681)) (node (lf 140202833862871) (lf 1022424879901212728) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 13624254603) (lf 3211543) (lf 7969714100451206758426) (lf 13624254603)) (node (lf 12550791339) (lf 15033475168) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 126458467762266) (lf 6107521091) (lf 6107521091)) (node (lf 9003056068993060733092) (lf 5903597691702104670220) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161240211) (lf 3227973) (lf 8117459193125526880288) (lf 14161240211)) (node (lf 62125695688745) (lf 9150620983040286703660) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 1022401787740766228) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 7010456380421731205134) (lf 2056429) (lf 2056429))) (node (node (lf 14832328853) (lf 3506545) (lf 8191183127821809025072) (lf 14832328853)) (node (lf 93696104703966975552176150) (lf 119858847760436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048137830297449857048) (lf 1022408385615937568) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 974899) (lf 8117243013746342936596) (lf 974899) (lf 974899)))) (node (node (node (lf 1351813) (lf 14093884496544902529118) (lf 7010510428015306260502) (lf 1351813)) (node (lf 30239724199971) (lf 12483354682) (lf 8560289158177139441734) (lf 30239724199971)) (node (lf 55531042021443) (lf 14362001486) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555800609) (lf 124809065988156) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1187981) (lf 3309861) (lf 936833390257602586) (lf 1187981)) (node (lf 90673421238057828838834188) (lf 1117019160485757030) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611409) (lf 131956831289446) (lf 15906611409) (lf 15906611409)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84023517546404981246148614) (lf 3375445) (lf 792723698397610020) (lf 84023517546404981246148614)) (node (lf 16174686377) (lf 1144009971319881774) (lf 16174686377) (lf 16174686377)) (node (lf 102762089264516544363790356) (lf 1130525562193559572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7315693613) (lf 8560009904213916385294) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214780943) (lf 3359103) (lf 8191291214212866113584) (lf 2214780943)) (node (lf 136901614280873) (lf 131953475846196) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909905995) (lf 1022438072430329888) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371)))) (node (node (node (lf 598021) (lf 2040033) (lf 8191183113528157863958) (lf 598021)) (node (lf 2751782949) (lf 136348502523988) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 14362001492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101305049) (lf 1022431477776384068) (lf 15101305049) (lf 15101305049))) (node (node (lf 3288473615) (lf 3211569) (lf 8191093047033168429088) (lf 3288473615)) (node (lf 34637904994343) (lf 17046683653) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 1022418279878557708) (lf 52232238784527) (lf 52232238784527)) (node (lf 108807751456828358694338600) (lf 8191210129628363997196) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5972959257) (lf 3473755) (lf 8191210142822503530532) (lf 5972959257)) (node (lf 29140480991253) (lf 9371954891426951331886) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 972859989528608790) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523735087) (lf 828740400788733966) (lf 8523735087) (lf 8523735087))) (node (node (lf 10551960982613844508694) (lf 11543814188) (lf 8117459206319666413624) (lf 10551960982613844508694)) (node (lf 1126004372998078618) (lf 688182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 1022438072698765348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023543) (lf 7969822183543728963604) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1253521) (lf 3293449) (lf 8191246163922941165590) (lf 1253521)) (node (lf 15637749925) (lf 1008926172358901850) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 17046683732) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 1022439175163199568) (lf 1859779) (lf 1859779))) (node (node (lf 14027202705) (lf 3309881) (lf 8191183119025716002848) (lf 14027202705)) (node (lf 131403519221903) (lf 9371783753541599313964) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078722576) (lf 747675610113163278) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9150666052579047833768) (lf 6493929531958414721038) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3959644171) (lf 3408231) (lf 8191183122324250886182) (lf 3959644171)) (node (lf 1098979476296319140) (lf 9150422829054728552500) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 1022424877887946778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194289) (lf 8117459183229922230286) (lf 16175194289) (lf 16175194289))) (node (node (lf 3422871587) (lf 98965106884660) (lf 972891874627551292) (lf 3422871587)) (node (lf 69823216672815) (lf 16643981366) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338135) (lf 1022418282294476848) (lf 6510338135) (lf 6510338135)) (node (lf 16577781975) (lf 8560262109091584475156) (lf 16577781975) (lf 16577781975)))))))
set_option maxRecDepth 524288 in
private def p41121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f0e2d3857e9f67437c7db836521fd3ec67d98eed09ba3ec290ccf75243e137490c50a1a14240a40e58f3aa78319d43ad87f104861aa29dfc15925b94ef646b82e6a77723b4468c99d11a149be147926e926b267449a53b98c1220fa9cec53727394ede2ae87c6a76b0d643e353b3906a0a3c1f883cea7630cf416c53ab807a00fc9d553af807a00fc93f53ad86d225ee4bd899d11d94eae1de837ca7533cbc1b28eeca5174a2c3d348d39382234a9d3c25f1bf94e5e9cb806ca74b01b49cb80b292b31d8c35c46f192b227044b486448d3319ec3eb86f10d314e8e4ce897aa7431d5c353487b935621ec0365379a6f201b217ac2f504a922764dc889ca73f16ac04552a9907220dc95449a3937a268c3d3487d90fa01b29ced39902524e6e4a788939376224a954c6232735221644292a906594e6e9c88e72a73311f42cf5397a6fe21e24a8c95113564e5645881eaa72320dc9c88c3b987617cc2fa85f7188130ee61d8c4d0c0e322261dc6090c1a30ea9c8c839106e4e4464d93939886184c6405391907220dc9c6938f990a17ec624538d8bfa180461c52d5a5aa22129c5c50d01154e263068b84a70f1fa43f88c0291e726cc47953858fa626964d989a50f4d4e0e4d58950a5eb1fbc2a992f50d4d4e0639884d2a6ff26ec442537d872a4b729bdc0fd011521f643e81291326225a96cc06d25b2254a9bcc87b135624ea45dc9ab11754dde0ba808aa6eb0d0419f808aa6e70cc49b8c76506214dbe28e843508cd4db61338216a6d74d2c2ef87370a4a148c14d9369852e00c29b3c35706aa4c429b2c8330696060c93c85c526c7243448c8962a6c320d41fa8970a5034a044ac53498fe64d224a4c9b312914d7e4b98936a6bb03fc045535b923224329acc32f06214d5e47a8983933a260a977c83507ea4bba9aac835030617e42e35353a6161cda9a8c18f07c14d3e0c79264a69b1fa43ab883ea6971cb43e085dea69304f41d0534788ae1a9a9a2c0b901554d0e07980d2a62b124c04543e39076495c1f1925b06aa0d5c98a5341a5b201b292bc83b0e6a0a8c1529256a67f22c447dc9ab11f525564aa88ff92ce23fa99ec5170aa94cee35986fca6731d4441f498f931e1c6299bc76506194c4e41d87c506aa0d5c98985e0a66b14d491253339076176c3e283e4a4b320ec2ee85db0e6a49621f0c83b053e10141f05331853e1cda98fd31f12910f7641d829f08161dac1ee87b910a549a63a59268a65f0a64934532d93822562422c83110894cae3ae8844a65304f483949718fda210a438c87112e14b6e03692db076d4c9e0658f8aa64b045c0a553238ea24a3a990c83b07c116c62c385548b5b0c5c21145818b5a021c2d8457b8b021edc2bd48418ebe20c43f683ff10814c7e4d989c4a63b20c43f4875710811aae33a86aaa63709e4139869a931319f4340825490eb21d44c4871892c321c44b0531990760f8a986c83b26194c5e4de895aa62b12ac989c4a900614c4625384a3006121be437895aa61f02a421b811f00614bc63a592f0a61b061c1f1498193022712985c67f0d0200c2984c7eb0c2620fa983c9bf13294c163a592b4a6071d44980c83110814bfe3a38736a5fb082c12d52fb853e0c4246ec67b0e924ad2439c87311b9235e46b89819366260297cc28b063a0b9a97bc72b0e360b424c5c98b0e314bd64c1899d12954bce38c895f133a263a978c0c105ad4bbe1a583ce85bb1c2438b877505ba1392976c28f06960f5a975c16902854ba62898552907f20c441f52e78e561c6c93448d9933a2362972c8d9133a271a0a2c0d701aa009403f8144a5c7094c3b48256a5c3043c09a52df80a2094c3b49298a5bb0ed403692db91fa4b664c9887ca5af10b42344387807e09cc101823486fb0df43d88386a5ab26ec45752d38a3a176a968c11502261f1a967c34f07b94b363dc87c50af14b2e2ad85630f8d4b2601e816d01154b1e33e86b50e6d4b16101823304624b0e3ed8380a583080c11952bf87020df43ec87db04fe1bf295cc05325714af6887847922314aee13a827305a14ae621984668df31be423692b7890e122426652b590760a6439b52b380a209dc04552b184da0ec2000c00d000209a410b52af8bae1cda956c2950e964aae2528736a55326ec46f52a78912143a952c053091a022a951c19707094a860d18384a53f104c20e90eca53b125c414878b0dfd22e64dd88b8a53309cc94c529b8822106c8d1529980a2080c12b529785ea014413a8258a52b003c001800100da116443b89279372249a949c501011524161eb81e3120a26f4453529187ee032c0f043c387860f14045528f90621fb42008846a51b125c045528b934a26cc483528980fe16ba943c7f90b4a15e2481c9c112054a16418834b0fda0f5c9398840a50749dc3225281938225a2437c86f1385495692a85e0a4cb20ec932526d8ce61f4c39f926ca4ff0d3c1c2527d8cf61a62935c83924d549ee1de8380a4f3060c1eb5277937e25a293ac44d006149ce4e19271937a2412937c349079d49b610a868aa4d712942ef526981820b52933c83b07b9499614c83e0a4c3060c14792610b89498e1d3880ea4c31e941eb498b937a262a92fc34b07a926fe4e089bea4bb21c44e4525b8bbe49663e283e2a4af177c92ac5230a4a00c237cc43308dd1bde37b80890df1) (ReplayFast.packedGroup 6 0x4de427d545992c2272442154578146035aa2ac299259d51263fb9448a8a71014a0354518e960304269544f8faa269298fd31f0aa951364df85c30e1e20faa25c6c108a61adaa24c6e72879511e4b085c4a88b063c98c543d8d6e1af438d8769263650f412954438ed21adaa20c207046150fe0c783e2a87b080c34d543b885a119a3d3c94d0f4d50e63b387fb0916126435b54378ece1fec35f86b704f21c02a1ac42708ba24a44878444a86709e41295431a62e170aa17c443122e01b2a16c9b3101650ae4a289aca8531d1c227927ca84f20c41fd8349108e268c4e1542587460dfaa11c9610f4d508605080d0a83f043c0a1541d822e506e0b38142a83305d42db541785324c62a0ac2850dfd504e407896712b950463959320930b127428b897f130a4c5c9af894d0b9613a40e58558a81f0c44189829d04ad5036132887aa817028406b540990f223941955407853e499aa02c13f113a21aaa01c5e9280312942ec53ff81424d0a9fec0a101a50cd619a833301154fee1a483d6a7f303d406a53f7926a257a9fac5910bca19129f9c2830df54fc628a93ef893a170a9f5c33b0672022a9e6c53d2787250c4ae53b1822e050a9d2c73f0d114e863e6859110154db643c88e506594dae2bd85790a42050a9b2c58d10154d1e14783d6a5f319ec93e869d0f561f6c13d8737058608c297ac2830dfd4bb607980d4a5cb0a2c4c352c5885a11aa94fc9610b854a16362880aa4f31624405526f80664e92930c83926d50b763b082dc920b20d4482525f87ee498292ec04d27d5496e33d93cca4ab19d497a49c187e64d924dec83924a926ee01f92c493730ff497249b38fde4d1a37cc0530df126c641d925a935720d493c49a987ea4a124d3c67524b9268641a926e933b19d49d0499b8e8a4ec217ac05105e9264e3fc93c2932300dc9b6498f8eaa4be20a2c04f028926361f892ec92e320c44b8497d883e4a7a1e9c83507a51a1e3398686824f00d409346a78cea1a9a10cc0370431086e01b821a842f00dc10b444580721112221c0390885111e01c8446815f00cc05740b1806602c2059c033016504fe023813e825700d409540cd808a0332123c049048d09260248248848b0124122412d806a04b2224c0390891087601b821c849701241254129806a04a24bbc83524bd116e025845a88bb012c22e44598096116222fc04b08bd210e41888428d5319d43544941937a25024b9c9bd12ed22064e08880928b27044be492d93822512477c9c111dd005e4c980169243264c49048c79326231a45ec993117922264c9888891c7264c471492b932624b2434c9ab10d1247e4d5891e918b26ac46248959356225248cc9ab125522b648c88ac929b25cc4a648ab92e622aa4c3c99d131d08064ce820092f326744cd4967936626c2475c9b311d5250e4d98942924b26cc4bc4917922e24924abc91712ad24f648b893c9263245c498496592ce261a48ac967122923964b388e49193259c46448bf92ce22fa433c9bb10cd24764dd8964921f26ec48e48e79376243a432c9b910c923064dc88c08f4f26a43d348b5934e1e9a440c9a10f4d1c664c8871890ff263438c434d91ce0d32100c8b5040101b6440806c90f321fc036487790f201b2435c87700d9005e435801690db21b400b486990d2005a433c867002d4fb6108868a921b243448c89cb108d256e4e189bd12b6172a995c83126550f3e41a83ce87af20d41eb43d1906a0f421eac83507a9211e41888468b8f20cc2e345cb9066172a2e1c8330b85171641985c48b9320cc2e446898ce61a22345c6730d154f7602993dca7b701349ed539f8cfe4e7a975c04f25d54d0e026934292b319f44ac532f8e964cba9b7c05326dd4dce14a9372a5fb014497e52df84e64b7a971c05125c54c6e33d931aa5c300f497052d780a64b5a992c04f26494c263ae9308a5a720e496952cf90764b3a960c27325814a76142929c84a70144129425580a2095212bc05104ad096e028825a88d7014c235446f80a611ba234c05308d1119e029846688db014c2364853906e214a12cc05104b108ce01f82328bbb20e42ee45db9072176a1f2c83b07c9178641c85e08bb320e42ec45df9072177a107c681041d10e633f843881af013406b46bf8cfa1afa0a3c04f028d052e027814a8293013c0a440d5809a0352068c04d01a1034e02680d2826b00f409a4143809e050a34dc67b0d351a7e33d869e8d7b19f435e46bb8cfa1aea35cc67d0d711ade33e86b6846300fc1184239807e08e211ac03f046908de01f823688a3010422843df90760f7a34ec67b0d391a8633d86a0a7bf01349ef46998e821a629a5c83926952626028898890cb219400b53eb81a2028c9f4c0a50e6d4f9e0368127112621e29f2c72f054a0a8c3e393e38a3e1484018539d82b600e49ce53e1a2da466c1ca904aa4bb1d5c354493790621d74272884724ba24da9efc0f527b54f762198468a7b7029406953d9809a014418753d7906620d460d52e58ebe1864065928f25ca0bb29eac6190c2e30fa9e9c73f042a0aea9e8c833106232929e7c0530af54f36340872f046a0b4a9e5c6730cea32da9e4c7e90fd63242929d2530c0217f461f52539896184c6435169a4a645a4342922ea78b4f149e3c6010bee311a9e2cc4b0c1a32629cfc48b092210e22d4c5a9273d)) (q (ReplayFast.packedGroup 6 0x439488b80530b461bb407a80ff1e660c4c87682e1168a18645af46eda62a1bb428755838ae6119a451c8930251168e2d1911308fa443423b910f085a12048888485223201a4032806b08e2114425e86830d2a119c2348ebd21ba152435186b321ca07e4ac18faf02c605b481090f9072a092446188c926fe228c09f800b0161560e2d1911308ee443c242911908e211f4886842d08d21acc87281f9090244442568dad1b5612ec35687370972445403f81230a6a560c1b290f902ce4084081957b2b0f3cccac2c0a301a5560e034806b043655fc0965581918222daabfc8bf113155f602f805d10ca07e412b90e4a58b10b496286e708a155ee7d7806900ca12f475e808f025255e6a8b80b08b47168c2389565222255e4886847f08e64464887846d00fe55ec333850eaaf714143758580aaf355e40178169204205bc7d7810302ea43e40428069089a55ec4438895024e0d6c1b2823521b955ee2d19565222212f475e9579005201fc03280b1011e034c799557988e2168ca1d92bd2aca44440b4902102de3ebc081817521f201a4032806b097a3af422886830d2a4374abac365024e225c44488bd0162003410d556588e211d423d910f287644322d1d575221a15240b4902102de3ebc081817521f201a403584710b46444423a8483221e446421692d708a21acc341869521ca43741ca81f906ca04fc10d88bf1145168eaba910d0b4605a403f808508e212b4287878b257a159c2b0842d25ae55943b186b90412445c8108253060255de0ec8f32aaeb168c03f847108fe11ec88c91112ae71e2c287557180ca01ac1598326aadf444423d910caadb15a4ab5c1d9204155a641386feaacb11c46d58dad0a1e1d0c39b877b0ec611a495e534388e211d4240910f222610b423385690ac2408488b84df1e664d0ca0581cf21354d0e6d68dab08ea443c240911308e210b4233855d0906446496b86af2ace1f1c35686b300a60104ab2909b01420474018829d26860c32ab3c69108a1559623a910f0902444c238842d08ce158488b8569039e4082ab1d37f0161558604c80ef01a5557e3cd87a32abb4c0493983ceaab70b5416b955984f608d2aabc381070a555613e8232aaa707e410d82490d061a8c37e531580824c52009d34100da2284498813f00261162aa8c5ef28a1553e28e857caa9b25044d7554b92ce20325a8c5f716a155263e887d30f962e32aa3c5170a263182aa2d20723fe18ec8825543a5162682aa0c7e70fca2f92a9fc881135938f672386371c7954f606f80dd21dd54ee07580e11e5913f6130824a89ef13dc03284fcaa73120474155379cda37d43528e8eaa6b22fc43c5533a7c615f2962c487258954c64b389c4aa5f07e410b552d858e08caa95cd4106ce3792a94c04100761342a93c84524ee1922a09c5ed2825549612189b8aa47114c273552182ca0522a8fc0f101a954760e58f32aa370d1ca5855198a26530aa8bc889112d54563f08842aa2716342c38c78aa234f94933550f822e051aa86c79d0e1e170aa85c3470739542614594a6aa0f04f41ce54f592c625849ad89c929e954161088688aa0712643805501842a1f4c34454ff880225c2a7ec347134953ee38b83d6a9f3060ca7254f78806210aa7ac3fb108a210c388879f07ad53ce201875f108953c63f189a4a9df0fdc14789aaa9db0a5416a54eb852a0c42a74c18307a9539e10a8368a9cb14542e254e38ed6102c42954e1869e4f9496754df893a1d8427448738d06111238cc8730e31537647088fb076d536e01f803d06f953669f29318a9af1ffc3e354d58e8e534e3ed927ca8931f5ca2454d18e26170aa67c099006151ee3b5947aa99b1fdc35f54cb8eae52c44e2928ea9931014a1154c788a613a2a62c75d251d504e2f79412a98704f4a60c5890aa952fe0b18142a97b0d3c98c5413a82618a2a5dc22f0d3552e620b932ea96f1fb44ae8961134a2724385928ea96b1ffc35c5357a6ae0e6aa59c2ed03960e82a58c6750fe22692a57c34f07bd4b963b092e4a95b0a9499054ab87e60d2ca4dc18307ae1c5c9aa5423853e4b3aa09c85710a2213442485e317f632846578c7b198e20cc28a85910fce1f34a118c2729362da414f83e1259e05e45df85c5074e504aa4dcc7b198e32bc2c8949aa95304f4837549b97f60ff416d88330f9a1f9c28a9423184e315424e80cb27e21d844af895d126a259c274880b08a61b0435b949b048632faa53c0cb0ec20ba2a11c1830696508aa52c0c10e960a5419782d4a94706dc0dd906ea943244444a8126a93f052c992811907bd526ea4d82a3054a096c06b8f48a93b022404285b6a9374c84933940b25fa3d22a4cc7a70aa9525e099808aa92b07c40455493827a1fcc2d8c5130b61524609e933ca84727042e28715284549ee3ec927aa91f1cd416a548d827a1fcc99e548b893a032c3b084e4a6a705a40a4419384ee09620c8c19303220f6c9a954898546499aa43c34f07015046a088852a90b105c42954838cce51fca40d08b037e3e22a3fc66d0cce44baa3ec165028551ee2048852a8f3224c43b5477845e51d63a486a0a8e701fc2db5471880e5152a37c74708a151b6197932ea8d71294a285469831e517aa33c28d06920f52a32c80f28c7259c48354618532499aa2fc4a50bda177aa2ec34f0f8d516e241827126f3) (q (ReplayFast.packedGroup 6 0x17c876837b01fe44440798f3308ea443c3569113087b445cab6956486f7017c876847106f6443423f847b223244443c7850f06f6443423d91110d5a199c889437b80be43b42d1804106f6444423a8483221e446414192a486f7010402f90ed0b4611c41bd8283011611c435691130b46545c0268f33009e1944810437b8082017c87686ad2226168c23892bd00a610b4045827b0879017e2d6910f08ea444402f8ebd08e60dea2d6c6e908e216b4888847b25ae4432962c983116916b62d186ad222611c410e805f1d7a16b4356882722251ba602f8ebd0b5a00ec35691130b4611c437485b3258a1bbc88692a508f603ec88846e980be3af49a185ad08e2168c3569113007615842b484652ad64a943748451221a11ec3339110aad7408488b80ef2aed4d0e2d6803b0d5a444c2d184710b6e16bc37386ef08ca4a9422880fb2add36b61a983c68d2f230412345ada232120c23f911106f712f4886405f8d5a444c2d184711b5636b4056805f21ba00fc1bd934322324af4241847f00a64444886842d08a21a5c25c84670ace15743e382070b5a3cccab58031014206b29a1c05f21ba00fc35691130b4611c413f958f221a562c011842d2686022aac7c05f21ba09fc01f86ad2226168c239847b221e444495280f51e66209c239910f0d5a444c2d184710b5a16caac2c11d0f8d55ae012802101ea0344045943b25ae1da412785670d71220e08181288b5b1ab4889850d8ac215a4ab5911686f716b402f90dd015a1ab488985a308e236ac6d6850d221a11fc239847b2232443c88888832ae204d41bd83730f8e06c42ae865d0b5d55c613f802b25a20dec445c6930469220e40b85670b65143688085ad00be437405685a308e2143487c8375026a06c401684510d2a12e488c8483222114362d6909b0122019415980af1116239444388fb00be43742d1806900d655c419682db0a1a0edc1da835b25c204d4810802b072a439413982528a1b1db423888030a1916b602f90dd062e168c088813506ea108a286c6db223209fc27bc6950e01017e27b82b100be14347d78883050a16b2441c03d0b4611c4952808b221e014423990e5221a07e4441450d89ee017c15886ad2226168c034806508e21434006801103f21bb405790e5110e014413c8895262a049c88683652b0a43e441685b68a1b13dc02f82b10d5a444c2d184710a1a55f41b290f9050a20b42db9585221a220c98a55858d5a444c23d853b2222197488a557d80d201940358217117e2264445957b824e002c057488380ca01ac238804d00463ccc228808f0d06563a286c12309ee017c15885a30a1a220c887847508e644448869315009e01348108f33020655ea376c06900ca003400886ec9107017c27b85a300a60ac428684710116006c356911300d2220c44b812902064084ab4c569028d220e03295688a1b01a40358279050a439487c81f906ca04b4abf821689ef4af488c847f221a10b4241911104221ab488985a308e210f622887470d361f5c10ec6670b6d017e10886ad2226168c238805f22324af4241847f2222443421684510e8e141c34d87d70b6d017e21e8faf09ee443423d911101ea3ccc0478473221e020415886ad2226168c0328471043a02bc443888b110622ec472805f0022040c4c8902106ca15a487c882d0b65087627b910d08f6444407a8f33011e564c21e8faf09ee443423d911101ea3ccc239910f01020ac435691130b4601ac23881f921ca1accabe821d06ca43e441685b70a1a1bfaabec08f00ca563221ec4f7221a11ec88880f51e66023c15880652b1a020427b910d08f6444407a8f33087a004408082b10b4626441ad8134887b023c239910f0562019403580af110e222c44188bb11ca017c10c81f7002a07e487286b32af9017e239910f00ca017c02e806b08e21a0c21e886503ee07e487286b304aa1bec16d876d065113de158806500d611c427b800d011e3ccc07a911108ea443c21684510d06086445d8887016555a644480b289ef13dc35691130b4611c4228842d2687443c23a91110a0e545a27bc08105621ab4889806500d611c434180af110e223445d893d043207e487295850c5e141c8888475268613dc887876d0d6655a2ac9c2b100ca01acac75591917e222aac7c2192b1b22ecac4c887015d194632881d9222d561635691130b4611c4a8bc8270b6d1bb6057951702511ab624091110dda03ec75e80f51e6603fc876808108fa443423b910f085a121488c84711b5636b425684bb08d21a8c35686b30e6e4394ac2958903f24374ac5c69508a1561615482b121ba1a545a2c20504651bb6376902108fa443423b910f085a014c2409111090a44642d184711b5636b498a827904fe0a1414190e521ba43e487681f9072a12f425684bb1d7a0ac45a28f3308d21ab4ac28736968b019403582e1011e2d1412246ed88fa443424091110dda12e488a5587820a04a2376c477221e11f4886847125ae12048888477221e121488c86a30d5a1acc87286ed0a0e11dc887847d221a014c2409111090a44642d18dab1b5a4c5413f8283097a12b425d90dd21da3af439b81f90562561cac4c06500d60b840478247168b02bc9bf88c28ddb11dc887847108fa44342169583222e18c423b910f090a446435786ad08e21204888847d221a10b4ac188530d66) (ReplayFast.packedGroup 6 0x38a2b66d6a51ba238641b38d2aad97037468856c989825a7ab63c2d72ab20b52b62c76f1b6d5b0e691815b1b7931ae3658c6aad83039c05956bf86c6056409356bd871e0ec2b50c67b0cfa2eac5d786cb17595a7eb4f8e6908f63a0a9d3d6a1274e3792b5dc3672a5d5ae63c686f6ad6f057c0ab8d3aad6b03bcb4856b3807e00ec16b56b1a682202447e83b6ad5f038cb56c091015d556633d86812ab15aae0b785b6ad5303b406f8d10977b2ef45db56a786ce2e22b52d6a51a5a0d8469256a586c60d946e956a39bd60d8c6934e3b9c76190c71f56a184d609946e5569f890611fc72f5699ad3221dab4ec0e301d633a2b4dc87b10ee221cabdc8932af55a66449812cad071ed43e085791a4636dc6d98dbd2cce5a0c6e1569786ea59eab4ace830c863a3ab49c049008a3402b48c09901a15a3eaf4877286531dbc194568dad1a385c1308dfcad1b09bc1328de6952301245488dfcacbf122cb2f568b9cfe36f46e186371b6d39feb458e770c7239fab45c6430c763a2ab44cd3b0c8634dab43c175091616dab42cd350a9e34729cec1052739575e39d95d6ad07136c2a58c309a5f34bc29b8e4a98eb31bc3618c74977b1b0c5de5681975a59fe3628bb4acfb036c9a0567b8cf61a04b245679920623a2b3bc6851b5d59d649088a0ace703a49b656718f6a1f0433e867f08d215fab37c53b17115966b368dbf2cb236f2b36d66d0c861904743566d9cf618fc73b566b8e2e1722b34c67b0d0209fc11a56679b5e14dc6de56658be6598e28b85c4acc319ec33f8450a4b701dc04080fb01fe496ab2fc67d0cfe1584235432985c20ca2b2ed37f015d596e1ca8d44acb318f46db5643807a590ab2bc48f08a1595603689170891594e43388de952b00ec54a5651934a14bc3434a999ba21a1470f4a958e5a010426a4a918cf619f45488a950d862a62b27c257061959361c3830cac974f64985564984fa08d29c9c83d18764e4ab23cda71b320d9469156459ce23a2c2a78d66ac87044404d930aac8319ec33e8087010a1beab1fc49d0b8d58f624b878f2c7703fc2875639831a062401856378ea21f8498054bb8fb652ea99dc48d26754b6696c8598ac6b0ed44aa859aac671c6c3918310925711dc213853708ba166c4958952ac63082c1ac562f870e5884b16c74924f955a60b49568ac5705a42b4848b0b6558a64908442a67709e499d5627885a11422bbc92112a515be2b785770f8d58964498126ac4709dc12b52e182c64b82b10c203046152261aa9488ac3f1afca1986b6ac3b1a8413f927cac371d1c22686a0ac331d2c16b55cf8f96573a76ecedd22b60ac48d756178846205440f87c6ac2b1e442115613831e17b41f155c18b221f84ae08646ac2303c4a1047818f121e0439b560f894a17a42ee53138f8a4c4a4dec73505460a944de560d8fda4c02ae1d5c31359582e4d6880e936719d44d9560983ae3cc2b03c7c50b9a175492b83e48de31bc49f75281a5024fd2b02c62110a5580eaf48770a85b1d4c33a86cb285958060b38148abff01fc0a153138bc212ac98955fd8a3a15e29dcc7eb27714e5643d9394abf713ac3608770abf31b4440555f7a6b6272c98055f58c364b4aaf9c61b280557c60728327015e4dfc46f55efab9a202aaf6d3010e220f3a1b5c8eb12ce26941b5852d101d57ae40695e992ce2662af3c7ff0d6d22d64c388b4abcb09fc11c55e3868e2202af0c6e7105d577e14683ceabbb1b04aedc3170ee557661018252abaf1d443f086d12b6e4c02aeac9c7138a4e8c4b38689101a0844a1255c7ab8e271aae9c22f0e920b424b9c973132d552eaa589c4aba31b4434495cd1019573e3688686ab9b25cc4d75505a7465412ae5c35302620e02ae4c6c30d0d571e4bc8772ab8b1edc41755c3937e20faae0d277107d56fe983883ea7db10ec9f655bd868a05e41eb55bb831e56e628e945ea9771d24a5d54e190765382adbd3070ee156d658b8b0b0bca2c42ad9c1190236205e41088170f8d56c61b28216ab5f046c08c87c6ab5b038405888871232137422c55ab8ed20c32ad4d59710d5569e29b81030255569638d872909a1135e37d94cd0e01132e26b8721099d12de26584b70e6d568e1aa82a326315686093959f8762567647f8898a57311cc21381292572110aacdc6a5048d56660b38277078d565e460824505b60342acac03301ce21aaac9c6af0ace11aaac7c0e30066011c081887caaef1c8c39a84d28f0705c407893148ef71e0c3bd873692a301ac033806312a21662374c82d09321bf4350882d0dd21d0437e556f8fb61a82452c931114955b629b956b884e110a472c04b008e41fa45bc76710a50ca643c88e506511a5e34b88b6aacb11fc937551780fe16d29a1c0fb0a1d4af62f6946a961b12342364b098e361ca42694b05961216442c68b0496132c242c38b0ca573245c44d510f8112020428746e9905a1bfa356c47910f51946390873505a1168e1dc84228a1b12c42618736887b09a401b804702a64d021bdc15b0206153c09f405f80be43b41bd80ff222203cc7998475221e1ab488985a30a1a193421e450d88e21ab4889805f21da0dec07f911108f64434241911908ea443c21685ad01f203cc79984d30a1a4ae22d6c68d08a1168e02f90ed06f603fc8888475221e1ab488985a308e216b42b085ae8b5b)))) (q (q (ReplayFast.packedGroup 6 0x43ac07591a90f165b8a439c4270932011c1d681010042006c2a4813f114a227c45086a3121e4d0406c808b0b4e21cc37e55718932011c1d6810102ea5ca4b9a80d90a925012ab5c3531fa21a4c8d5892b234a109c24c814f0202380c703837707024afc3ec86a3114a15242a885810ca646ba452c13f114a11721bbc35309320094010801b005620b4b9a83770dfa4f8ca6b492b805a562a349c02b005a1a4c358d58b23491a4e1bd889f1126053c49595a70d060d6c11a43ad80560974035869320965ddc8cd826904e244fc8d883ad091a126424991a7235646943588fd12ad60d6c1d282350d0624aa358d777233609c48d88269227e098c8b6825d0056380c70386b0875b5ddc8cd8271236209a489f826322da09740158e031c0e0eb4358d5710d62095a1d6d7772336098c8b6825d00560eb412b567583963d4a495c537084e0decb3a8446875b00b4bbb919b04d244fc13891b12b1646947e8826322da1a4c82580670d461acc8d39741235655ac2a783ad12555d06bbb919b04d244fc13891b104c645b4015825d2e8208d437386b111161a4c8258e031c0e5df42d9817321d65e1c3e3811f2f095e1e349904b023a5e160db90aeaefb5ddc8cd8271236209a489f802b04ba08d4347888b0462098c8b6869320960094010801b1c06381c9f1977d0f8e0b5408e90af036e43acbc1c1732e195d060169777233609a489f82712362562c8d28fd104c645b4349904b00d6019c080835b06a60e0495f87d90d461acc8d384272ad646acbc085492e821172bc0c5810cbe5dfeb8291acaefb00ac14a8252aef7200c451c59b1146253abbcc1c321d555ae03395a70a6e225c490956aaeef1a4c825841f2eee43aa2bbc5770b315dde0e097758826468abb9c175105a0f1abb8c6b304ad5dbe3219762aeb30094bac576d838646babb5c6b3091a11a2ab5c06b2ad55da62639767ae8e3b3abb2c49308a15cfe01281c103ae5cfc8755763a3521224233562d846258b411a573582ea20b424c85b2ac2f123423346938232046c12e86932336059cb9a83c7083e585abb0c0210036123c9bd56179c06381c20996168d27043c7e8806704ba0404015802d04c609a4138916d227e46c412b86b3234e562c8d2869302d246ac411c53725711a4e13891b104ba00ac131916d04ae1acc8d3802d04d244fc7018e070d6256bc349958b234a109c1ad86a3021e3f4403580670202208c8d5853702562244493845d2ebf15240a44823805a09a489f82712362380c703825d0056098c8b682570d6256bc349958b234a1f6424c88230b655d761e388192eb72094ad7482384ba00ac7018e070a925d6c8cd9735078e1fe4ad788230fae46c411a826b227d5d6e0878fd100d6019c12e81010056380c703826304d209c48b6913f2362095c35986b10d46469cad784270d2611741ad9741ac4a24a2b9ac1672e6a046c7018e072e8245b412f913f06de1ffc0a45741822e42bc12e802b04a65d04875974d03765ce6b9c8f52ae83009494d973d022e5d048575755883e43aab9ac25d00565cd48d882652ea15cd61ad810f1fa201ac033825d0202380c70397352b5e1f6c3ec97550df95d66ba6975781a63d4ab9ac35b021e3f4408b90af02320974010801b0f520e040b3975701165cd40f890eaae6b059c0de97350aea46bababc06b00ce0404baac48d0932124c8d391ab234a14dc0958897124255b2ba9c11b005656bc1b7888aaea3095c8b6574f9ea65d360df81b92096045c857574b892216bab95c8092e555d2607380b0ae8f0244058572b883e466a48cc93b127224649bf972b2e8b11d422c57438832468aba0c1d11ea55cfe7a9973d81e2034ab9dd3fd1ea55ce618291a2ae6f55847a95735836e052482557338916119ab98c8af03d55cbe0878146ae5b119c8d3572b801e02c2356c04b0d595976072965cae53006c010808a86b3081c1ac436f86ee0dbc3e3572788ea136c27c557ba6fe55eab2ec15904da0acc1b183b52b4223e4005965cae4b05641b192b12e475674096497f934625fc3555721892a5c7e2b08466ae3b012c213942eab0f0dbc11a4379850a1bf21b8c13506e20de43e3409f82ae561a04ec09d013e1cdab8dc5652e1d5c6624a81690aca16bab8bc03503d622bc458889310f6001409449558b3e25541db558b8926562ab10c2732c4121f601a887cae2b00d40ad848110f95c4e21386a508b55c4604780aeae1f05a4a87570d807603dc045570b8fca144c3e6880f135a24b42ab570985e60bfc39b5707820a5c1629d92b8ae0714dc4488128ad7b04141b281268583098cb5e42b985721c241605701891a1acc9ee56ff892613da349c693070d5bf60b48565028d5bee43c88ff07615be64648248adef11440168134adeb00bc0158451010e04d29cdc129273616622b6c56d0236051ab79c11725d55bc6134839107614a260419288addf097c0fc821aaddb143cb75c74309a95ba605182f301a150ee243943aadcf20ac2c0528d81fe4a32b72c2f704aa009c06856e3892e21cc37d56e1807211f49a056df9a4e1a9469a56dd8a9e35aa95dd2bb04ad5b6e674864319d55b6672986431c995b5e74786391d2d5b56050930aada7362c3218d84ad8f1cbcb6346f18a2a1bc26aace5b19c6386c6f68d5504e200cc071815d26f95b4671196cf8c86) (q (ReplayFast.packedGroup 6 0x36009881b1fa2222c767800d00260b648d5815b0c9a04041d6802d06be0ecc15b887d08ee5cb2326c3ad020211c424b88a110f90ece2a48ecf001a04047e8801305b246ac0ad8129112222743d887af0f520d7cb9481412096048409f857f00564ff4bb88f5327c25d340b890ea86bf04040ad8129112e222c1d680d92e2a5b848d491a50d22142438042d991160eb40808021003600b424c88212ace469416c904b029e0d7c04585b301b221f4239847b234e46a42b092c286bf053c1d681732ae243ac8d384732b1d0b6624c888b075a0404010801b02d2022c06c82d910fa11ccb1591a685b3045c8578091003612640108169011601a40ab815921d6466c48d80f12e6a46a47a985490ad2469c21395ac80273f447018e070026053c0ad8159209646ac8cd96e32b5d004e767801301b20ade06d8f53055b009406940139d9e00347e8888b02020eb443e84710252225c4448025005a380c70380b1001e024404790af1ea6045c08f811d20961f1c00991ab2b26469c23a91a9012703d4069401382020eb443e8471025200d401682d9234e1abc234400d9116031c89f8fd1006a0eb40808021005a38147008e031c0e00348d5815b0a6e14e429a852d234a46b424984510d2212e48d480e709024d0443b887b24de225c9bf893b056e0ab409380b106ca0d7c048808f0126466c8578f53023e04743c187c721d61f7c32188b509fe1d4c27c400d818e44fc7e883ad020200b47018e07093219348d6853b234a559c22886830026200cad9882d2096466c0a78365024e225c44c8889117a23fc10d83b3001a55ac05840138932031c89f8fd1075a04047018e072efa412c0a7801302e605d4875919b01c655d2009cfd11c0e380c24c977d2096053c063913f004a008400d802b2e5216cc2db80d927c6141c8d480130f8e04746d690af23360244abc96bc802715247e8904b029e011c0638035075a00ac3dc85670ffe158c1c291a704ae46bcbb9847527c2136c009577d82d25de6ad797778ad616ca326c4991c06381c326904b022e05a4ad990af0b6624ac2b290eb037a46ba326c3ad0202053c32688032ea720b48cd8365024e5d0644c973b91fe0eda326c14f093200d4080892b21d6038cb9d812706ca466c0ba864cae77011c24c83ad112e4d043269571234e11cc23a91a52e2312e48d4464d925643ac2db864d2ed924ae330887382e616da358c4992f051a4e29b84c723490b6623b8692859f0b3c39182d8818f3f44063904b0d6243ac4398165005a380c703958b234a14dc29d91ab235a56cc24c86610b6d21ce7e880c720965c4444586b121d6059443983ad0202006c495887d234a036495292b9234d5ce60d391acae23380c703815b02b246ac8cd97532dc715acb9a488b80565ce2358c02d0d623f44063904b02ae21cc1d68101004a008400d802b2e22222c8d48497011605a48d585372e725b8c43e5739809601248d3977122d9222eb888873018e412c7e880eb2e4246ac0b4849911155c860758157075a0404012971f8a6e21f40229756ae233f44063904b022e42bc0ab8873075a0404016808300fe0364b8891a9111646ac29b887d00964afe0de91a72b0646ba445cfd102ae031c8258e031c0e56cc43981191fa200d41d6802b2c5616cc8d385490ad6159402595af2ea646bc435888b257e136c49386a308bd5c4606c807f0106055c1d681011c06381c07a8f53008a21f429b853b235646b4ad9865d0b6d21ce063904b005a11c443991a71256469423e95a7a3560dde2b48466818f00b406391a7091a24ac8d2837708fa11ec8d591a92e424b0e8d79779123705cc07e972886ef031c8d3848d1fa2053c0238035075a0084015802d06ee564cad3807f01b221ec443971f123643acb8680f11d9e3d4cb8882a9046208cc1a992c2ae3f0094010801b0056380c703882d2e6a4f8c1b783c6ab4f006c952957182e643ac48dc48d005a070cb8f91ae86ef24ac8d28fd1029e011c1d68101004a00ac8d5853706ee1a3c48d82312ae221f40608ecf05aa036c14a80d11ea555c629b814f008e0eb408080d910f9246e1bb86831fa224ac8d28537029e0d6cad38897124211221bbc0c7234e24ac8d2848d1fa2053c0238137006a0eb4015823506b60d4cad38891112e23049a080d906ee4afc1c086a30d661ebc8b693e10242092c062973a86ef006c06c92a5005608d4246802d1c06381c1e086fd0d5e0dbc2908466818f3f44016887306ee46ac06386b09143039c8d440c78a9e053c0238035075a009401584270a6e1a4cad3835b046a1a0c223891b121e249c06388768d27153c02383ad004a224444b89272682031e22c80d9018e5d5a1bbc8730d263f440a78047006a0eb4080802b1c06381c24c892b234a109cab5886b1142249c11a835306ee4afc1c086a30fb211742a49780aad704dc010801b00560364045817502e6466c9f090eb0722094c06e973891431a0c213814f008e00d41d6806d122e1112439c47312564692349cfd1029e011c01a83ad0d2646ac24c892b234a109cab8919b10e622842a891af2e8201b448b956b0d06111c29d91ad0c9a160440192dcaad700acab58234ae830094010801b01b2022c0b990eb2dc70374bab48a1884e126402383ad0202008400d813f114a227c45086a3121e4d0406c808b02e6) (ReplayFast.packedGroup 6 0x3f441bd8117215e14e40f991ab0d2614d48d68069001a46c424283ad028200d443b937f034e5d9a349c37b0a7205940a0800d236207cc8d5848500d23f441d681010042006c43e8129009601140048897234e3d4c49080f10116121c22191a48a7305041bd800d236207cc8d5848500d23f441d690eb0a7246a43218693234a14dcb8b4693822e42bc24283ad02021a4c43e804b037a469c8d7857328751a4e3218485006a0eb43498487234e1abe02593948d2714d48d68117215e00d41d6802d0d263b3c04880b1110e1ab495f453986f6045c0d58fd1028200348d881f32356121403483ad0202009407d84bd2e3e46920a0c37b03e646ac7e881410a6e14d48d291ad0a7243ac07186931d9d14e60b29761034e1ac20a0c0d906f6008400d81410116059487583b381ba038c29c4141801a46c40f991ab090a01a47e88101028246a407580e721d63b3c0d391ad0c7a04a444d89572e56167a0a0c0870282469c00691b103e646ac24280691fa20404015848f234a109cb8189270766208422e43b3aebe0dea0a0c0d906f607cc8d58fd1004a1e0c35781412e5212248d480d307651e0e29b8535234a46b434984b90d63228476746af80d23f44080812901b20dec00691b103e646ac24280690042006c016889b12ae1abc8d284870116059c0b2919b21d62024bb7859e8d5f036400691b103e646ac2428fd1005a1abc87597212ec51abe1bd80d902ca1abcb9443978ae61ac21bdc00d236207cc8d5848500d23f441d68101005a412c023837b234a14dc43e83970a92153c8d386b188ce1abe24491a901ce038429cd7371d9d0e5e094889b12ae12144518599101207a4baa919a86f7412c023800d236207cc8d5848500d23f4401a83ad072e0dec87585390d621aba29cc535235a12140238035075a1a4c25c8ecf2352038c3219394872f00b42a4854f234e121c233437b801a46c40f991ab090a01a47e8810100420dec8d38487072e3b3c0d3970d235a05c429a852da3362024451439786f6469c243904b008e00348d881f3235612140348fd1006a0eb41cb919b02e25ca406c80f110ee3d4c9bf8782872f469c2438485006a0eb4080802d1c0a380440488a30a7214b42288683072e14d4371d1a90c9b12e48d64397808e039caca8879113a259409f86df0dc60e341ca83970e9e25fa1bdd04b008e00348d881f3235612140348fd1075a0404326837b113e227444981290a6a46b40d38ecf2b2a5c42326c8191d9e412c445800d08a600ac97182570d6e1ee43db864c903300ac00691b1209607cc8d580691fa222d4129881901ce036c8d48f532ec20c140b891a30722466a40cc047103212141d68101004a21f429a91ad10365d5a45ad04b111745b49f083992535208635186a52ea1206e0e5819b215d206601a83ad01b203dc07886ad1d9e3d4c4438783811e02c2358c0eb0c864b621d9c0e11ea507ce0f990eb0766469c245802d08ce15a42b0976d20950dde0168376876707cc87583b30d5f46a4012974d01263d4a1d9c069001a46c47e88035075a07cc87580eb0d5a22c41d9904b036e070c0e090af235e468c0c481eb0c5e1a464288628876707cc87580eb00d207ac0b4863b235e15940a442b7903a204cad741f380d200348d88fd10042006c0b98691235207cc8258047056e469ca4a81010922469435780e707663b3a357c483006a0eb408086ad10fa221c29d91ad034e066c76790af0cc30244ba443b3834e5dfa15bc1f3209605cc010801b0916022c0788f53056e07648d742b7891605cc2b086550b5d07ce0b9802100360adc8d3848b0ad2022c0f985ae856f045c857800d23621a448d4817300d23f4401a83ad0042006c15b91a509225c340458ecf01b2024416cc6ad110e02c215bc04b022e42bc2418035075a0adc767809101ce4e5cba442b7822e42bcb83973880d300348d88fd1005605340348157029e056c0ac90eb209646ac8cd8117023642bc15b8ecf01220ecc8d28661234e109c16c91a90d23125448d46619c06381c245856906de5d6c2d943b3805a380c703849106de56bc22887db2eb90dbe40c977685b3380c7039749110e247c22284430d061a1429d913f235a08d4330836f103215ac2c042b79fa2056c8d5815721d601a40a6800d23620094010802b01ee5c342458491092a469c8d291a9084e031c15b8929121e110c29d9738856f109cb89845b22da1a8c12b40c789ba5d5a006cfd100420034063815702b643ac35891aa818f0034063913f1fa2008400d82b705b246ac24c86b121d60ecc04580ef2e9d0ece01086b121d612641d68101005605a40ba904b23360d940938891112e226446088bd11fe5bc48d183b304a60c14ba743b3a2da4f84aa942d9856e00344458fd1075a040400d835f0252224444b88c112420ecc16c91a508fa5b84ab684490886469c3418015091a4a9499d86fd22da1a8c123824905b61a440b2817127c11a4687580dd2d223d4a326c19902410ece1d6810101b203ecb8a91a885b304041af81291136255c44583ad0042131c25e91ad23525c54240863d01b203ac2cc931521d615240b2904b0a9e50ec8d342b7801a031c89f8fd1056e0b648d5835f8a6e14d48d284c723590b6640183ad02025d4a15bc0c7100620a40808fd10252226447f913f075a466c009c365076d))) (q (ReplayFast.packedGroup 6 0x4b0601f92c0ab0b0fd4afb92eeaafb0a341fa83cea7371fecb0f4e05837e070c7b1435386a63812986d31126ce4c329b4c15b27354986060867b094a498426a8737031206342269368a917183ca4555798fb608bc978961b05360a5c018835302620e12abac4a50bda1772ab8c33d265d55b64378846aad7032c3b084030c32211c4e388d9126a0bb438b84e8aacf12642db537785024ddaaa9c27b0461545e24b878f29a70a0c3805495934623c41cd546f8d621142a2ec48101da21aaa16c4950b654f8640483b4a6f71ffc35e5371808e055443d533b8462534c119421984ca1a140fc8218a66b1f5c34d40cd801e033296ac2a1060e4fa2961c0f527f94afe2d0857aa56b09c40b0887a923f00e448f887b0012110a952c0f328411bb6376957ca5370d94096528da5aa07aa93bd4370ded4956119802f2b1522ce47188b2a3631fe42c151ad81ea03428d3c2832519029e05480a70e6d46960e38f029d9f03fc141878f0685381e3c792f49c0b0d440184e018e861cda6d6c16526f515de2bb8442990b20eca2e4c5da82e4ad44bfc18b030e4c2a494c0f324b9248624484689237246c620860f1909246e30a860b18910c4e041951686170c4c395830a92331d5417448b593962112450c5dd0bbe1474315488b8ed6102414f84210621220e7c4854f1f0120961a7927a8c9b51bc26944cf899e134c3a3962683c319340f048218e76572240bd33924ee192a3c1c0f127f915b62b6950f0bbd1b8e28e86210bb1193645589c888bf0cdc9b843ad88421e4a1cbc7ef0b1250b205dc0bb053602aa1b7d3351fed0d7e14789a8848b3e2492184dd247105063b187928253115c3629254818f053c4414015ae4e136c48c400d802a0914825800d010a5d7a00ac36f048a412c0878fd1006a00341d68101005a00548d38141025246c413c827f050a031c8b6913f233646ac024836506be04ac44b889b2682255c1cb8599235e18bc31b91a90f16443a1afc00d025246c413c916d009200548d380c7235605041b782452096043c7e88035022e42bc1d6878306be21dc76783b3a6fe5d1a094c015234e05041b782452096043c7e88035022e42bc00683ad02020ecc8d5845f234a04a413e8273233645b4404804911461e0c29a8877235a4dfcbb4412988be46941d991ab002a469c0a0836f048a412c0878fd1006a045c857800d075a44fc09487830a6a46b42638ecf2e8e221c44a887b2d7a01248cd827722d904a622f91a5076646ac00a91a702820dbc122904b021e3f4401a800d075a040401681291146225c44d880912ae466c2cc827722da01249a08397235e18dc31886e28a5b1d0434d445f876646ac00a91a702820dbc122904b021e3f4408085370a5a5dec22f452d848a412c1d991ab021e3f4429b8015234e05041b7800d020209f4296445f848a412c1d991ab021e3f4429b800d227e117c13b919b06fa20241b28b8c88bf1b04006828708be00548d38245209615cc8d78117215e06f40ea929b21d5117e00a8821234d11663428c5c876700548d3824520960034044837682830914825800d011200b40a091b1090a569a0a0c02d048a412c08d8119028246a4032836f021e3f4408b90af001a040413f8285227e466c1b280c723561934095889711125d1c23e8ecf097a4692063c2452096046408d8e031c0e205cb154015848a412c08c811b001a0214044802d1c06381c00a847708e611e48d591a52362205cab39778802b0914825810f1fa20034412916d04ee466c139913f06ca0dbc08b90af01120eb401696bd1122225c49388bd018e46bc1d98459002a109c10d91a50d0611421d9c00d010200942709756818f0914825810f1fa200d41d6804b06de0034412916d04e644fc13b919b022e42bcb5e88972682020401283b321d6117c063888b2351117e122904b021e3f441d6836f112e226447f88bd1122249c006882522da09dc8cd8273227e0d9413c91b108be116400a821b113f1b141db4825801a02040129757001a02040128825018e13848d491af11165d34875488b848a412c08d8117001a1964887945f10cf21643144825848a412c08b90af00960dbc0878fd1006a0eb40808825002a11644948927112621ac06e80e121d646a4094864d235619a4b8c81d3235d2096025836f048a412c0878fd1006a045c857800d075a219c22f84590d4a109c8d891a504fe0a1489f919b104a4d0444b96bc904b038406d882490cf09148258117215e0254025836f021e3f4401a83ad020224a4493886710d6109c07080db234a20968d484bd1d9d0dbe122904b021e3f4408b90af001a02140408089004a380c703815b02b246ac8cd836f2b5e20942d98565235e034c0e98f5290430034016808908cd206e08f95849033023c40c464d8a6e14d432691a4848b0914875973f2e85206606d80b08d631d1c34d4693858a1cda29cc4272e89091600680812eb101a60fc8244801b0034088810f215e412c03481b721d50dee010801b02de125404541f38916022a0a0c471090611d48d891a71c06381c23d8481234a07cc8d54069801a05ac03481412e5107ceab395930f8d050608890af021e412c078967480d30034087904b01060444857802503965d5a006c37b0a7205940f991ab1fa21a4c29b91a5001a012c02291a71ea6121c0789728801b) (q (ReplayFast.packedGroup 6 0xf40d655c58f5e5712bf7c48310f5541e3f99506afdb1b0421d927c9ca7120c27c4d2f9a5e394abf5c7f70d6d5fa6024804505d55f9e3d887b9105d5f963a39334afc71d844c3452b901614acae457e180a2014c35f425581120952befc60f27e10dae3f3834706d55f760c796fe85d306f40dc85c30e2e0ba2bedc20304a91aa63a786cb0fc61aa2107c29d041d5f669fe8310afaf17ac0c795f4afab04140934545806a00e42a257d38d961f8c40657d18e8e1a72be7c7db29b15f360c1977e8a03195c280970b08a15ece33a97b290db232443653b5805a00bc9da57cb85420a7401857c9895612a41a9803104460dfaa4bd49706f95f1e0918540af8b0304abb9268937726ec1be57c38a3a1f1abe0c02f089a5ca293cc7cd24f15d463e69750af631f34bd857bf88a2132aaa6d56f08761f3434d83830d82048caa652798fca49e2aa6d54d0a855ef6368880b136a4e8c4bc95c90ef210ec27584cc92e757244b98770af7710ec2a257b9920e1724bdbc71313495ed62c48c92af671fbc4d242e785ce235c354568f8e761b44b4796c690ff249443f56198bde03048ec9618af6319d43f1972aaf5f1d9c3fd86b8af5b044409a51db906a25744b189a526b61c541eb436b8f9a0daa4c2c457130a26ca8ecc1ef02665e127edd1d91fb6476ab0cc74b0e562c24b0c96b304524a4abd5d1371e7e076481657a98e421cd416b44cfaac206c2243c4cb090e133ab96d72d03295e9e01f803b059d5e9605095612f47065408881b4af43071c7aa54c18fca5302baec3532eb95e7e2808450af3b00b40ca579b859e06741be579984a25e5a955c743255553f63f394fcaf2f1ffc4ac57958b12325abc9d0f5212a073c80d5791a94e5dfc98b88d4a047088c16b4f359e6a0764811578fa04e076479c578da26614d4897578b9e62407c0ec9108a3b3476c29a853b23b15e2679d902903b244ca8d2d789234a41a2bc4c1c3037e3daabc3ce052f0d3f6e7ed85331fbd5e1e87f901d03b23cba702ce0520be071c78057858bde03040da5783a12e43fc0e7901caf033e4c7db81d91dd93ac67608e9f03b23ac2bbfc5150c1e12742e5577d838e3bfabbdc2432e6d5de62059313853e4c824dec9bd26264c62857d1af037a42ba93ac7db24e95dde663977399721b1465f57718da233027f9c53b1fe5132625a84c90e6d5dbe33a87f104865252bb6c7f90af9574639d95d0aed30e7447789acaecf1cec36895c912e61dcabb1c71b0e521332bb0c49108a15d7e3aa8772aebb089c1bf575b8dce5d663fb86b8a4eb1d1c93e92750d35384e46c873d0eaa0a2c4c389191b42071c709575780da24f427c57558fae1b9c3585753a36e3f4c29a91b4aea31f942c4880eae9f05bc09a574d80a61194018574984ee0952ba2c6c3198925164a28994ae874ff418551e582d2051a054c0a90136134a8edd1e51fc214dc8ed554daa9a202a21bc4370a4d4cce99987350bb94c6e98d8256a59b4b349758582ae7f1bfc34d561dac3a1bfc93e5739ae52022424982310d355cde3f1874f0d961aa4a15880cae5f132c269804126215cb60148526ae5720cc28a89a2872f1f341cb5275844e49d2b94c6a12c3a08c2b90c9830d5550c69dc85170c1250c44e155058da21f2c39d95c72c6e0c5c4e3950505a15c7e121839b05ce5c7646c88f4ae334e8c4bc8689055e1dcab8bc6c10ee55c56a0580d701464c62b89d6010292058c1c057118bd6176eb8596390bb6177429284ab00615c2e29184a90bb15c0e25280c10e96135221ac02f086a4e6ab7fc34f282d4a4e2839292adc304c40d74651adfe1f142ec432186fa1944167819d0bbd0c7eae39637063e0c844e396e111b2012402282ecadff17742ec87af0a460dfc1119638adc358dc4e393a32b9227144b395c70da21f84b78880b02c25b8447e92b08e33127438c94a6ade31b44b5ed54b2c6d4ef612193bd2d79571e3a8873b2c6e1b44ae3535784864d5cb74c6c527815b9614a87450e6d5b8e2f5943ead8f1f4c36896ba83c31d7c30c80cb03c2211aaf9c51d2be5556e3a5955aabd757ac3b955cd8e7e1f4c36896bb2b9a54029c5c6d107fe5aeca9896368a17142c9c556bd8d864f02aefc34907ce577a635c6d118d55aee1d387e7101925560b08954ac6b0584b1a54d990765362a88c83b2a21064641d81908aef11f42bb401581ce0052451c15b11455a46239971c86e305b41b855a182b256824c2c60f1309530e3f994c2a96f20c4a5b54838cae520aa65c83129954f9641d93e4a4bf20d492f55858fda56129f0c16127c14ad624292b4aceb1624b8546e9850a1ba2aafc70b2abd54663f99518937709cc4dd557d869655f29cdc767273558363a8960ca537056494d4dad809e36b2b15c1592d79589e12f96baabef03ccb724a958e3a2a52acdc2652b3556c613495b0a82717c4a09547f8cae51fa100c6790401381e24b8e068177129c05d558784fa561aaecc1632e5d573e13f96feaa5f097ca97525b8e3a496aae4c73b2b9d56ce38e96c693671d644d955838912560aa96c27b2a5954f6070953caa7703b4a9d54c58c3253124d3c7e9134d26763f4899c85eb09d417a498d906a2632ad6c2732bb1569e07996e8ab2b121cb1355938922598245bc7fb116d51de3ed9476ab1f12249ee52df84064b7a96bc48725ad) (ReplayFast.packedGroup 6 0x15c665988030ae2218a621d8ab2e7115c6621983b31521f9c3e693d9307662a46218515106616e43f387cd174e2d741d3834707fe6114c2089c5195623cc4b389a50ec61b94c1c839b2ea2395411d8c870d7215c49bd53d9974e2d746538347308a19ccc1f4c81853e1d9419b93d90e86514c9b38c80b15b52943a397c12e7260543b498abafc200c2c1dc80310c62744a2987c329120a7c19b876527b260eaa5bd4b70b8960ee14f883b0e862a7c986983ab153310c4e8834f07be05e42dc87e708024f14421989b93864c5cbbf8c4aae731d1cc0a97392f8201cc018582b90061604992982b190d600e655839b0d821ffcc014c819076514c3e1983a9887200c4e8989b0b02629c64d8c810b1262a45cd83a72ea226b44df9309188562a664094c9295e2d5c99283ff2951629e4e8818f07be1f14a34589bb1363262c22c3ff3089626eadd89d0954b2a9455396131935620619798a6abdb1f843e6989aaabf6204b1b54d78a3a535a1b5c3a707ea0d2c3f088352bda557c1b54b15962a241ac4ec3f5069617642ef85f102f2627442158a58a5658dac4fc28d2b09619614683e72b0957be289988f138a25244b395eeb02f05a4ab357218c2e54624e8cbe913a20fcc60e55ef8fce1624ba883910aa9549633a952492975c844a54bc988022f22a92c6cb302d27464e88c1c99530a2ca924b5faac24b0c2694ae999522fa24e8d5ef314a20d44018be90fce619465989d1190e160458a89c524a64d824e8d86519662a8c401886317d227446548b170bda2ba24e8d86517d262946598cab0eae2d7c40189d110c532b60bc95b89953312c3ae8b5f8a3a0a3458cd86b13512c563e6989e95d3529419e97a70e8a1d8c41c80c12e0651ac930899b2b2a1e2cad686ba93a317b44e849d3a5320c324e8c51d13a20cf49b997a70e8a20e4a35987928be49a43be85f102f20a241eb890926b6260c4e59361154e32b45af92612dd232a24e8c8391632274c4e88b150eae4c74a2f89c302f206340c4927113522634985828915d21d94955586597d221642f6883510066214643858130ca22dc2f887a6b14f0a54ae958a586962fa2b35d66b07ad57be5f495ef193230743f387cd313632cac50d361308e271438589a4abdf2fa49eb98a1193230743f387cd2bde1f9cc528b170a2a1f343f389a5120e5294a778b5cb14b14543e689a5120e628e14689aaabdf19d465588b70be26252297c52f0da257bcae458a186963072c4fc5130b1239444d2589da4e60f5ac4dc6113129235e46b82ecb13309e412c589784861aa2c4ac3f3069620d428a81833122172cc49c7170e264a2c4d547a78696162428987e70f9a0fcca618e510f4d62461f9834b0306476a353c6cb0d4d623e3f09338a77321bc9dc5847906620fc4e298471385605e3e68513302d62362019300acf30d24146821507aa59e41b657ed87f6577a2a1c5890a261f344a189672fda150aaaec3f90ebe0a3caae57edafda49e2c45c31d0ee562264d2895d0b854f0e2a093c30b8514ae36886730fc220c43e689c7138a4e8c4b3852b1349621e48189749c270c7470957b7830620d4a7791db120e5edc2e55885ac0a1ca43715883838e3d92c40c9c324e2577ac3fc76510721d0cb7657e3893a5f8ac3ec749070d61ee39582d4b0f317b4a0058778c56176ac3ad74d30e7113421c43af8f9a16541d7880eb0e3063425585e0b0df1d7430c883eb0db0cbc16a956129d54dce19e874526e60a54c2b586b82f2517ac34c7570d554fb626a93ed13355a1ea5295b4a86f020ca1b54f18afa5a1c2c1544b8fca1624289894912ce154ca2592788a53259c3e687e30d9653c4294880ab0cf17b4b815865995e312c64383971955618e48194e8ae7f06bc0da809b03295ce611897392e7d57de13a95f6b0c309d41a1585f8f5a19ec960837eb0bb0a341fb831d294d4bce97997ccb0b755841875859938a25c2c2bd56105a961563fe87c6952b19fc340934b152a58e2c29c51d0c421782c28c03f007a0e12c27c76b2c0b1ff4b02584da1da41340df8f54a9b31ffca6c584b83061844a7a85c4b09318349f85847934a534698b94d0b08b1d7c98058438da25724299880aa55b20e43b292acabdb241c4e295ecb0834c74bd889c2aabf1c54aaf583fae56270ac1ec18329ea5f32c1dc765266160e69e28cb2adcb1d94b725837892216dac1ac7af0b0560ce06081b0b063063ca57582f894a17b4371582d974e53f45f457cb8dca1e4ab76c4a50bda517c9a585230a4a5f2c39b552980fa010401d80772dda54a2c15c58929514d8e9b194e4b0530d3cc0d58279ee641c40df9114b04b0cc4c11c29524d160861a7829918ba4bc4111930cb03f5d34b0f528189de17d4940980eb03b5ea426a581b8816501aaf1c7e72bc5603e2f2980eb0331d9c35b58178fca54fc93c5815808200fc350581382d2160ac08c1330355603e2fa93f0b01b0b3c0d4837cad1f1d54b47580b8a4a517aa60c5132981602625284d2b00f1f9c5e75805831e06c2aa8c4a52aa1600e11d8958a9e319d4a785801afda14f22b7c05327c615bc090579f89a65e7c26a57ff8e5a1f1abfec7f90fb20d3c9f294bcaff70d4c3e357f98cae5542bd9c5132f655fde275866eafeb5fd4327865b220d5fd6884866524155fce3a384d0afe31a1422241ad8076))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c58895cb051a1cf44d48179036202e493a86c10ee213acbae89e9096a089cab745dd90c232821b5c83d035a600caf985dd10c257bc1fa9637138a1d443f387cd284a2e5c1b583e7161e50f4a6355ef87ea0d2c41887e70f9a2efc64983a70a265d444d789ad134626fc38593008bbb600c41e85dd0359531e1a58831298d53f6209975c8bbb57cc1fa8861284a324c1a598a5191a29e453b85dd2af22c3a2eec1f50bd60fd44309425192658dc4e28967138e25e41a598a5191a1f6c3a88a7914ee1f9c3e6828d0e7a26a40bc94fd2bea1774b8886c10e42089c34d54fd83ea17ac4308c930ea20a344d48179036206bc53c8a770cae4b262528747017e5d7426683b9089e4b22a63d4032c1e14440bc89a50e2a26a2a1ec5eb0cae51aa1afc75f06bd5096200980a982b1d443f384012c6e5af44e389c50d821b2c46c893511e6327c1cd87ff0476311c35c937b0c321da42298b59019613a427387170ede529a0d6c1ad30062184a128c2f184e305460c86092bde602a60acc15301657bc3098c08a84b60ec0d69803185e4f4443081f5184e306c3f39637138e4e8c4e2896713864c5ca1e8c210a2a23cc49a87510f9a1844a128b81074e0d1cb5d94fd2fa60e6c1ce86c10e26309411d85cb26f6072ca638c0aa87b5a3cc248c0aa84b18442f78a3b147e58dc4e19317138a259c4e38979126a1d443f387cd0e8e55e43ed8afd0e7a5094afa86c10d961a6c61282270ffe50f46058453093a5dfc271817909d606bc569813113d150963ed87470bde28ec51f963713864c5c3e6865718162b4cbbf8179035e04c493a89e90d820d4411394252d7957d640587710b0a5fdaa84d3e3262261d40185259863a5422569c0b9094e134a4f4c7472622603401841adb00606b4c16454391a20af21f1c7e7074e0d1cbb441ad90c2063c2f581f5035a06bc1f0943f07c64964afa812300ea008c0288053306252f425294690be2195c1f787230e561ebc3db84cd0d7e1144569854312e229f452983971595150e4e389c51306150c4f4989714e12b4e569980b14e52676365899cb05b60b4c1dc401185d60b6c01982d185d5d763ed95cb0e8e134c26680b9089a5d74018583388824e52c16d80b305757cc60c580d889a1332c01c4b317d15f3e28e9878af73032ca6f550b874e542abc8c5d70321579e145831d0579535e33e94d695d31da4af349eb86960f5a259cae90966101c6598ae90966101c401886313d614544198ae9096610143f383ef0f9a55c454f97b92f222d7458b9845138e271447989672f9e329cc068ba7305a0e9c1a396bb0cea600ac06caa3069e1f6ca6c8cab1952312abe7cb5d051620cc339873f2fc6312abdcc17916ba626cc225721869e5f3ab47c7cd30852d5e25285ed11410f8e0c781ad035e0f8c552c0212d1d27ae57484b3080e2a944f585ed193127ae57484b3080a1f9c4f59845138a2524b908c872b7632624f5c9ed13d650fc5ab566b869620cc0c198912f7259aab8cc119029559463399650aa536244be64ae995d230743f387cd312a183c6254ae999321f9c25987cd10062ba4a948409183a2d7441a980d0b02321c2898589027a5c6420c8c42aed35da4ba8580db05e54a2bdec729061d5e4664384b307de5ef4c065529af222ba65748859305e32bc40185810966102458b8b5d2a52321ac12c41720a16036b908c8695d312cc1f78c1d162e32cc5748c8730175c84bdec61712926162190d80d064125ce3688972a5cf4b9c9305791896652942065719869605e4992898d1abe4a2aa94c589027a0c74a9455d182964c94c055529882e214482893252ae9538e36897188ae312942f694370ae21032a1bc7432a51310e2f6983293a31d8ca2546e38bda1294c1286e3081915c63a1876510725bb40c681890eca20e498592ab053a61da259cbe913a2310ca2a8571174e0e9ca3087b910b232bc3e684b3116e538c655977b16b94d6638d97bca69f1dac9ac44b393a2310c2b894610f724d3ca1b948906ae49940c595d113a2518442c87b128aa0a64a44880301824bc43a5955b007e5e44259884d11b912ce98684b300ea5872bc8d32f06761d2c06088592f221ca4bdecb0909aa123c287579185324bc401f80c1265e51841ab87c328aa52249828421261a06d4b47c0710269574614c87670c4a607c01f92f0a86f2744621926503164d3c2b8946110b20d5c14c948910061dac197830d06225584a1b9299059d50de3b5832f06225e9c312986d27fa5d343a49436a69f27449a78c43b0765ef44e888032ba25a3cbc8874729124c841ef872b054a1ec43dc835718855e46c53983b02f22c5c5ae8c99195e0c7414583fd2f22312ab47d5d130765ef458b8b5d194e32bc5d3831d2d1d5746c1d97bd13a252242b887e70f9a200cc0d83e10f621ee41ab818b315a32bc58b8ca7174e0e9c10a95d0af7b2744c1894af02f25ef4c1f89d1069e61442b88aa330561ff4a70583f93a253245ae582b87fa60aac1dc8590ae15ef64e892cf0e5653242b887e70f521f6c42c88530be22d7465787551932145458b873d063a5ef42f1983aaf7b14543aa873d063a5ef4c1dc5c512be25e43b986d1194d5ef639a87230f9a329cbb385332f795ce603f834298876054be08c42a96f4c5c28a85c90e265caa9ecc611296d3956281844b0999) (q (ReplayFast.packedGroup 6 0x6b43f3883516b231843e693a10d820d7c64e867330da5ba44d28ca1193e551c6419797188e08ec4dc435f87423184a128c8307ea270c93883a106be610c3ed87e7035a27144b38c6127421b043a3869b0b8256b45ac875f0696146c14683d711e6271c46c862f107a200c4319797193e090ca5945c186960fd44e192710a360a341eb95df138a259c4e383a106be06b43f38835135619cc3e5986d0e7e26944ee95471412629c2e097f7130d28263e58683150e2a2c6508765066e1d0c6308c830b224e8440786c10d8a0e8c3c98c9f0a061424a6392c1049e525a4eec9c324e20f5c4e38835173e1704bb4898693570d2c1fa89c324e2146c14683d702f20e841af81ad0fce26ac4e19271138a259c5438a8b3086327463087db0e8e1f342c893a1101e1b041d194290d36572c116822724ea4c4405c82a10156033c04581ed3021146e1af81ad07422c44c538b0a87431f9c1d0930107ea270c938835f074261040bc81ad0c5e17b4252883d11410ea62778774874306b4c1688350696271428d86730fce1f2c4d2851107ea23cc1d08839035a18bc1d48765066e17b4252945f313a50dc0c681890512592c95543a98a220d7c0d683f50fce0d2c2f684a5313a0a344ee8b23314a0ea24c8c7510ee1146e4e1927110720d7c0d6862f07ea20f41a585ed094a146c3b288a102f20f5c144828d255619ec58d43d1856657c21afc35f0f961f34638835f0f9e1f343e48749302a28245c7435f87a220e40d6862f0fce5294980835f0bda03043a584a52e0651ac247966108a210c4c4e828924d21cdc19e88cb86764d621afd4a507a206b43f389c512ce232c1af94bb28ee1b04020880b0b2228221afd4a507a22cc45c7835f02f256e4ab748cb938a259c0d687e7074e203c2c8858d169e317c656835e87a306b41e887c90f961f343e78c610bee4d844e19271294a232c3a4981513222826533957893230d2ca778b3091970d2ca778b608e2b52ec360880b0b2231822ded3c726c10f460d687e7294a232c4e289c312ce4c5c93883d1132216f438a499187a21f9c0d694a51196270c9389317138a259c4e3898301820fd41a588350b7a32745ac8c610ce65ba42c898a5134a327c4058ca12a8e1b044cd8c832b5a5e5a2ded4ab03590f463f381ad294a232c4e19271138a259c1e885bd0e2b2a1c5458c612af216449318b9e8b7b06b41a598a729de2d3a1e8c5e30fce06b4a5288cb138649c44e280c10c5e0fd441e834b106a0f2438a87090e0a0f5c4d285bd193a2d6414893c519420cf49348c4707a255da38ac5e30fce06b4a5288cb138e4e8c4e1874b01820fd438a8c9d16b219cc14898a11942126c9f648cba6c261142fb8b588e2b49c41fa834b0a360cf493482891355146e0d6862f0a3516663b197ca8a3720f428cc80310c50f460658629081a4fe47ba4291ac6e27144b395d70c7a57e20d6c1ad0966319a0d6c1ad03060a42149c49d186d0a460d683f5315a58dc4e19271262e271c4bc875106960f5c14487090e2e557c14887970f961f3c2e5860d189e26449c44291aabe0d2c1fa98ad2c6e270c93883d7051a0a4414987150e120f441af92c9035a1f9c4e288f30742259c41a89a50a36146428b8a09074e5aecbe9839d0736203c36e86db02aa091c2cc895711952826b1b89c727460fb4488938310d2574c01c86c11411557ec5692c92abd574eb1b89c512ce271c4bc87510fce1dc440596bd09020eac2cc555f86960fd4b1b89c324e20f5c1468b0aa59357b40d643a18092011c1d04991a9765774ae941ad879206b40fa98ad18c24b24585955f2bf62e3c58583f52c6e270c93889c727460d2c1af83d107ae2d3c1f6870905226204488899118e1557e0fa83f52c6e270c93889c512ce23cc3f3834b074e1f3cb6397d3073631c463b823b0e92557cafdc1791885557e1fa834b06be0f5c5a78289065e1da4c2b52c9879206b463085eb14c6299c0fa83f5315a58dc4e389790ea20a34aaf873d30da26a45c78c7102f206c40d78131259202e4afd9274932322ec3e595c70da2264434455058e965412a7dd4fb0b952bb609e8aeca6030fd49e09300b15f21846335857b0ae0c3ac56d8ad2bda0f240d698ad98ce218463d58a3938649c4c5158ab8696628ac36c7cb07ea58dc4e19271138e1d4439e986cb1531ca426a58a78fce1f34c3a58a1906a1d7c1478986b12b1f3cb5d5877906a0a3439e898687530fd4b1b89c7274627143f3834b106a19cc3e595c72de2575cae489a501da0eac1d484f3085250bac3ac34b106a17942fb8515314161b6a71957cabf31f2cafc5859abbe2782c21cb112bbe2e7ac20c34b07ae2634c1fc28d15d560ee09e8b0eb05b18149b0580da6b6272c48589610a2e1824423870f0b955fde3ae8c36825751e4095469783f21a5c10d4a09806e282434594bb15655da63ae8b84ac1f1804afac4ef0c8957be3ae860d108d184e3ae8613108d4f063af93c086df0dbc914556fa84a2e5aa63c7ff0ed21ae2a2ec08100fe0f1aa1ed425161d4f063ae8b4c982b0dd40da45dd8ee61dc4a2e880a896b0444ba7436b8cea4b149e041ad907a600c0d6836b096a509464144b590c212d4650834b0f9a2e7c1d38c14896b0fd41a587cd0bba629464e81f50fb62a2c54383f52c6e271c4bc8751069630542f787472af2) (ReplayFast.packedGroup 6 0x32344d789ad0e8e49c447795df073a60ec06092e7119649822b8c5190b82216c25985e50a52146c5cf857119051e9e2c888350bfe04f43d38b1590a2422a4b7c3e7165117060d68529192e146c5e2857187e60f8e09e83e28a3715c440185290b02146c41a85c11c26170458a85292ba215c42598591100616042ff813d2115170628d88590a3215c425985910a521f9c1a5883514f229dc649852f191a1f6cabc8747161e1cf461f84ef12de32442e086c119592c5628d88590a3215c425985e50b22200c29485810fce0d2c41a8c8315162a1c65095250a5e327c64e87670ff655e4ada873d162a17c4a258999188e236c36086b72876535258ac7fb28f622dc5ac8417063a17fc8e1457190b6146e0d68529162a325c28d880310c606b457288030b0212cc41a83c90ae217fc3d34b15835a20d41a587e70a3214a464b858910c233242978cbd15ca2b8428d85e3094a55e459483f3051a2c542f886530cae53f43d34b158e8e1f6c2c48513106a61e4aba85db0f8a14940bc818d044e553493a83d708265cd458a45bd8412096a28ccb330966164440185290b0216f428985150a22146464185ed30f221441f9922294131874c3c45c18ff66064a1d927c8b7b146442c85190a521f344018a09166612cc2c085bd1b12357c2e04d898fce0d2c41a8b97074e203c4d789a31c4e104c6c44d5f9b1221446dd45bd94122ccc25988030a5216042de8d5f0a3220d46dd8e138be221443d34dbb8bfe3a226afcb33096617063e687e7069620d484445bd9412200c2948b330b0212cc28c87cd0fce0d2c41a8c930b7a32343ed85c10cea1c4c7428c911abe26d44d789b7128221c429e843b28ee2c3c6dd85f10c8a13bc61f4dbb8ff622dca3d83ef082e10647098b529abf19d464887fb0ece1f9c407880b07461b04ae586b91abe0df4ad684091b130fcc7284d5f834a067c0998dbb1b12051c0db8d5e8b831f342de8c8d0fb61d1c2e04bad8d961b145d64b3390b61462504c5190b224d824eec183172514660d685290a32144c64b45198a3227745998715141217b49314a098f9a06b45048ca4a4c7200c294862f0b021f343f3834b106a3a14844c9a3128e2d7e2ff94c2966706b42948c9693bb164438ac861300517062c887cd1346170228cc7150a31155e02580470aad1c5638a85292ba212942f587cd035a1f9c1a5883519922b845728c970a2616241f9813d0b7a0f8c8389089197a2f1420986672eb91c563e681ad0fce329428a89dc8dc71d4c62c45298a5260bc3718b33035a14a443084b30e8612942f18c5915ca16443e683f316be50dc19e871525ce32f25afc1ad166614a443084b315ca2b8428e945f031a062498581790bc60fcc2528c5910721f343f3834b106a2d7c65e871516520a3439f83d71212241c9d196510d821b1466287630ffe1adcbcb92ab04125d3238ac33d28a249a4a5292630f160a245b897970ec2032c38a8cc48dc72ccc43084b30b221b8c9e3942b0f9a50de0d687e7178a2ca41d383f328ca577aa15d3ed16661d04294833d25cf5e9c41c85ed25cd4fb60d68ae4a78f2ccc371886109662ccc3a087db302a14a428e81ad0fce0d2c1f98b5f95ca517cabc8179031a06245949275051a1b041eb946327411b8e599886109662ccc29485ed094a50dc294851d30f217c42f6926b031206340bc8b330e8612942c881ad0fce0d2c1e48ae5197a4c2c1f986e316520a341eb89071216259c43893a10c8a1b0436284eb198a13343b187ff2b2a1ada371c5ed18b214743a1926b094a2d7c41c96e50dc62dc40658f72a78b1b9434e45dd90ca17729d9c08328e532b665693a096672ccc28c538992f2236a980c73b25931b44afc8cadabd2236a599d5f30a5125be3a786cb2591236e3a984ef0ee1235e1f88b328a53146c42c85288e2b090c46b96e88a53146c65687fd0fce328442d84b30a522d641f8828f0eaa26ac64f8c4709de180c06587150d824e844da893512f2139438387708e2b1d9c35c98190476114c17684e726be236a294c51b195a216c25985910e2a32843fe87e7069620d4204947b188e1d4c27783f3294a2c4439e8529193e25bc9808ae892df118c2b9856120de486c28781f101ea444c0df8f708a5f1f3429785bc8a531b2c29489990ee11c569c484b30b22146c65687fd19421c545ac83f1051e26ac64f8767188e1d54277860301964ecc322823b12de1afc49a9522a767180c065864505da234c4b449ab8fce1b2cc4b896ba8564e8238ac51b195a26ac64e85910ffa1f343f3834b081251ec9d985f112de25b44b58c4707e624d44b392710ea613bc9d0880f0d821b2c1d38c9f173e606438a84530ae6158458884e720de0a340e583d69357164428d8cad0f9a1f9c368873b2bf226d44d789b7274625e493888710d1208449d98b590eaa26ac3b994e3062e2c4406082cea7671ff4a3d85f12bea311a9c4c85b0a3532b665685e526c3216cc0153018d824b26b0193a0a4c7529406095ad133532b628a87cd14131f9c4ee451b835a146c65249dd87e659aa4d5c34b2765146e3e681ad0fce146c62c45c1910226bc49f9801274116f6339953f2bf10f3e14783ce8a371454a9443a1a4e24c5ca7d435f8b1a317a0d6c1ad074216f41af83f50696628c28d435f8b820d2c28d828d138a259c4e389830742))) (q (ReplayFast.packedGroup 6 0x53ca8edc1a1099925de146897687a70a341fd83d2920b0a3cbf1479fa3b6172a198c7d9120a0cc442c8cca86631f649568b6d08061f643cf833116491e7e3ec8c5718fa54fc651879f18565bfc0bc95ed2efd0cc63ec8c572a7e328c9568b6d066220c44d586730e7e5f8c4e395e8aa7f1f643cf954d18551e7e3ec92ad16da31f4ab68ca30c22060caee94f70f3e53bc48589612a7d57763ec8c7d13864c5ca9f556d8fb20cc49568b6d0f5e61acc3c85f12ada53dc4e19271131a2ffaab6c79f07ae4d6c4e594f2a88b271ca7954238c1a4caa977d35b13964caa956c7af0fb24ab46158c7d0662315caee8ca330d60fec977935b139657a2977c7d907ae0d2c5ff52ad853e24143b287d918fa1eb47138c5719461d7424e851525dd0cc63ec8c7d05121c4438b92ad194614541988b25051a0a2c6158b6d25df508ca5e83ef02f22ffc30885cb0fda55b2198c9050fb24bbc5b68331051249a2977c7d9051e30acb7f817918fa4ab465185150e2e18442e58961139253ca956c7d9255a30ac3d8828928894ab63ec89050f5a0a3c1468b6d255a2c924a5c94b0ab14a2e418834b25164bbaafac32f059d24163ec8ad715b657d448296131855551e2c38c94920b57d448296190fb21d443d7945f02f2551cb25c9a917fd57d6afa87d91945587e0bc926aac331f6466356038fda61d2afac7d92bea31f2afdc19d09a557d648289ab0ce61f643d88cc718ae1cecaee8c2b29922db43a98831080657b4bbf81792dfe4c645928289063a1c62af6c961139257a6a628bfeabbb1834c1e54998ea221129a7c28b063a2462979c5130b0e5262482d5dd135619cc3ec87c90f5e31f466392f319462824658934f18ae180c48294c9309e30ac64a85130b0e2ffca4cc835069604f43f99498920b1f643d78b6d120a51a461549058fb2315c3d783f7120a2ffa9a7c7d90f5e4bcc65183ef080e10246158b6d17fe315c482c34b051e28246588603019661e4a2f862102f2325409e8904a5e726ac39d87d918fa19cc4198c570ea61274af48b6d269e101c615828f25e54d3e39d8673269e216c65849858fde26129a7c753269d57a63a9885b081232c49a7c4ef269d57763ec8ccaa69f20cc24e980f0bea257c49a898709ca0a2406192cf18560a3c1468b6d269e2c92aeac7651c4d574e3af988cab6f1d2cadb54df92be24d4a6f55b7ac3260826c4c04b00923622ad4c1970845561e01a80390a8d55363d79468aa4b191c322815d01d65beaa60c407306132e620392cf0e56214a646d83110a22ae63d887af031e4c6439a85e0956f13ac3a18792956715942c049ab8fb61f646388cbb1356561c5b049ab8fb626ac65b8ab3197a1ea463887d919762adc42c8cb905b65534a92980315721644ad48581191a56dca6092792ea21b041d186b92ba65764ad6837caba741bc1fe8bf0ab6f04f45f855a9ac0a313c64e84ef301e4fdca4554c1936a26b449a892d29823234b028c4f193a13bca4549ab8fb61f6465d8c712a4a600c5598cbd10b232e44d58bf0aa9b1f6c5598cbd18e21f6465d8ab710b232e455c872b109a1d9c3b592cf196e1bdc5b08c210d960fdc9154ab98fb61f6465d8c712a4a600c3018c4e956f101caa64ab38fb2549441e88630fb61f6465d8c712a4a600c3f086052b522d84a7b89c512ce4e843e48591101e09c44e4887113864c5c3af8ab3156e1db45f884b307563084adb95c10c8a07a4241806d127a2ae464e980f09f52ae663884b318422ae455a9612ab6f2ae455a85e52c263272ad4c7db0fb232ec638958797e212cca648c20aadf03c4068555f8eba183441f5431893a50c2aa8c1792efd54963ed95250fb61f6465d8c710f625544a29954caaa31f6caa88c9d0c221f6465d87e118e21ec43d48b6129ee271c4e18935262e557c6108bf1189e5dfc065817929be505c98c95a308a62c6c395961f195232daaafc7db0fb232ec3f09551193a18445b094f713864c5c63897cd189d55463ed87d9197631c455a8ab92dc6553661084b317e1552e2598c02aa03271c4e293a312ce5402aa3c28f051a2db4a528b24aa7f5dfc62b4c798fc2552cc474c73851a26a2636cc6d18f21b146394c7598d631d2a94cc7b18fa1b44638552590b632f2a91c6cb0d8632eaa80c7e12d1d14062f4955130ce55e428054fd891611aaa7dc7f9105d535e3a895b72671535619e9268a96702fc0d854abaac2502c0d85497804a051aa3bd47b2d6951ce08b946b81420652a32c6192655518e28284caa8631d74a1854378bfa1fac99c542b8fc220fa9f7c3470faa268a9f0c27504120bbc12944e9926a13a29e3c14902861fe4ad753ad8922010402680f326ed4d7e1ab83e48257056c082812aa55705e4a5e52638a2e181c9f75261a72e5aba844c10310f91a5e12f86969cab128c72a4e898f86617a742c47f2fe139463a397c09c4f20e49554e1384e24f822ccc7410b31184e3f586129b7720e4a6b4d898fd261a26afc73f2a0132b6103958696670124ad44a778f96575228cc3b90a31232e36086c50d6e33123d3c73f2a0208549d645c1a6be242a2b8c7fb303114beb10869c8a5312442d9451984fe0df2259c5291006170442d8859096616042b895d10f4e129428c84b30b2220dc28d85e30a521f343f3834b106a29e453b8b9719260fcc1d3852f101e) (q (ReplayFast.packedGroup 6 0x325a465c09706621f8c18f89ab274226d44c196e918050c7e4d583310d8a1b4436080970fb61ebc3d687a919922b8463f8cc511961d8c4ac959513e6600c18f85e30bca32943a18e27094a49ac26a9879017206241048bc6863f0cc404b8c7f13e6078cc0187a913561b4466486c10d8a33144dd8ca518b2180c5b28c9713a225b432284eb063d2d963d7809713560cc43628cc50f52232c63f89f330061b043688cc903c626ec65289590f5a1d8c713820915c22b94a9f4ac5aa9630ba4ddc09718fe316428a87a912b21d8c3e487b10bea603c4ae932d128625a43a185410c8a048c2758793083a0cf44dd49f3866226ac04b86d110c23322465c6c50da233246628763119517763018c48812f0cc43d780970be217744f986052806600a1e6c3cd18492ae65ea81ad181127ce04b8611012e186462345dd812e177404b85f1066218645e881ad1572301238acc0f035a2f622eec6110c3230ca2a2c6110c2e316a295c2bf01ca0aea24fc6670cd644a221fcc0b035a2f5a1e6c1ad17ed0c7e3a187ad0f521d8c4ac8e2727c21e4a175d32d28990a465fd81ad184d07f6c07886f2abd078e2c89802821b1cfc972409785d60cc438a82eb079a1454148831f06621f844d587c903c628f451c8c27311e1cec3a886d1158a14ac63c89c7138a270c2ca93a312f2259c98b95c90d1253942e1843f04d207f404b810d0bb9078e19887e1284a0bac1e6851505220cc40f187e1106226ac339835b0f92271c4e289c3274625e44a189a5262e1514a7285c327e2025c08687070e1e127ca648c550da22b1463c87710ee61a242c980ed09f209b40fe893b117621a410b831d13e50f3618f833103c60bacc0189ab079a3204a1e94c916c950f64d5833105d6078cc01831f079a32043f09425b11e210c20194c916d132066138c1b158a1624c1541298b12144c0944b658662078c1759803135650944e3831f0662078c175980313561f243af89792746320439d86d118f21dcc18e868907460c5c5b282112f365bfaa12c9c512ce2da45ac86d124f257cc5a94c81984e2b3456796e319410a464d5833105d6509418f81e3300620c43398c81079a309c5fd8acd159e53fc4e389c32b6e4c5c591873f18aa1d7424e977f0522261a640c9ab06620baca1281e330060f346405425aa02623a640cbfb19425094af98c928e2b078c38a4b6596222be4af9943c91571d8cbcb86b7047622aa18fc331035a078c175980313560c7c3688b64863f0fec18f8331035a078c17598030fc226ac1ad87c91902271c9d18b650e76571cb7895d72a021a2413380ed156e5fd2640c33103c60bacc01988f16cb21845fd4ab782ba07ac99f83b0879b0cc40f1871505d50c7e19881e305d6600c43089ab06620bac18f8595158a0cc40d68bfa863f26ac19882eb07f606b41ad87c9079a0c7c5fd43cd93560cc41fd81ad2b8e2fea18fc1ad0fc2623c39d8751314a5bc4aeb89c7079a09b495880ed29c60c7c47e88e3064d0bae1758c130662293e0d68bde85d7293c4d58331053251541f7950505d631ea527c33113561f6c3ec8b0b0e7e0bac63d9529311e1d444e389790ee60c74a648b4e85d7078cc57429185124aaa0f1c1e305d60cc44d587e1149e2d3c201829118f653cc4e38ab714ce298c2f188310ce650fc630957116161cfc14597e3186d293ea648ab685d72adca648ab703c62d3ca7989c3262e0bac0bc8a4f031e58fc6304a4f83c630da175cab703c62d3ca7989c7135620c433987b10f5e5bfc98c8b0b05121cfc61b97e328d231820f1c2eb03c62adca6483310fc216444d5835b0f922d9442189c51392250c4b388712b0e4e8440786d70db25494025804913e655ac5274b6588062cf2562c7e1311e54c4afc49b9a45207147c542eb83c62adc2f2954d17cd078e1988591156e1f844d587c929fe27144b393a12bf2203c36086c50746078c2f185e505d6536c19887e10f5e1ea4a348ca10ec6256464086b704762d6462388ab88a655aa175cac7158650fc64f41e386621f243f0859129fe27144b3880f075626ac9d086d90d8a1b5c4e195f9139221c498b89430c8a191cac380eb03c62b145638ac300da24f427d980f2c26327a0f1c7a906621f242c887e1135653fc4e289672bf2270c9d086c1139221c43228647299203ac4a19587101e0eac36c86d711564c5c4e388d916ca603c0f189f113ea584c5ac41e38802032c175823b072a1ae40f1872b25550bae065875d080255ac4dc82eb00960a2cb394b65ab0e293c9bc4ab786621f844d587af0f522d94a7f8401035a27144e189c912ce4c5c438944b0b22602c9d095f9184e306436086c5184a1d8c4ac86b70476302c2298465301e55ac60d8b41066e5e64a7c8ab70c8953e651f8a3b0bc655b2a25c33116ca06b46094bc7ae9a18aa5b2cbdf178e270c98b89c512ce0cc43f089ab0b224e84afc86c5179a57745b2944b0bca53e25b2d5e916ca1d9465f55e98ec61da45b4544b866226ac4b387e127421b1436085912bf21ea45fb97e128961adc5fd8a2717ca2f9c59e846530fe5e64b1c55dd8f520cc45e389c513561f844b385912bf24e8436086c5179a0fec4e388d90ebe0a3c5eb80cb05da08ecaee86b917ed57765fb876317f555b6b1c926a978f0cc43f0884330de0fec5e3553f88ca58e4a2f52ad8c0a) (ReplayFast.packedGroup 6 0x100c0f04bd5821e52fa0f9c05303e52f46078945d08452cee200840316752f1e9a4971d05d92d96c2987292c0924c61f994a8911f059ca87445ba3f63fb429b9204819b01b443d8931111e033422d4b5f85020d0a5a2c0d1284252b2504c1b91ee9269e13d83428e23182428b980d07420f5c4e18711108d260698e8981134d27ce244846a93a3025c41c872d09565fea2f0c8392ffe17824ddc7e9108d26de28a944e935702e426a499f8f42172a37ec67d0cf61bf205ec0bd059d25ae99f81ea92b30fd4b06490d8d7e1ae4219961690d3025cad6825304ee0dfa3edc27f04650a8e1aa82a307c91f667cc81bf1ddd1f267b29101037e418a3cecf5f037e41522e3c44d09a9155ea5c94888a83026c018451ba8b2171a1c4c8392f850cc63d2879d07f224349a34293812e00fc01e8382851330ec9c741298c76486a04bc51b06620a2409485890a261f9404b89ab0f920d6c149880b135a24b42ab860b2922289442d8859300615045fd429393560cc4368851b051204a42c485490fca19cc3ec80970fb61f243058859052621a42299491027a232c4a3967510b6101cb9583890b02527c8374869866226ac3688bfa8a3721a44ac87a9012e25ac3b397e106620a2452696131816146c5eb496b8252025c3d78a0906620a24c0185890a261f944d587c918a21b1440589ad125a2d7c5eb495990d2311a492cfeb0a7647e2482cf3903ae409a434c09710b20cc4144809726c226ac1988289025216243f2930119422b34567961311950e2e44a886900b2049a149c6c10da215c4bb9412986620a241499803012e26ac1ad87c9025212cc5eb84b3144a28a41c5885917f504a619882890526600c04b89ab06b61f240948a29144a21644828bfa82530cc4144809712b204a4492487f8fce1b144b596e88253267c19882890526600c094887f05b6025c3d887a910b232e420394130c425c541fe80cb194217947b9499f812e216462a495986621f9c144829303c6600c43f809713561cec3688755259257e44da89790ee60c74605840728aa2c0a4a0c60f264d04a643f8289012e0cc44d59541114e04a4649885b0e761b443aa840730064e84a2a89b5161e25e4c45487f90fe025c4a0885916d1229e4538be49283025c14483313052249642c88cb97f612cc613487f8512025c19889ab06b61f2443f94c9119628a4512885b300624161c58bd691971cec3f384b310b6600c0f192c9181521fe42d980303c61cec59e887f1699229e2598c1890ff1f9c964481184ce0c9c47088bb10f61b5e003821689db20d4276468988821b5c343438b8c061644368838a8b8b13acbd484d08b2b1d2cc0e44f18a2e060c2e544ed8c1e060c24e89051212257c1a6c4ed29dd0a26144829390b6025a144cc3705260a24609809713561ebc3d4834d28f62d3a1a6cc6714c229940f3987918c1079e30181e68527319c04b833113560a4c6308621186e317c3f2858d2602216463d42938be2319c1448c1314c229944d584f1169e30dc0f3c3f7030612741a681e71212257c14944ed8f4a172a0f3c1e701961d8424e83f7051e20d433988d9126a241408694a705da522c39d826109da59ca278cc670512304c41a8097135619cc3ed87d910b231eca94873b186e12743a988db132e262c1469317093a16e4633968726a90d360c1849d2522229c98b92710527172c3d2934685130a2464680968513025cc1489ab0ce61f6c3ec812918c220cc63d9529169e1cec3aa8407259e51541448b0b063a1dcc4cb829313150c7e07d92a68253216404bc097025231fa155c7e526c907ee06597df0c1e537a086c673021904a618f8097066226ac339835b0f9204a46648ae315be1cec1a693d1194a0aac2c9859511961d4c24e85c512be4e8c4bc89870d121dcc3b881fb04ce13c22e2cca5093a1d4c9e8873b0ce65f7c4ac8533051221fcae444f189e254d2155c5c5012e0d3465293d1135604a4664831f06621f2462c8753093a300c664873b15c22b9433987e70966202c61789b52b6e4e8c4bc898716521a2415587728b8b025c1a68ca515be2b8c0948cc9063e0cc44d5835b0f92600c0f185f90a824e843f388108a8314542fc85e50e7626d44d789b7274625e498b894110e21a1c34485c30b8a1504322864708821c3c08284f503ce1dcc093826728f10d364d58129012e332456f8ae3063e0cc41ad87c90f5e0d34c0181e328d261e461785f10966204662c838b8e76236c2778999133e24944b388710d0e1a24408864b088209a40f381e92df50d3604b831f06621ebcaf99403192e17c42899279135a24b4a618c0283f7099c15581fb042d005e00b838b069904a604b83310f5e04a4a348ac492db0df429ec205054d04a604b8ca51196145409487350e860c7c04b833113561f6c1ad87c90c1e2b8c56f88613006078cc0785e512ba4cb44a1896712d2150429e93a110224fd4091843b08821f9c1d1952509d613441be825d01822d12465c09718b104a63e489ab0662025c18f812910c2232a4accca52f9a5dfc9558c2e91970d6cc0181e315c62b7c62c8ca50c061454c0785e512be257499693a31286259c4b4853d27422044a6a84410fce54945948269274904a63d680970662389c3a687630eca04a4c018cc511962dc2094c097066226ac3d795f3280617c462c8cc50252)))) (q (q (ReplayFast.packedGroup 6 0x1a046b8825b17fa300c6f4966b016e330ca9a40b79ae219ec33e872f02c60fbc9678c030d02096c5fe8de92cd62d8c5b380b7185a59d45b540b78cfa35c4340825b17fa37a4ac380b69bdb2ff43e187ad06fd35c60b183ef17fa1c9439787c30cfa1eb46b8830d25320dfa6bac2b12be135c60b183ef17fa0cbc6b84a1795fe19ec6118bfd0d0208dc50b8b829ae31c9439787c30f5a3a241bf9535061930b6718838f1bf92eee6e88de5071e1b1c6e5416382c6300a565d6d91b552b2633e868104ea095a508cacb1b4d27e66a281cb19f5278e01e86810cfe0284088803092ff0244af846c78cfa1a041d2c27904ad058e4f18c2d12fe38cc5fe87c30f5a0e946a7816317aa0e020b1c16317890e960b18bfd1c321f0c33d867d0d021eb4023839502a637ac12b825b060a4a5c94c825d04f23424701837f1c92037c5088bb317761b1ca04416397fa38644fc867d0d020e940b18deb04ae096c1829297253202146848e031ba65b34a0f8d4f039635e4b218ce10562023caf8416397fa38641ad867b0d020e546a78ac9028602140b182352d492b261ad8bfd1c3219ec33e86810cfe043cb529669046a392404486a508d238e24fcc04f00a255324bfc9f913c61c94397871d0cfa25fcad98b71065e2b24168497f8e5e1f0c4b7945312fe4c624b7cc2f12de2f124fccc2d13c62ff43e187ad06fe27e4149c6810cf61eb45fe87c306fe35d411980890fb654d46f6867d0f5a2ff43e1837f25320e0414987250e5e19fca5495cb16864c2c187830d01422f542348d71267e06dc20c960ca67f35246b586a51ab137b63d68bfd0f860dfc6ba95350cfa4a641c082930e4a1cbc1e48ded02224c2c050830f081a56a26f6cbfd0f861eb41c08bd517fa19f43d687c306fe4a646b887c10306517c6524d7597fa1cbc38e8cc31bda0b526b8cd711a860e546ba4ded8f860a4c3d6933e99870cbc5b849f98cfa4a64392872f0cf61a04039804d13f208cc197830e9597596c6cf4ac9a532616a50bc2151ba1278e661867d0d020b6c12d8ac9048637b420b8c2f1bd6379c39787c32632285c5658cdb0566278a565cdeb17fa37a43e1867b0d021eb4565819d070208dc57b82af1b95285e3e1872f26322ff46f4871d05525acc16a8acb0f861cbc98c8bfd0f5a285c0ce948695970674b514ac9998619f45658ac929523092aa6cd4f072a37aa661cc2d079219f434082db04b6090c2068dec985b19f46624bfdabda104c5fe8c2d2a9a0fc46618decaa9b5534392841d0e5e57b4209830d0cf619f45b58b6716c659d642e86c516dd30b6aa687c30e5e104c933867b0cfa308c61286c518531b0c616885d1851330e33e8cc317fa090c6624bfdaa9a19ec33e8bf317f21b143618c0110ba2ff2b35c3f12cd5330eaa68725083a1cbcaf68413061a19ec33e8b6b16ce2d8c42e86c5198559ae6128243168555363e1872f0826499c392841d2bda0c34aa68dfd1c92385c72d82df16862cfc1e583991b2e599ea0e8d6a958b2b1463f4b6b8cf619f45b38b6b0d862d8a661ccc31802090c5b75651adbe3502b0cd6191cd55836b068db2aa7354e424284831ced54e6a9c8e8eac7f11e423b8e8eac333a0c3528df2ac1b367c3528dc6ac1711fc2428e60abf3375cb778deeabdb19f43409622abd319f433f8468abbb39743428dd8abaf0acc15a8dceab933394675853719a1561e5178acb048627e2ab6d6671a4555ae3428ddcaad352446e35403a806383aa54c72f0f8652a246bc8d717055536414867d0d020a1412b87250e5e19ec37b841d10c2104c1868c690cf619f465e8cc51806332c5b8887f18fd552e6af98872bbd550614292c8aa7f0a0c37e55358cf61a049d255299b460abc6d44c5d8e4a1c744148792942f1c9439687c30e3a2e0c50b8c5d15ed27deb3085ef26a925fe4fb89f912fd54966b581b71b2d279666b8da3056236624f1c9e513c625faa82c2d5046553fe6a18cf9037e35b2a7ccd991b4e0d846d454f389321bf2a71c275131153866ff8dd10562337aa6fc26904da373aa6dc7b50f5a1e2c41754c38cfa19fc2b4846aa97f372c3428deea95b173c31454a992fe4c62a48d6771b31516671d8da8a89f5d1465e40b78f860a4c397867b0e3a1a043d6837f2b961f6c98580b705a951369348236977719ec33e8bbaa8970d94ad0543d8f861eb41c0542b806e09a49ca49ab8e5a1c744d5542586ca37725ddcbb30d862eea629c74f0ea6314aa01cd290a6e38229f0c1a709994e9613d8232a71f371cb628da2a6cb0d243e9828d042a4f4c9dd8368a6c3377c3428e62a6ab1cb438e848f09a549866d78ce51afe038c0ab9260a67f572c05b930aa65b376473a86851cb94c9e08b96d4a2b30d8c1b29158a6030d1c1cd52e5a7664b3624a850e98d331a465852c9892e1bf2955c09730a25382634d80318d1142e24a850b0b6d4a46c018cb0a50b1f842fb85e50f9a078c175960aa47b078c40751fba48e3e2c26e923ca3f31474a00511f8ffa14746194feb80e201d442a85b69f331f8c9424f5f8eba50aa777c07100ea16da646c07100ea200c2db4c818ece1fecbf04c5b837e447c26e9126989344dc35291208dd71bacbf5437789160ddcab44c33809e014c2c14c0f8f724b32604d75b0e921b9cad69334980b18dc8884bd987f653dc939934683c3) (q (ReplayFast.packedGroup 6 0x5c470f8159006a1ed4392871d0f5a4d040258049008a39746f78d0d07620224245848d13123984734882f05ee202470487930ede331a1d8c035020e397c08481711c3e05649a0804b2bd23972084c471090211d46118e60820f05c41d881071afe04140b88e1f0212056401a867f081e049c44b88e30ce236bc47d8e0901d206f40db81b91cca355c686958327f203d40698e5d05b60094025832b02864bac9a0876d2c8258fa47dc17102462ff40838d7f020a387c0ac840f024e226447f8897117a042433e83b717062b2473495f90f221b44b3f4671884219c244fc2b111c119c670488fb1bae041c6bf810502e2387c0ac840f024e226447f8897117a0424338889f055e38da44fc67b0cfa2bc4579952f113e37bc3638e688ce323ec338489f82e2387c0ac889e91f7041c6bf810502e2387c0ac840f024e226447f81230cf62ff41c38e091bde4ac41c784191c95238604880e5015d103e0b883ed1c3d041e0838daf0e5a1c74207868983361352207c107033236ba083c10701ba36b2083c1711c3e042408383ed86c638da084c67b0cfa0974138826d1cd238243c784970df5041e0b88e1f02b2041c6b88e4b03d6042448888e1081e105c6eb8e091c6e0abc1f646718e5e1c74168440f82e2048c33d868117fa38242078237070e0aa492d8def064e0b6c17094211a19103e0b883b1824650f2084c1711c3e056447d8895076e049c096859102063984b798d56820f05c470f8ccd0ce222c42078dd702120d6c083410982e2387c0918bfd1c1209b40ac80350cf619f4340867f2cd208d473480890d5a30b2083c1711c3e048c3388ccd081e375c5fe8e0904da22c447d88af1126056401a8127025a0edc1d880050206042408387e70f9a21ec6ab89a30b2630a44d7880a881f22c447d88af1172224c0ac803504d20d9494d8127076e0ec400280110212041c3f387cd10f6085c10d88810e7e25d4344417195fe05c42078daf0826392c6b8c1c51b59103e6b88e0902e22bfc207937f033238dc67282b301ca02bc0478dada58634326b8c171081e224c33d86811ae2339401d809b2a5a375c71b8367033236bc0ab81270202040c985804f1aad35c6207937f1ae236b4686808f015e0aa4a9a8e331bad36b66b88dad081e4a746eb841b1b5e055cabd8e33856a38da6b8c0e31ae136b61ad967b1d112d8e17d942082e336b46d7840f26fe35fc0b88ce516c6106c7044b6381ca2d8cb564dad9afe055c6d641719afe38cc9308e0902e236b671b8105081e224c093835b06ce59ec6eb417182e22bfc07d803b081e22e40ad814f1cc2355c24a92b31b5a37bc13e8dd71c6e0abcb13526195fe00ec082840f11260a04930812702b6053c7308d57092a36b2930c6810cf654b4744cdd706ce38da719cdaf1afe37b6ab081b91a192bfe01a95ed1bde012470c8aff1c1209847198daf02ae3a2416d82e11a1a5ad494b8e332bda37bc57f8e0904c201246f6803519ca2d8c930529795fe3824af68def006a012470c82611c6636bc0ab8e8905c2343416d940a9d13397c7448ded281138ce57f8e09081e38649bf872d0e3a38cc9f08ce49c6702cc5b1c67b0d020aa415895551bad2bfe20788b92bda37bc70c937f16c6343457f8ce5011e02bc15495351c66375a57fc6810cf654b46eb840f112638dc1b3872d0e3a13340d081a71afe36bc0828afe96c7103c70c8893009a4a746eb8b631b5e055c94b803b01324c2c0808e3727cf0d9c0935297abda37bc20788b91c324a7494b8dd6a53b0134140840f26fe19ec340803f2cf608cca96835b05523394abd96ad029e35fc9938d5696c7103c45c95ed1bde375c5b1929799ca38ce71b82b52c4d386672f80e701d633945b18dae9bdb11c470c440fabda103a6b8c41b1b5d30b62348e5c881f37bc2078d57029e30b402480351ae2020c06c88771c3203d407e8dec9c3319ec33e8e331cbd35c62078d570e4a1cbc20e8e191a1a35c4725830d039a50846bf4e1983ae35c4725440f9c32392c94b840f1c114a5e70c8e4b253a03a494b529d9bde098470c8e4b009200d49f3941f253a21daa0fcc29105239a29f3ce191c9637bc02480350cf619f494e887708e230a41bc8e68a53b055c94bc4111b5d38ce240969f1cc220b41bc4e199bde38646f788df083a38241308e331cbe03b41958e898cf619f43b6876f1cd220a437b4e339bde10747048261009200d433e929d1cd230a4744887701d238ca744c1571c67107c6d74e1985be1074704446f8ae611ba616c26104ca38246168e689ae335c42088ded9a1a06fc6d74d71882236bc0db93fd1afd330e024826510ed30b633d867d10525ae2614c4712c1611e4611d4c31cb92ff63e187ad070255625ddc10327cd2e0e4018b6b8cf619f4b5c4b6788e254fcb4f4b638e5a1c749f04aff82ae049a50bc0dd01d234124fcc27925910a4e36286c3198d058e4fc81b7037233da05bc16318062d8c05b83ef0e5e1c741f983fd16860a4c50b832f05a1285e0b183ef016e2d8c60183fd07e62d0c149867d184a2e0c33d8b6717fa2bfc50b8215074e30a45dd4b6787e6308a5b1c16307de1cbc3e1926685271c94397867d2532556418640b79ae219f4340825b02c6300c05b838f072235240278b6305262d9a5b1cc0307fa058a05bcded0e5e058c1f792cf0cfa) (ReplayFast.packedGroup 6 0x40404c80ef1a4635141cc95971b5222449f3459f9b8e19c46cc826b006e36dc2418b492682254c43d893b098e564c6df8d23090619ec33e8dbd0c7a14d427f8c6b0b3d2d2633d804b165f56546d94b01ab2636f24b9cda71b8e1ed43d68585101220bc4b946719b8e19c46d382710b7636dc24187b50cf61a043d695931b7a20bc0b0880912e654b4a9a8cd7055256540738db3009649ba4b9c7250e3a4e3c3c98cc68ce3371c2dd8db70cf61a0413e967b2d2e08cc1ad8d232b2636f40ad8973098e00d415484830e5e1c7466b82d501ce55ec66186711b3d25ce39694508cab19f45de96a08823068c2694095820e025420881f5020e5984247867d25ae19fc33d97650caa0224ac980c315e61ed4392871d0f5a107c41783ad0e4a1cbc33d867d0d02108420c943d062208d4b6696a105262ed45db8b2f174a13bc3aa873b12e51b2613082b305c257c232ace8309ba39d22f3c3952b41104633e92d71b6613745804095820e19f4208809525ae36ca04ac1070b76041c57d8af316921cb43e0867b0cfa153473a8d35012a069c0cc85df1b02313c62880350906038402286c30d924de40a7815b1ab239b40e98e710caa179a04ac54d1cea2d2424180e101292d2633e8b47a5ae39aa208c10708222d1c5804af3834606945794b4795f616ec229872501861cbc33e84191c9a2d1c56496191be60c541728b48968f393474180c30e4a1cbc33d871d0cfa1e4c706831105c62d1c5a486c3169530b629a8e7b098e20646744c29829e42225c1c1d1082a338a27dc67b0cfa13ea580cdb70b77123cb3044fb8f1e4fca208c10708ea16ec2088dbf15f613acac98dc71b7a038402284c719ae00cc04780b1110e223495a893d1b4e13ec20e938e95f719ec33f9764882316ec208810693c73a1c2a78d62882313ac23a80e113c602563e18af303361cbc98c85ed034a564c33d86810cfe5984bb28089082208cc04a8d1f19a234b469282b51602060c57d44118e5e1f0c3d695b324d2106c1c04095806a011433d8681046610446bc8ce11c7e39246e980950162056c135939688231eb43e18385170a5b341b38d6f03a210446ea49e38e5a1f0c33d86810f5a069c0d18e411a7a5144aab867b0d0208dc6148dde8b771cb422984eb08ea038402281070e3a178c2dd89e315e606640d18d1f15a651445c1966098530d9c5c24b83808219ec340867f00ea02242498491006208cc6cb8d8b020235bc0ad853504d621f24f1cd6d13c6178c2758af38e5a1c7426949e380821a0433f81091a8a2944b1c81d903ae370c6d5891d8f6a1f0442886290c5a194c2bf45bb8bc61f0439681790bbe311c2dd85e5186d179e2b286248b7705e423a80e10e5e1f0c27c8939123a4c642f381831815153633e92d68a834e349c9446fac8a11bc2a5854d1ab111be73685511ac10fb60b2950e8213013c08b8540820f041c6998c2d1afe04240cb8dae8213042473283ed038e3432084cc2d1afe0fb4686846f02121954b8d8daf037e355a1f6c3ed1aae01340838d3313c62bca1f6c5bb1cbe01340838d3308de0424317803d021e0fb49858e65011a026467280e70162223449e97271cba122ca6145bb88de199c084446f970636bc2378d7f1bda16ea579cd7f170606dc6d745bb970630a4237c46f170636bc08481071a660ca468681c70cae3992237ce61170636bc57981090c5e041c699867d0cfe397c337848101d630b46bf8329033a34346728819111a24f427c84dd0b7639742378d56985b2e0c6d78ded02f22e0c614caf303612e0e0fa810895e7041c69981a51b5e067c6bf8109037a193c7324109820e34cc5ea8b8302121ed439687c10e3a355c2bf8af3256e59c2578c7b50f82013c029857e82132e0c08485651aae2bcc0838d3315e22bfe396871d15fd308e6558c770bca327a5c1c1071a6657646ab8af317064d2c0cb8af0970718940844aff83461352579c1071a660694578c5bb1b5d27ce02694ce91f71254b5548c7892a16d22ddc1071a6606dc0df8d7f06523432235c10f2615103e46388fc87db043cb7e43b18f161bda084c72d0e3a042426a8e650212398c1d88d7f0b761cb43e085d9020e34cc0d18daf0c6a32621d8c1071a660ca46868e65032e071c6d74329809a278a0b8c67d0cfe27ca084c1071a6604240d28dae8213399408481bd1afd0426083819f1a65041e08381711c3e048c13682691c122ff46eb4107820e05c470f81590212355c081840f024e386408180471cbe05c470f8159006a19f433f8891112e22749a084712d3e11d472e846b0a9204fc1ca86c71bdd04260838e5f02e2387c0ac8035009e04241d8889711f60fb4686804510ee22e41948dd706ca58ac0938d7f0202004410b85411c6633922a0c6810cfe00ec2a04329820e397c47d810902e20fb468681230f861eb41c0817102462ff470480451c3e056401a867b0d020e1cb3482371bde39a4154832887db0ec444b804f02e2387c0ac8af11bae00fc9938d7f020a0fb40934af18762225c5788e09020e397c47d8109009e05c470f8159006a0d94b1581271afe0014008932710ee00ec45c8ce50562085a578c04f02e2387c0ac812317fa375c1b2962b024e35fc080932700f2050a47dc0ed01d638242108dae8763041c70c83b091c709d4338c2f713110ec60838e5f0212))) (q (ReplayFast.packedGroup 6 0x323e25c8c8f176a067c27f876f083a35ca647cd371a3e13fc26e876f19ea4ffc6944c2d8d5e02540af83a313ee01b449e8c2c98d7131c0834c51821e041c25c953900162d1c357809502be00d443d8bb791622eda616c107097233a427f876f083a33725dbc1eb012913e6357809502be0e8c08384b90082598403a84c72d3a27dc43b806d26fe24f427c8e6b19d25d1c6c280b110324a54688854f264e356a4fbc035006e00cc5db8cd08d5f57b46664671898e5a722a6c1070cfa4b5c04a8107021e12e474180eb02be54e473a804b065233cc019887726fe598404180b1103202340698d1a8653041c263810e8017041c0878329001615342638cf28b37041443e454d820e043c194800b0f6a1eb441780950972131c6758ce919be2024321867086531cbc33d871d0cfa1a0412e832904e209ac1328dd11bd24aec119432984ba19f43408e3104c6095c6fe400b8b3602546288107021e12e4a9c800b012a038c01981070cf656543578e748017041c08784b90016166c04a80e300663144a9c854d0d5e3882005c59b012a038c01987b50f5a20bc6288107021e19ec00589f71a76565473686ad110e0ca25dacd37033e36124fbc8090ce317bc658400b8b36025405687b50f5a20bc6288107021e12e4a9c854d001620244fb8cb08017002c736459b812a3144083810f097254e433d9695176a5a242cd8e2900165654736400b84e202540718033020e012c3568887006621dc449867b0d02598404480b124de002c1548127046650922cdc095020e043c25c9695176a5a2473f862f01c600cc3da87ad105e3144a9c80410f8219f43218e23101209c416c85cf168e39ac02586ad00da221c4ab859b0b0e30b4b308d1100ea022499386710afe5864647459b8b3615243124b478a9a041a16cc095020e043c25c80e30cfa5b4c5a3809100660b625dac09501c600cc6288107021e12e433d9595033e5b4c04880b1110e2ed43568e6d0c8639aa5dacbb504e25b3a5dec67b0cfa2ef437e4c6584de099c1368de52d2e38c25ded4db0df50ca605888190122344c1948d8a976f3364b4b8cde976b09c41358e232d2e376a235c04f08d5043e083867b0cfe5d9408748b384be379a2ddc1eb11660c9a087c1070b76043a599c0e901c63372597c15f02a23582580c1b719a9043e04a81072cda54e46618c6b16662d2c672810f1a2633f46328bbc821f025408380410e3a1a0433f8b0102be5adc0a88d61021e013c56980309603339404a8107198631ac5998b4b160254e45da8b2f04d609bc20e8dce965f041c6618c6b165e011404a966d27292cbe01b8b2f176e06746b74ce5812a2ccc5808d1b176a365c0df9666977b057c01b8bbc999b012c0248df093c7278c7374b338e5a1c74ab084d29603041c6618c6b16022cca661c0892cc131ae396867b0d0251441194b33812a2d2c62895392cda041c5998d1b1a0e33f41388037272a3196025854d1a1d31460af8ba582ba38a2599cb33012a1cb438e8bb52bf62e925dec26b27292ede01b803319b12ed60dc8094931309744c493a6974b06fc5ea8d4296670254b3681070e5a19ec34096b728a25984aca8075011208ccb6687c30f5a0e0c38e810715a601049858101012a2d2cb98962516652d2e07596ca966733d469a8d3709ba2e12597c035006e3492580c1072cc255849aa4af398ca1b14631489f9962600c5c346718cfa1a0412b459f9d1e5b7473a4095820e167c04a8671113d25ce433850e913f1c94397867d0d02598404493552d6a108420c964e8ce3167c08384b92b26227c3da87250cf61c7434087ad034e0694b3080890842107ca1e8793105e08d4b6686551c2e33cc7188e491bca0acc3388d408cab19f4b50865505261b445da40958b3e0254083897319ea1cbc33d86810842107ca1e8d091a0a49a4683823706c633f41578af492e716ec579489f95f6041a2cfc095020e19ec33f8cfb2eca167a338c72f0f861c743d6821106ca0e0c1698af48b3f16ec6e386711b3209ac01b804d008219f43408db70906167cac98dbd1602368c9c7897301da227c45d93711a8a043c985809913ca588c6cf952f06b64b8244fc0ed065235b4ac98dbd110e24ec44f8b2f1b7d227e263889f19ad2cbe31e84fe9603167cac98dbd1b6e371c02680410f6a19f4340867f0f5a238c6cf8b0101ce335c04c8031021e351420e8da7105e20241ca8bf525ae5832580c6711b32238c6cf81f901e6167cac98dbd0652371c6db848304d600dc02680410d0219fc5808cd7013200c40878d4502aa2ccc1cc83951b56104c6d34b019b3e01246b68dc71b6e120c6cc826b006e0244580956310ed2c06ac98dbd02c210746d3459f9b8e36dc2418d230b3e335c0738b01165e05640ad8da7275a36f2597c6711b32238c6cf81f90092371c1358037008221dc9bf8b2f2e8e35b2597c8e31b3e03cc02680a1264e3514599839916c636aa580cdb70b3e335c0738d231b8e120c3388d9904d600dc02680410e4a1cbc38e938f0f26279416989db16024c9c6a2814f24dd2c064ed8cd71a4635b4b568887160221ea2cfcd230b3e2c060ad8b008b3f013433f86810082026401881011a4636dc6e386711b3219ec2cf80ed1b46238c6cf81f92d6a0b6c5a5812711222304acd8b2e96971074b234b499b5636644718d9f03f2) (q (ReplayFast.packedGroup 6 0x106c6898cf51a1233f429b836713fe02e4018441b8f86004400c84470f7621cc0d387ad0d0219eca9692a10016038422c84f908363a3c69d8ddd1c7e3a1c34283672cdd11660e58d8488371a04008867b2a5a002c063817109f2106c69e8d252d0a350429984588837002c21d867b0a6e106c73a8e391bb25774b53441b8206106a439c2f51047058c6b647bb8d0219eca96800b08761eb417a87c3033236f46918d9919f636a41c285370e230d9c0708b891b6e13e4ab444478d02004433d952d05ea018403180d90f821f0c27d81210332508417d8b4880330bd400c8da31b7a348c07681031b6e13fc20d8db2803300443e087c30332048427d80190e22344c2a784468e23152407080df1c1a383c0b8854f1c150066388844701c2037c70680c70031111e6828d0f088e5aa2388c7c10f6a114c2bf801901be33d4081841b1a2513ee01d86810cfe27ca20dc0611046002a00cc00b0876500c62f401185ea0184005843b0032039438887bb018e05c40088e0b1b46352c27d81a51a52500c08192b880231eec38880c702e2006406d82f501b2002c21d867b0cfa13e443980111592106c6a28cfb1b7a371c6cf960d1b660e642a78dab19160beca4894212d2e06aa008c8730032036c17a801111c6106c67d401190e61eec27c8711018e05c417a806100ca018c005889b083636f46cf960d1b66109c2a7845d114a24bc00896f8913721cc17a841b1a8921ce3dd84f90e22031c0b882f5159221cc21087b50f5a20bc6d3867d1b7a371cb06880917e921ce56484211421031e3da87c1018e15fa3ddc7bb00311c4600c87110f77039c17a8db701ca108470647118e22036424a87bb0a1e2174439488d801610ec34294bf15320e546a347bb892a1c4400c80e505ea03646d187910a1d1c46344800b08761cb438e866309a91a26005843b0bcf1cb438e84d0888f05c4063c4892ce1006600c8ce719a60bd466b800b08761cb438e80c70d123352063c0d9039a072c6718ccf09fe33a406a80ed05f6337200cccd3003203640e781d919aa4ff466740198e22334c0638ccf003233a40768cdd11c6336c668810305ea335c031841b17fa337cb6685e6803333bc17a8cd7018e333c026871100c2036439287bb0e3a196496180d301aa006422384950a1e2164b768628888f334c6688103001610ecae492b8818f1c44668800b084e334c17a8cd700ca038406f8ce919ba13e4679888d19da031c3428cd908362ff2063c00b0a76111c48b889b018d223617a8cd701be33740cd8b8319a91c4617a8cd7034a13ee005843b07631cb438e84d485eb038c06e82f52d3a333c1d88cd325862c021d8c0e305ea0ec4b4e84f919e6037466788e319b613fc67386a50e22013499384fa8e23002c33d867d007e2aa43428cd88dbf1b7c66a44fb81c60bd466a82f501c60ec406e8ccf2d3a13ec36fc1bb19c513ee17d93f885eb0ec407580d905ea2d2c04c86df1b0a13ec0dd8e4c8dbf002c21d872d0e3a476a17ac6810762037433e95610dbe0bd46858711021206ec67c47119a16070467b46df81ba558436f84ff1a1e002c1d884f91a361a0433d952d19fa1a1468086a5083a344c68d87b50cf619f43d6882f1a0e202465a46df81ba558427f8d0f00160ec427c8d1b0d0219eca968cfd0d0a00ec06c867d092a1b7c67b8ac91a021a9455693771a0e0e545f646df892a002c06e956109fe343c21383b109f2346c340867b2a5a33f4342803b01b2013c0b493770116341c13a8d010d4a1b7c4918e848dbf07e40328063119222fc4b282492dde0e9c36f46718fda0d2c38844ff8cfa19fc49044fb85f6034227cc49709f50ec65999561142d0ca612e826f04d613e216cc67b0cfa0ec2087cd0f2cbe345a083c12d11265cc2033c395156d002e0839593020e2bec00582d900ce3a3c13295ed1be9019e083810f098e019a04ac67b0d025a34a9693a680cf0b64194826509fe002c083810f097202543388df30c86019a338d5ed001513e6397867b0e3a1a04a828dce80cf019c031825d0cf61a04af68d2719b64e9cb3d823306b60aa4338432989fe0b64033806304ba002c083810f0972025433d86812d2a350427c967b04660d6c154832919e619c6abd97308a9b03cc5b144ff85b2002cb4b84f9abda4e9a16cc00b020e043c25c9539012a0b6473b8e8f01d613e42a684c719d6067c6c59747111a24f427f876f083a383a2a6c2d9168e39b427c8095020e043c25c8e7701d63a3cb5b8d3b006a1ab45db44f9820e19ecaca800b07460ca44fb82d919d60254083810f097239dc07595390d5e598427c8d8b036e5d1c6b0888710f62f54b5b44f9820e043c25c953905b20ca4675800b074627dc35780951cee03ac33d86810112067cb5b887726fe02cc15482331bba0ad471d42d98016041c08784b9012a13e432182d901d2107470642d9812a13e40058107021e12e4a9c8b470d5e15340af8671006a21dc9bf8107021e12e45a380950c8639fc317815f00821ed43e084c719d20b6440c85cf1a2201349938bb58afe1892338c09509f2190c0058107021e12e4a9c8b470d5e057c1d184c7176a27dc67483b3876621da27cc107021e12e404a8671021e041c25c9539001615345a384f90d5e02540af83a318a231ac4fb8c2d10ee01b49bf893d2e8e323c69a819f1b01) (ReplayFast.packedGroup 6 0xf401d81ab031e2a1c30888450937271c46c94a71499116650b8a2305161db451684590d322ad44ff849b158528de1a4955c89372b5c3f08a0b0ebe289c37d83ff068e5c7a22cca2d1416285c511828b0ebe20c439f821508b2126c01d803f008244fc3c8878709a128b650b8a2305161d7c4fb8a272b0a28ea511c03b007e266c4ef4a17803627c2509c03f00825f42375c7630dd528464df95d293ff1d0401f8041278927de04b93ae87171c8c26842cb807a00ec0fa85eb036909567db8ffb0c863ff200dc38b26a22a1c5318515071609544ef94c914160b2c55a82150faa101400d803d007e01041f0945302f2289c1a293d908023ef429d915c8597298c1c594c914161f54165801b007e01043eb869f0dce2b0c4fb8a870a2a514c51383450c22532a4fbd351071728ec1c58a268a63271c4bc8990871709544ff89df14c628443e886730716006c3f6803d007e0a3450583e7042a4a2c4fb85311f75284634c82ca93ff09544ef838b00361d44c328a0a93ef277c505957d310e49b24eac7510ee51ace01f80410d651a660208ab50d322b32388c04718510e2e9d582cb859600ec01f95f513bd0b2e56b89d51416298c00d8079007600fc03d8711147620ec14f89ff138a27dc1e386fb05961d9419b94e11c4e0e2a165c07b00fa289c00d8acd2b9a2ad433d82cb0e8e1da439b84a5071527fe4b38a6315ae1c4451d89d51416006c3f087cd007e0104a2987b1144e1becc4a880f0d82078c34f8861135d1c461e4871093ef3d7c52649f380f200ec01f807b078e1bec76249db86224b8c18549d5803653244e0ca3b035a289a4d7cab50da22b3249ec047280924be3008f5e91cb1b2c55448bf8ce64e12452c2b32285226e0e981cb2055222e79e81cf1df521d686c836721ed1eee84d951d2041006e00d885715c11ace3eb94748037006c3dd86b290e705747ef48238bca27023ddc01b14c61eec51b8a2310b62a6c5258859198e01e403b807d0c5e13bc2db850f08120fcc01e8041241e486c29b8ff08f77006c5318711944e12cc51d46b58e8e605200dc6b5081601e400d807b00fa53241e383e10286216c2db87110336298c56b86fb03c6416c8e881c121f91c461f08077007a00ec0da93fd11151bee5138a0b074e2b5a35acadd14d201e401e803f00f601f451694c9078e284c1d386b514f616cc2c4914d1fbe0d9c8e546b5945a2b7453494c914260e9c03d8079078e00f401d804100fa1ad47ed81b503ea16da35aca6907c2063c546817915ba1f34a648a2d14260e9c37d83470fce178c35a94b7135e193c91e46fb80f2006c0a146b580f201f4a2987b90f8a15f432f85b68d6728b45348add0966290222cc67310ea23349e9438b949a183454342cb807e01043a398150d3a1f5c37f4255865e5e9a10bc6170c32291202ac6110c32291a003c049008a23948238f11000e01541658eb707161d0c3a392c104aa40e4849844720a60ac44ed89d5042e1a1484284bb20f1111e079986087171d2c00342cb80aa0114b5a8f1084ab09e424686b30df501568348049208e011478882f720a601540038049208e0aa415790390e8e4b0202ac0451e22012482382f720a60b6c001805b2be2558475b4007808a3c44024904711ca35a46b38007010603cc07a908500aa0c04182830720e61cdcb8093dd21261e4c45b821717f610045684055808a3c4400380f5210a03bc75b80f320a60204024904711ca094c12c95ad04121ad4359903905a6424c3c982b1042e276a003c0451e22012482388e51ad20b2c12a400580aa002400380050006015c1b3838b2b11085e10b876f20a509560688029004e028c05292c704aa11a2165c0451e2201248238d691ace4b5406942c98a6615da10bc049208e01147888d671ad22394223876d0092411c0228f1105ee09d40798343042e107482f421785963adc0228f110552000c02b805b2b1a012482388e5000e35a46b3844705520b24834903906c2085a223c2f72bee1ad4494441b80660114b3e4387ab6255fcb15436b8ede120ca0440198fe20daa008c2f500161f043e1867b0d021eb400880191a8a069c0d181991ac634740908d4f0a7613ec67b80df070e352c6b5952d1a8e4a8434296a6870f006407080df1ab613e46a5410f9c22037c68a40198022002c21d872d0e3a00640d484cd05ea004400c81a3021e067441186810cf654b4005843b034613e4ab4867d11c613fcb068cb6821f004400c819d05ea068c39787c10e5a06a42ef8dbf001619ec3408da301be03b467d8db709f613fc098810f0a6636f4a26871d1b7e1cbc1688d992a52199cada410f8e5e1c7408782d11b3254a4585410f8cf619f4b4b83872cd22844b068bda8033004417a800b003206640d08d231b7e14ec0878da301be558467d410f85ea36a46918011001610ec3e1867b0d021eb4a9684471b320e143888cfa8033004417a87c10f86048427d88230f821f0c0908019002200ec030872d0cf61a043d681a70bbe043c07080df08b219a420d952d09f22b2495087bb0396363a3ddc00b087619f461189ab2616014cb2880530016040c29d92b913fe38e41b38dd88837072c6b9410f834e002c27d806119ea345467c81030a764ae40e7810e8033004401d800b0f821f0c33d86810cfe1eb400c952d088e1eec09088732542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c6424a49812e572a1c2c09707090e0604b83808fbb025c3ee4007808e001a523c621223d0ba60dd82e88e3320cc38c4a45812e29da520c3f72f6d28ee3a392e6946f1ca49ac4a2d8fe24d5a513c0972e25288e04b92a08f4f1f4c3d34a198fa659e250bc8332fc528463e795e2941700e4b4849f1803654b404d81a113d126c60c789b0902f06e478746998ffe5f8202aca8b0bca299a011cae51546294434c8055102e13bc252802300ea2b3c3a189f08d33282c5288699102e0154011804f00ea12944508a1114ce14ec22884cb20ee06640df911a942707140eb90249423015425288a1004601d4bdf8053009a013c0ce81991f3a06fc7d84a0b902e008c0268075141611447bc4a0b80aa01345518a510c023e1c315851d009e3c2c0298f7d0d3210ec93584cb033a3bcc4ffc53b0206053c95c4699809a013c34c49f188a2133234cd0831f0a014c34c8c5a925f10041fd8a188d33014c026804f125e137434c907c925f014c026804f21061a660eb84190d31205e40b8055094a063c45048179546205c528860100aa014c51f83fb145606b4a62834b15b6270ca249271158e24bc28e961f268e0f5c4fa828d31022782497ca5100a6013c3158a79027a115c83f4817954624bc528860100aa014c010804f141e2b6c42e8acf09de27fc5059339102e270c4e481e524e221c4b0789f10c5614743fc857f2e9e06bc0c78a3f257a0fecc2c4a0b80a601443f587e914f22b1c373937a93ff014c027858513fe18ac53c90850a9e48d24ffc053009e14744f9492f94a22a8c49789c512ce23cc30087e1100601540388053009e01cc50787cf13fe1474646857f0ffe28ac1e38ac708020e9cc4a8347101e0e6c35291dd0c7a477a4ffc80300e2014c02680750c5629e42da858d048927ce3fc857e93cf057c0ae880e9333153c122491f80a6013c28e91b080ab013402786291332015448f8a7f1492279c4e089f32656270c98b89ff1e2206dcbbf8a5893ff014c02781bf13ef41fc26e908493e7013402789ed838a070478849e780a60144026842108324864185840313d9247e02a805300a20134528891f13e22704210841906164864200840313cd27c6026804f0c82277e7c381bf21092706029804d22523cf426e9120935f18f489449998c522a9c5478a530bea247c2f28a6a923f014c02691fa91cb045caff9420870f07e41c34383812e0e0a436c09725c115d60b38143029215d4ad7479789aa134c24780f50a1d1d5623e8533123d1ce615988e08787006c1e146fba7be0354069850f01461d947004247809221b412343b380660eca35ac6850a6e2e22359c03301ce21e2124c1f92dde1b14124469f8106020437f4699a42e3dcc26e921c8a8f038cba3453f85c60b848c4449b9eb63d3416f8f7288b30cbca75830b25be4bda15dc73d05160c7415d444380361efc9b3933087e30d1c1d3835c86ff025c1bf42cb88fa110a03ec1e32522161c60b407ba51a5aba03cc5470f2e14fa03bc29f0619010616782d5040a08d201fc01b2526514201ed48b27ee5dfa01dc029094e2b4cb2b84d4803b06fc74e401b8076025c35a801b09362b3200dc01b13e21ce455a876d00f601f401e8701003627c43aa804115c200ec00e807b13ee28ec1298a27051e0fc4bd793bd158500f69d5803b89362b3422c885715ae116442d8857149a00ec01e86c10936006c00e807b14260b2c12997ae807701dc03e849b0a1e01e401f873d153e277c277803b14c616dc0f19164807b282c526845910b62a7c46d899912ce6254513403b941600f401d803f0d320b3c7f4841d06c23f7234cca0b06ce0d948e4803b007e107416745c58e6a13422dfc1c503ae406a24dc85908b3010457042cb859623921aec7d329cd0b2e36886c51575010601e803f0936282c4e0869908b22b3450b875f107a20c400d8077007a00fc03d86b315ae1f843e7804113be0d0c145873d1b9a3ee4431913f0d3e0d744cc8997132a0b2c4d2898b137e2a1c2df988e80831acc56b89c108b22b3450b875f007600fc02089af0df658dc55a89c70e9225e434e86c10b8a1dda359c07708b2006c03d89f30686270401d803f2f521aca4f9c9c10d32285c01e803f1f7244fc1b1913d0826289c1ff9140938311645668a170e730c5c39c49af87fe289a34cc459159a285c00d8077007a00ec01f804100f61a6418b8343083a5ea41be8a0b0d662b5c3f087cf0df62ad43a4869d2d661b0414c8a3b07f228dc1b096bc8df71f3c9c58a268d6711645668a170ebe00ec020885f0d662a7c55a86fb0e7626543ba84eb0e96134234cc459159a285c34c8739863a1ce234cca170d322b5c3f0869f1422265234fc9c108b22b3450b875f0ee61a7c4d749c188b22b3439e8739af4e277a34fc7730d82284a34cc459159a285c3af885f153e1bec4ca8699156a1f5c01f8041302a1a7c39c97168df7285c4df92ac8d331cec54f877509de293222cc85d0d3211645118079007601f456b86fb0562218453185b703c63b6a37dc699145a01e401f807b078e1bec8a3469988b2288c01e803f055e0acc42e8ad70d32282c04b927f13811a661ad89f288b300f401f84591416126e04b837d24fe289c1de8a3b035a2b5a22cca1714460a2c201845903ea2a7c24d92ac88b3285c511845907ce28ec201828b0ebe) (q (ReplayFast.packedGroup 6 0x38bc6ca8d3f1cb20acc1b181591cfd2b9e5ea84108afb20dc3d987270e3e1eac2be879310c6107c2d2882e8afb1ef43d98499091a15e2208c421082218bc6a881a7034a1ef43d9857d0b063b6c41b87bf0e661c7c41d82d50832107c1c08edd12de218c30288031cb235a46788e151c5e34fc1c8965c882310446a88419083e10843df83811d9220dc39987310e4e20ec752956103320c446b286331cb2346470a945105c62b9a6b2cd651d26073c6c844118e621c7c2084edd891618bc42e85b69aa33b246a88e439c8e18cc7214d518336391c6a881cf1af53b6e3de87b302ca05cc2be4ed787220e3c6b48dfb02ca379a764ce810c0a3a04762c839106e17762fc85dc9d5b20dc41c86269d4b1c7c9c04ea39d463a94137826123013a96751916b04ca4682751c26304e209b48bb4ea186c60d9c8a44e9d82ba50aa066c04509ba11d40664e8984e25fba009c26900253a0e13a82529cff5f541e58899122a0fa273dceaf06c63b5a738c51319cf1fac6734a698b1a29a2547c515151d39a61ab8a769ccb444c7b881bf20dd34a628a8d289cc71ffc2bf4e61874e090c50a480f87560e740aa880e9cbf3cc484c81cb203d3976805909b037e3c7a72ace5503a206ec0e68efa9cab1eec0dc81b71e09226e445889b036e06f47884e4d8606515a445ce4d1136222a726cf15200607648514e4b83b2439a54fca9f1ea63a8c15a8f409c7310e41a94ded8bca37b271bc70b308d13a6121861508ae13a2719c2431e912d7e07c8b5e978f2ad49824671830619c23a4c2950cf61d2439b44438f86110a274c0cb0ec24d245e388f50e2e13a2162c2c51c4308141184e1f82b6057c0b08faa886f149c21b81a90862134270cc0352d35383e24b95729c1b0bdc49448a38a9e040c4514e0b8ed25d6a44dc1b91135382604297389c033c6484a81bf20090a9e0158025054d37d62c394370bfa4a0a4d1c6750fde161c28984571346251c9744df38416095a6f8c137214206dc0df8f249bdf25a43234ded8bf2060c9b194e89bcf014413c808a80330d1c00c4dd7a50652625cdc207046d27ae14689ea972b0a341eb4b93972a17dc2fe8b92972b2e6c3048b9497332ea45d085f3173137563e887d51765373676e88a5914a0abc15a8ed4914b22947644937819624da5e7c27102ba25ae4b583b692f70fec5e7435d86ba25ec9364daf856a31063428b1a97d7020c0448342953f2a7c7a182b11d492f3e5e78bea851318141444bcf87e6307a35ac3670d692cae200840316552d0e1fe83f708062f3a59acb4308022cd2573cae707e610045a14ae796562b9c1f38b34942b1fb41cd4a05940a362450a4c3b8c0617fc6204541987615026d6d0f921ba0d947d74d81a02606fc7934d7f811202142d74c9ba42a48ac342915e8a8315041448c9a9ae70c0c9ef87369ae31814a4c4d6fa2aa471c1b28fe49ab30d441194d5781ae0354013808104a5274625489d09a971f3491e4c6f874e1f9c4074a118da2284245fc349117d2ebeaa48baf0faa31ba6a3c493165b10c422848d791ae0fd41ff8b2c9a870414a254d3786fe0d441294d3582065afa405c0eb101e202c4f3945a8e171c3c38598889a6719ec3eb87c69a5325c42fb9446908b17dc4b88843108a2584a864d278e924cd21b5c26f06d5347e0b7974a9a3b1794a72484784f60dfa2e1c7ed12e225842fb88310bca14542e1870f0e26211c68bd3ef138525c64e485f7108a27242fb875d12e22f5a4ddc757137534560f7817684e709ccbed4d0d863a5d7a683c0ff2c7a50a42874d0581825ea4a284d01894610e267ec81319d133de3a3883b0e6e4c141528e51006133d60198037007200d47e18ead098e3efa668c73d19a120863e8882099cf185c09e931f19cd33b607c834299d34b44ba74ce78c2e4a3a672c85f15a901e601c803503c601e2345c03700721f4c3454cdb86da4eec15f4cd590be334e54693fc99a300cc01b95e691c30394130939711c1333e130839508d70d8cad0401b803611aa661c01b264d32d600d94a88a17006c28549d1803627420f9c01b03e5140600d8500991f006cadb4c8d80365422645c01b303d27a600d89e8990b006cb9049bd803626f2635c01b2f21316e00d94d88adf006c2b74c5180365ff2616c01b2e2130a600d9820982f006cbe44c0f80365d325edc01b24e92f4600d92928bb7006c2ed4bbd80365b8a328c01b0ca12ede00d930c9707006cabc435380360d4a5b1c01b26ed2d2e00d943e9693006cb094b47803658e2599c01b234d2c0600d960695f7006ca994ae18036544256ec01b27c50cd600d83348323006c0c84ad780364f92568c01b27d52b3600d930e8b53006c2d44ac380364d9a55dc01b24ad2ade00d9374956b006c9884aa980364c2a553c01b256500c600d80308117006c0454759951629e45288759158d1ace1db88ff0d652a7e15982af1d412846c4a8a1113592a6e41b98549533006c24a935c951f18bc9424a8d81e62f42543c5ff25e526de41989b680f7038c03d4a7b869e4aaa53bc7c5181d0a2631782888e2b600c38a4a6b892e2ef24c2c3e726c92436394890c86631d7c19847598eb22612534c60b291928661f38a1894c7025c9514a59820a5afa223c34f06fd097e17b8446800b0ad4002406984be01a2529c7431ca9293604b94869497) (ReplayFast.packedGroup 6 0x432a76ed05f037a401a2ddc0e90b7535460ab8d509db73c2c3b78f129aef40946bb8f36989f03b46274ed785063112769c26f04ce09b475b91529d9300e443d88870162003ca174ea99d6e3aa2053c0a700613b165cd82370d021f1a75bc25d2c5e3a8a754c26904e24512752c47b27293a7e1578b1a9d3309a41b28d389d2709b4744c3631a713a1601b868508fe5952740c18b006139f60258049208139e602480451df900760db801c9ccf014413a808a9cbb3974817836720a921d643a836306ca436a72ec36306ca40c2727cf6103823c02721d0ef216606dc8274e3d9c7a42c40eb90049c7b07440e5904c9c6b18ec32191c29b6b1c8c14e8295267534c66da8d309c4b00d4b4c4e1d84e215ca439ce1f10e537ee80781c1218d378e013802b0329372613196fa9b8305640ab814f203936e613190e09b6b36d40dc81b71dd136d67c981cb1dd936c672a8e5d038a070477c4d9b83e2143a59fc3f3167d365611483b906f936460f881f52599363613d828106f9361e04b83bf105d360e6c180e301d63b4a6c1cebb01ce43ba6bdcd7b1b0e360a6b2cd651e6d361e07380e11d3d360e75f80db1e6d35ee07180eb01ba3aa26bbc1d92251359650991109abb06fc0e18f5c9aa305740a88f968ef30134077808a8dc354f4a9d8f568ad31b842b48ee88eef3cb480d81d921e91c0e3bc87030eed350e60784389a7f0e54b7d4d3982b25c8c1db4d319dd63e8c0df8f909a430a849f4830e864f53741934c4f81be3cda622c6ff1902022a23ac47524752e666f9929907092bb657686410c86493a576d2490c7e4912573c54f26d1259615880b2922f011478448ff8562310244ec1c7037e424a448c1c7037e3e823d9c1bf1d6d1c9e1de88628dc306fc0e28f9a8d5b0704789459b837e071483a457d8d021c743e1933b0705041e0ab81068ae71214b5842b7856e051a2b4c1c11de1151e9bf8003015d10462b9814a827f29240a140f782b2567c096409f8fae49f2004c157013e166c44b80092c5101b607b813f00da18ec2be8d39033e06f46c3406d827e03dc036862f1d0234fc07586430c823a34749848b02de067c4b281a92d5636542d78cf1104e20ac2b48e991c5e151c003815d1d12221a09fc0f700da18bc09f84111d02190c746882b0d5a104c6b481c11cb1104631786390c7639e441586ad0dc104fe07b813f1c5e18ec712413f827e104409f80f71d02190c3208e8d1d26048c3df83810e4e4d4c6b447279c8e0d8c0ab87330e3e34d40e081bf036e226472c8d191b2a23fc2a681a11c2a0b5467882b315da4ac209fc0f702ae01b441b883b0a921c9c74086431d1a15a46b481031c8e5afc448889d038206fc09f8e591a320e5420683051bf51eae0db8d948e4f18e431d8e790ad21b860e18d5c8a732e4c5cc40f781ee14e46e246ad891615a40b485b48afb18ec31a8e7c80db01b429cc6051d8901b6036857d0e4e03dc41b87b30c5e37147408e730c8203ac02584751d261eac20e8e2f02ba245c35b8e9904e22b9c40189650d5a21ac3708887124e13bc20b8e590a7207040dd85491ad24c946ca453988ea14e494a8e670162131c6784965806a00cc69f81a919e11b8623a804b10f24de44b284dd0dc2346435295f71bf52b9e3de87b30b6e604c2c049178f1a209c43147ab9d0238543d58e2f105650623d5ce7308ea012c07587bd0f6609b40ae87ab0b0605a42db8803104e3a6448b8d3f033e06a46ca83b319e1245e0ae826d01d620dc41d8035277e0dac1fe82db081a39623d5c15d01d609b4739847500961ecc39385810b5e200c413885d010a05bc35b8e991a7e1dbc01a93bf281232fc12182db04b237ea036c57d0e4e03dc41b871f107618bc248849900da1e4c43185a510564aa49c8804b1b8a3a047338e991c5e3854075803902ba0dac16d8731881a108a036c57d0932124404480f7106e1ef4317841d00da4a1c4318417067a0cdc48b8c450f561c7c93e87bf0e6236e46da8db11b9218cc26d8dc1189e1a142688d9b03522b9a622c63b0392393a48bc7310e3e371472c84d1038a5ad468c406d8c5e03dc2be841d0f561c7c24c849124fa11c404487310f7e4aa49c8804b1b8a3a047338e9901d6190401c84271d2638bc0ae827100da245c2688e85035203046f18ae7870208e22bec0f70f7a1ecc31785792722371474086431d19104641c8837051103de07b8839106e18bc2a080f71d9218bc2be84111d1a18f4749819b034a069c6ca8d3f19e238f408280e7012202c444388952d7e107c717457d8afa1cc438f84cc8afb1cc438f81a709a110460b9974a81ef03dc76484191c8e390c71a819b03aa35ea07bc0f70822066c38f88391076045c054819481ef104476d87bd0f6630cc76488370f7e18bc57384210afa106420f838101ee218c4018c450c6e34c46c68d771a4215a41b18d8309b62e12698c8031aa2350c0ea8d309aa3075470e4d4386c629640ac889911fe0edc12e81f10115311670a8e2f1b2a34fc1b1826d14b20564ba040f78f7e2b9c31787bd0f6630cc76d84210afa107c1c08419106e1ccc393871f107621743c98d5101ee5c3412e827f05a225bc6228e2f1b2a34fc72c8de31dae350a622c839107617dc3008c449aa31efc1c088370e661c7c41d82d512de18146a84c45957231126a8ccf11c2a))) (q (ReplayFast.packedGroup 6 0x461e83881c51e1d421684281c1243d3b5607480e31da94606137826d23d945f60b798369fa312447e8517b801611fc2398e74a2f306b45f451778f9e1f345c751658bda2a5245ad35b116945760ca888aa2af14549e146f18bca1bc21dfc3bf0115454e28a93cd301d4536323887112e10cc61989426a2970fec61351498d0a1a5a8a3d5251b8d45169ed97088947134c25197bea2470bc417e8736a1a35e24891908f037e3e2a84ec4951e131db4b1d4eff83a63cca71ece3d1dfd249e0c1889a88bb249c22e4d818eda443a445c671111636040e18f088de317d43784fa3801610ec9a183b09d4b1db49724d5d9d4a3aa46ae909d214a1dbc7d15053a1a206ec90f403b817200ea694d1a52f15064e0c9905290e7055c439496581ca259244dc5e51a5119c60bc889a87eb0fd4338401382b2004a61dc6051875450e30797b89a4f0fccc554d0d8e7a3432661c4a330e525ce37a8d2691570134661456f805615ba408c0f512e500de01b88108ec31ffc455412b806a04aa38cc7610e31092613282488767038c1d9436b81da0daa645c7ff1915305e04b8c1698531d2c6144bb78e6a2eda89fce571b2606ec6e14eff9eaa3bfc0e68f18937326e4bc481c9038641c289ecc250d8630822dfd84d0b7e3bfc0e08f2ca247070c0e38f0e937326e489945ddb07218142ee46ad9e7e166c356511fa3725e848764eb78eda3ada88dc53b1d09436686c8b4ea2171db49a1405580aa2a8a871c4951b3531a641395668f531ea4c1a471599621c546344eb781ea4b325faceb717e9436e1c8838f208943665ae85e516b13abe75788191ded4356413950293ab4c0c98389d4a0bf05740a8905ea1671c6c391830ca14b44dc87a876f2251427684a90a50ede4272850d0a101d603a48df50a1a1ea03b4894509381d603747c3508981d203747ae5061a35e48343b792029d730abc1598eb8a0a756b412d8fed86a20dfa7f0c3d908193f0e7f68fe106c23f0a826c81d10c5349e1158d26a05b00d49df5029ab7e1dd280cc73b0e7a2c6a15dc2110575138627092329f7700b4228464d8c9a5eaa6b9cd7324b935767dd902c8eef1ddc6ae977d20a513862708f849d533aa4bc94fd1892a132a790cb1b0d862c8273ecf211fa139ae00593951cfa11cc73545278baa5cb221ac4350a4d13a61fe84e8a01b10c42934fcfabb21eea7dcc4a50c493cde0d397629e4341347e783611f71058e0b194fe989f1d2c16a46e18dc2313a785c3bd06fd14fe29f900d1e42075c862453f9e6e14fc7854f3783a2072c8364ed781f23b5a520c517148116d603a80710b6938067008df19be206e40db8efe9be33cb40e5901a902f3cdc6f88817214114fe0e68f6e893714fc24d9061236d3cee0e081c51e05333e0818cce9e27568c80c4d77a052075c79d489da1da073484a40159aee1dbc00a464d913a3c4a2e2c7230b89129e2658029094e19325f0ca950bae2f822f3d0770352179a83fd1af21d6070c82550778e3a1cb42664d599ab20e02817d02f22150e2e1ef8ac307164c826accd5906f9418617291729ef31f0c3e08f78a0b30d4c1c0505590ae216c2c0502da05a44dc0e790a4a09b3f441b38363227938e66aa8daa97c306342ea8e390f8d154633e8dc31b4e36cc6a28d9f2c1a15441ca8be0922f011c48b5043810601fc2d94f379be24042752cfbb1d4a3aa2776c491086251ba769d70b1fb53aa677681c3036e42da5facea91da644f413591a097df3cdc8934bed97ea2fb43658bee8a7f14fc24d504182ba4b6a818c2751be50b5e38e872f05ad40be875876f22053b0e390948e802b44dc761912b002a448a6e0c71b30f535466a88dc093a722dc3b589d2a04b1d2c2694c538ea2314a7d6cfad0ae14066bbc82529fd341947b381d723e13f4689f919b06ca3f427e0c0270146593a7d6c561116d3b165f484ef17ad2eb676283591a651a4e82a91c7073245e2166c2cd0d252eae3b68bad0da22eaa7d5c1c7037243427d3d6f3035d21d643a8fa71f560d847d64f4b9f823d2c7f4836522ad3f7656884229f833d2c1b183611f813cae0e481c71edd36b66d68fb303ba4ea47954cb7aa465dc465b4f4ba2963f741b391c89d7f012c02480451e95005600a902c9b07360c75f4f93838206fc7b749178096245a6e0cdc11f26054c7d55005a00a06ec0db904ca00b42c40e090049ff71c6cc544b1f8da22c7a7f8c25d04b23a8a00ac55100293df67f88f7c9d533b4c7544ff182a20574824876f20c13f7e3b6867d0dee4e3a6c1c0e91b053afe6c180ed01ca3afa7edc0292f392fd636186d117e93c4e7c781c31e253efe0e0908e9f773eec0db81bd21253eee80a81c321a93e8e0e790249d4b1dbc75249e5aad2279458d4cdd80160b3c66e8e031c2e36bc6e74f3f9e7e3e8c8164fb1833a1eea7d1c1d722313e767ce91cf20da0e548c34f9d9f3a41641c790429f3b0e441cc917a9f230e441cc917c9b630e441cc90e28f7736c43dd4f7d82a2057482c4f7982422aa27a6c67f27693d060e690989d4b3a940db81bd21093cde879876f226939e60238e789e13071c77c4a139e16284c8364ef381d6120c9ca4ea5a1a2070c8064e7d807203ac7524e55808e39f2370c0e90dc11eee3dd8e551e2a075c8014ef1871e4062627cc4f0dc13bb680281bd20a53bae0db81c10386) (q (ReplayFast.packedGroup 6 0x18fc74540b3952a024e328809316961502049c6510c56024c1f081af03625764b5a888a812719443158093124a482c899924d02be35dc0ce95d91dce423c07181eb115e4dfc40c80b31f160acc8e281c10a9a48a26bbd1331aee1014914949f1f7d35de0da96b5264a43423d9cec10f663aaa656cf7520e606fc88b4c8990761014197945308460b3c7618dc10e9232b2492c651169618ac0498c8719662494202949f17d2100499449258126319c6598c870fd632640bc90d9313653da328c62b0ca2024caba8924982f41a486081b7221119460498651124b30746438cb319320fd45f446518126194464481791d09116e492845a8ca318ac04987151aee0ef40c48c170ca135de31585db052e35dc746c22525e135de06098672dea06d2644c09310ba1c52626d253191218546264a458da2291260fc7cb0da21d44c478c79138e0e8c4bc95db08452f268c38d77304d25ee4bd8bc9183d3a1658b8c1d051a30746598caf17d21d444d44e1d9efa4e526f3cba7162e0f9c60e4925924a14cc29a8fe69b0f3fcc9084aeda1a644bc0db908a91af01fc287488f82aa058480e450382ba054482d40938a06024caec81ae8a07024c0d895610a051d1685181cd2055140e0498de7111508263c8963a8127379c0499325135e4b0c8684093841206d4aec82091bce26bc8558aed0126140c3a285411c3a56d415987310f221074b1e963b10c611c424784891006235c31f90ff2056448488e91370722153c29982712c691cc68e1863f21e9140e6f3820901262bb485581b50a82387420b8731080a0f64b8a85028e630444a358503ab6a0a2615987768413379c4d782890412140c9a180872a1d140e44796148413379c05f80930a820a249fe82088513379c4d784bd017e06748558aed0126104c20b93250a82383c281848908da4d0c3b18731234e0f6c14447319d1a18fc6e24503a1e61cc47db90ff21ea447489b88090a763a4a144c9af017e383c2a0819d097a56d426190ab27fa5cfc7ed97870c9a0a24524809f12de218c74285031012119c3984519a4f614643dc8d86a1e718d431f873085130a24b9f8de314921ddc11b9091855e40e67a39039037e437a7c6d1c5238218e48794e1d9d8218fc7724aed81260304a5281b515da379c20b8289254a5764104c7450412473a576c0c1036a04449978aed24d1379e0498622966b0fe49a34aed853606523a2c745239126e624784d48a6314c4a4c40938126481235ac40117f511e61fd8afc841f45dc900863d0c7e4442101c4792461051e576912b226a18f48984093812618acaba4093831a024c0a3841d040508268c3863f167d080e0a382090c5661e4431963d2b89051e0c48209028e06d4315970b0bb661e4431820302da1c9c09a42038f8a443cae284971c1e4dbc03f813506fe080c113958b1ff6135a0a3cb35041212f405f819d098618acc3c88630f5e1f1493d81472686443c70794290471051ec3c87c510c649ec3db87af2156062425286a1041e021c95b8497028e30ec41784130e621ad431f89b88e633ff4926908b245a27fc91c420f969661e43e288630bb60f0cae2820f2ba205da107cde7041e1cc259fc1c1038a3c3259ad269052e18ac2ed48d7a25e070484546b5a1be3edc89b86b522391d163a286390c6244523a2d2230c6a444a29ecb3f166914b659588d716ed117e0b08e1c87832f942c38bde8663054c81342aba26a3e340df909084132d2c104420d853e101422f4209a40a2174104820c843f087c1bf420d894a2282104c503094a20e40bc818d0c5630ecb8590ab0bb661e4233877d0f161d148d283c1041a08243d787b70d7e14f4a37852d2dd606741c2896f27824f2c74291b127920cc4155409d8e6e027429e5177a402486c3209112861f09441874bf787f610045e64ac589662fda198d1770d8a0cc23cccac519950aae8ee82ab0f31481631589aea403488c90e8643222947761fd840316811e6642195150fd63252155c9c51386259c93882ab0f3247745c087cf18550aae900920518320aac615520586924772900cb9705562f028ffc723061d47769a383d7b07e0f5a8d8cc2516422ee48d88cc0a3a31f84ae1880ca24f1f2c406433198422d841988bb0a20b1d449dc85ca935f26bc88248bf906a22fa883d1d1224d42ae8559106a393445c912863f24510f0614e95d4877f0f041df512dafce0dfa883d205220e18e49055127a40a441c3219200a20b44148e486390c764902882d12d226618dc89349afa3ba26ba855d105215514262848503011547b610291df84f64cea8e8d1d10c7e19048ff51db852e00c28e4d2470c8649324d7d1db135e44ba3a2c4a50e8a20e42ed80c1052e47228eec6310c6a18cc89251db8c7e190492151058c6218d488251d1a20a18f488150aba21218fc903506da15630727b7c6411ede06fc83651cf9e7a075c81551a58efa46928bcc63b0c8248a2742cc2b17822c9462b83fb25de577a6ecc00b1d0a282c6ec50aba2f232ca78bd0ab05be0b8c78b50ab9e3e0b8485551cb8e8e5ca28e4c4d30efa1cda8dbc00b087603041d851b18c0a0fec8d84e378bee179471b51b1abbe49cca8a4e378a2a38da37dc0f50df5469e25891a58f0a1cda808c1d103ae4042053cde31fb6045c05351a1a00e3c6c0df9096a30f461c0e081bf1ee5) (ReplayFast.packedGroup 6 0x41da22dc00b21ee2a446d1882908b636f469190db1b8e11f42a281092bda22ac66b8d9f19f65a4c13280db1d9115160058dbd08fa200c0638d4502e2228c6d9445b8a8a06d42a2882908b646dc8ad445b90be2a446d1854521ee042406387c3070a05c4447882908b63a442a691770d5e0bd4005843b2bda104c42b93a7016e024c6ec892f1a5d15360c78cb50a9a01d442a8fa29d231cbc3e191b71bce104c933454d8a82189c2a68e90a2ef3a5431f8e8e91ff002c33d8ce11ba623fc7244545883a217c5488da30e4a1cbc3e183c52bda104c42b93b124ce0c3405b80c70bda189c8ee85449b4706bc5488ce3898206aa4f2c2f51b46039466b43b3a74e002c21d87250e5e19ec4f2830d23ba338c1d98d7c9523002c21d8a9120ed34ee299853b1a752a465488d85801610ec396871d03421342548c41d1521344eb5696c11b093176b6d8cd6952339dc392872f0f8631746db88292bda104c42b968d26320c3405b8a9123ba2b2a548c85f1522372a688ccfb1a22190c689515b801610ec38e868104fa4cea6dbc2f51b6e03b46d15005877a5eb26a7c04d02c5048609084fb02c5223e447800a8cc3002c01c8877272a4dfc6db8d6d0cc2335a388cda902be38fa2a2c00b0876395c697854488b70044005843b1c9234b46e98d4f08b609ac3884dd1801638fc696939d1af1372e87b8803001600e49a0939512a636f486d9398965f372ca6f82671ba105565978154974b40145d28dbc9a1f012c0228d0e9cef002c23d847d1ced44ee2999398a1ef5adcb6150db801610ecab6505d9b3236a466b8daf1b8d40f679c9007a9b6443c535500582c2057c6d34dcba9be37fa0aacdbd02aa35126a4c049008e3522166d56102c5098613382611b950276166809c9b7309b46dc4af39962600c5794fd98b02024a54bc6a514e100de1588036952732c454986c5152d3f2603a80730df935366a68da702a635126a6c15102ba35327dac27104c609a489d4c358066117a527ca4f18251b2661a86c89f2f20e49574f919aca1dbc79f4f419e8207340e090969e8340740dd9006913b401444e901a9e0346847808f2f03964072780c1b9036e3c02710c0fd254d2fce5f98e211e82407a7bfd0f9072a43923cec79d21ed166e7bb859b22313c760438089078d39b680481bf1e3938860e081bb20112fce8809063036e42f25e5c8510845223e239847d1cd9140e1da86d117960fec5f944758906120423a4331911e140c19890fc9c3f4adc2344d479c424bfc11c4b7f8fce2dfa349cd470d26418c1ca918285a758cc1694ab98c0217dc55c4d478d260e441c7903c98833e4486d905c97f33e5c7e483991fb105063a184b902824b5a5e1d20d22b647f46e68c4096ff1f8c5fc4afbaa8a47248bb46ef8af6014c57d45678dde351a169c29516fe0b4a270ce510062088611086b089bf159c9db44db89c2136c26f8f7e975f03d49534b9d8c6e43c25c6cc0f04b52dfea7592df061521ce4398e1f1f69223e0af888e96e72e345e18b7f173a2ebcb018b72a38f47cc8e3880923ed3ed687e815902ba3ed2905c03500723fe27dec5a70b4a022a778cef120393a867508fbd06c23f628e5cb9b040e472a902cb4f167a12cc5a048cb919631ea901c48125b14806240859ca39318e431b9102a3635a0466351a7891e366a020c74b0081461e10a873f057d427e84f98489bdf0bac6f74c358b0e30d28bbd2030c8644221fcd28326990f3e1fc88b5079d44d69c4890898df1f3c637512b8fae1bcca1451058a2e4412807c6cb201d43ce64a83a717c92f8e3f58be2a1a71da422150c98ed25faa5f1c7ed17c5431e1d383472edd427e4b089c91ebd229e64a88a718bd0c3e14e830ea13332dcbbb46ef8dea4c52127c24f0dde5d625f1c7e117c5293e5278c7ca04f20d41a487d52a8540460d68af8887f10fc62b42bb91a20aea807d897128a34324dbc9c5138653444db50038a264b127f9c7f70fae578203bc76b00ed3e3607097569ee71fcc1a589a4864f09b41934d939056108a171c2e305ca45d26bbc24d0615359e84c81cf203d1d163a28d77222d2dee6e1909b03b6400a4eecd93036e359a398c9dd16f51b266188591187918c67c686310e61023e04786c8960300d4a3c8a588bbf2c042ef435f86be1644aa34527823e149a792d0bf23e20734832435f86be31f261acc350b1a30c2608c27d0461235e04388d6981b30442c68c0c9e1f3c3c7b9907103964322787d0111e4a07347874fe79ada074467d4dc986c60e3c6e448199032427c88981cd204d3dc65268fdb20b13c8e7918fe720de072c7b84fe7839a07447864f8b9f163df40e68f108e931d2414a964c9f7f09b4af84f398f5a1ed44174205840a4e92328c6512226194484f81d11e713c8e79190c703ae403a7c5c1d11ef9221615988850e711d166bb87449efb3dd486581cb20e52cfe912908b039a434a398c7312389241659f89049dcf3e240dc90d29d0b130403684b694133a140dd8a089d0b432c0e28f269aef35dc7424eab866e4a92742ceeb202607248054dfb8e461cac3c94dc3839e07548104d77837606dc8394925837206dc7814819a94637ea328c651218e06e47b846518376071479140b391223bda049c0b30126194400585410c4e3a44745853318cd194604980b30a82189c7488dc30a9b)))) (q (q (ReplayFast.packedGroup 6 0xecc07e84950cd21aae42e850e870f39047088e2b1bf2377c69e8d8f055e0e1a32ec009076603f4388865d0d551c461d9866d00111aae7078f388cbb107c0044539821239121d9c0c70012069c3444109801619ec74b8cef1b5e378207dcd3b0015002600480fb021201bc1d987910cce4b321d9c0fb11c61f0c1d9837f0cf61a04a968688876703ec4718009104e0424028850300a645ec00580390086013c0088d4d10ee224c552826b80a6014402787c30cf619f45fe83832d9a27ec5018a07111a4cfc7188e491a6a3502084c00910be03ec1d980c7001204240b788e301f61f0c0d4826b06fe09ec54c86888a07140c13882651bd1140e71882631bf909ae084800925c203ec42f81a9033e09ac1d9c0ff0f224b32135c0fb11c62b246a495590012209c9d38d4d0022228c39787c32632200c0058039087619ecb4f9147268223f442e8857082e355405b914b1e82100428141098012209c47180fb1006002c5fe96cd04d62b249d381091a46369c6df853b1a71042642f88e301f62ff43e183832d9a0ecc13581af0e5e00249788cb5104e002c21d83b1021200446a68ac9274e352429c8de710ae277420b80ff1006197419994210a5a2f242b487571c3514e60058d2d1ba6392488d8e4084d7238c07d8bfd0012209c1d984c101fe1254b6687c30706200c0058cb50356215c20b826b0b4e399c19a94210a5a4ec4b498e3908fe396a135c0fb11c60024413885f076613045fe88a30f860e0cb6688570bda03fc33e867f29fa35fc29c8627117a378432e826b1d2d0ece005843b20ee002c21d872d0e3a134447180fb17fa5b343e1838310be002442b8417016e17b41bd81a102d20ecc2d28335165655846d58d0b037235f21d9c0b71726188c89f437b817206847bc40fb8f860ecc47180fb07020dfc005843b0cf61a048db89ab026208cc0398aa881f70ecc33d868112ca0ecc005843b07621aac0ce934b0012209c83b86670e3a1cbc16887312b6a1c4447186ab0766002c21d9077076203ec00489ab0036353400888270e6206749a587ad17ea199c24a80390cfa5d3c611837b050e08ec211885707de02dc98e8981138e11fc4c188111b124e52355c3b30cf61a043558965a36e08da355c00b0876238c3d68009104e2fd41d988030e621aac6918da71b521d5e29d8e888d570ecc471800b08761eb4004882717ea215c05b842307de5b3439890770cce0ec407d8803007219f4340867f05ea05c44d581af0212259411d8051006245940808c23263a1fa43ab8981138e11fc4c18a050d564104b828d2a92cb0bd4005843b0f5a2fd41438d4912ca18d4507865d85ea200c00580390cfa19fc8b28fbd0c4e53f4716917b20810ece004800b08761cbc3e1871d0d020ecc32e84c105aa238c4138a0106fe4cec42e910e94030024413872f0e3a0ecc26082d50cba12543e1867b0d0208dc4518cdd11fe28040cf92e1263217b46f38857102202da500c85d076613044f288e30012209c005843b0f5a2fd4340872f0e3a0b5433d82372d9a228c0b8865d09d6178c2c2842310ae0fbc05b8a0d12ca27746eb8bbe93bb181405b4965801600e433d8b8730662e8a416ccf31a8237946fe896505665644b1343b3801610ec3e183b3105a179c1c0482d87661a24004882d13ba03048ad49dd801610ec3e185e707090ece344867b0d020ecc06082368767238c27d96cd001610ec47187ad0012209c5fa871d0e4a1e4c4018a0d177e002c21d969f1b6e00e49c790410765238e41580088e631cbc38e82d1001610ec33d8e411c223a546ef93611d3d1c46a948d988daf0abc1598cd88767388c6ff876f1c6105c60ab815d1a550026005843b07663ce400481710dae29ac38890768daf1f0c042827f06fe5eb20b8c3b31e72217c0b886d70e230ecc42f903d1b0a002236bd0072cb105c61d98f3910be1f0c1c096692d9a2e9a004c00910be0ecc81e40098012031e005843b20ed00261d98f3910be1cbc3e1871d00124c6436b8a6b092e13e4260827904fe0b54388837f11c617b49708857018e02dc0b888111a8a36f46b694f91b66153c398481182c6181440889dc91c7217c6f348bd9a1e238c66646d7801213ee005843b0bcd116e6ad86431ac10026671800907663ce43e183812cd25b34397931910be200c27d841708b62b2ca2c80131ada436c1e58b7889f70ecc79c87c3070259a4b668ba510be200c1548ba7024e348c86d8da71d323662093ce77001600e417a96892da615340828127112e224c45e84fb04d25b4227dc6d710ed002673b83b31e721f0c1c096692d9a217c6db8b2f025600245008dca825736f46918d6d21b604aa004cdb70766002222dc72f0f864c646f38dd0825727f4095401383765b4a004cb2f1cee200c00596892da6153400485371c5258acace80128767116c0b69005076613ec0d845459b3255a4a948b1a89f70ecc22d8545026213ec5ea81628a8b217c22d8545154a4b8442b80c701250ece22d854503525a5c16b8829083a1cbc3e193192bda104c42b80b717aa05540638d4902e2223c1d9492f809e353a470c3bd1bcd1c4600580391c7e35e43888ce11ba6380c6f5847d0562012447048ab9b7e363c0db8d6291470b5c005867b20b91516005843b0e5a1c742a284d08a9b37743218dda8a8b116c005843b0352) (q (ReplayFast.packedGroup 6 0x116c0df8d10816f00247e4805300a2013c3da87c10cf619f461985b508de29d45368a6f14e21b14b6b960c811b2bc40048fc900a6013c33d867d14e62ac455e82930b3d001608287b5011a17bc0048725016e13ec00240b78f2204aa046c005034a02dc00281050bde0024005803908761ed43e0872f0cf61c74340867f13ca0b5434488fb024e0424b4b933b046e4b045d2825d06b604c4018808d09fe45ec2bc8ccd10ee57640b8887b26fe22c4058855103d618e467541098e5e1c7416a80090cf60e0c66e853911fe1b5c58d81091962600c5834127816e049a0b8c00b00723a5c71685731d15042600596d70c7255aa05bc1a9000b02dc2108004816f001408285ef0f6a1f0439787c30cf61c743d680b705aa05c43248cdd070a23fc36b8109196a066c6f385e1083e5b342fc8aee82e3049c05bc1a7000b02dc2f78105000a09843da872503560b445fe88a302e2521445182d70012002c21d88631d560cdc3c894e313122d9cb4986690cba2774084426189f21a2205bc5ef020a001433d86812a5a068413082d12d9a1f0c3d687c10f6a178465a83850012227c19b841710b214b45b980b71572395a168c41d0009098633d86812a5a1abc3e1838500121074b6686551d2e371c0de8d96825752144314005801600e4397867b0e3a098409582d513ca19241c18cdd11fe1b5c58d800508fe0ca433086850eda3364692832d02ae237c2a39672800b1b5c0058de51a8233cca958267000a055c70c84410dd904ae130872f06f6098416c87250e3a06841bc96cd0e5e1c7416887c307020024005843b2d92195470b8e491bca04ac15789ce86f749a432442d984c21c9438e82d906f313043c942d9820a1ed42f780090e4a104c429886284c3002416c86890e5e19ec340826124d21f6a130c7c3070a041400482d90bde0984b6681050bde002444f837b302e5a2a130c72f0e3a0b446db8009001600e421d867b0cfa1eb4374837921ee5a2c130848d2522295c73596828243002416c4105820a1084082812109f213fc8bd88bd0bde0024363854511f606a40cf8ba5082e1bf4a9a82a9065e538c1e58503002249bc36f8cd68dfb17bc09086c70a8a1f0c1bf800911f613fc3da87c10bda4b845da45458d8e041409084f909fe45ec45e8009287a2ff43c884172d9a19546e38e5b02564b0c0e28d1a87971cb4397854482430414210800b087617bc0828cb50d8e179c009c6af002636140d54013a87a105c00481a100262acc3e087c3024104ae7248dc71c6237946a08d9705ea05c41348b0080272ff4b66800b087619ec37e812b28b22b2c1e580132ad22df237ec0090f862ff41c096cd113d1b1e20e81048d5f00245b5412bada635b2082c105034a04aa330c0090cf619f458d8293163e2c72095c1050bde0024005843b025623ec2f3412b820a06a44f2872f0e3a0b5465a85ef0012002c01c867b0d0219fc33084fb09fe223c3578ba502561db4363823704664b041ad813104ba33340188877011a4dfc0588ceb19e6117c66f46c78e5e1c7416a800b007210ec33d8cdd165e23fc36b8b1b26da012c99646af820a06a465a819f0cc213ec27f888f13ca1cbc38e82d5001600e433d96970d5e0e0c66e8c6511fe1b5c363876d065a4db446f815f26fe362c39c8cea8d8f13fc357888f033e06a42f7800910c6214436386dfa4de1b7a330c0090cf619f437b878b0e5e1c740d482d50d0219ec3ed80090cfa1bdc360819f0f861bf45d2837f165e1984024842310b20fbc05b8981141a30944eb954b15551bf6004867d0cf61c7439781a905aa1a043ed819f06f2123435782610cc21b1e5ea815484c31a0433d87db0d8e0982330ce7713ca002c01c88770cc24dfca2c8c5d2bae344a2a2c01b27f202aa1c1c72f0e3a0b44005843b0cf61512082c1050bde1bf41c1471582b22c0237ec1a702e6002438886888c931f0c33d86810e6208da1c1c5ef0dfa1c7439286490f2613041c181aa8dfb00242f78105025605d438886fd0d111c4624a85b68dfb041400485ef15660dea324c1050bde00242a6c499293a1bf2082c5f10bde04140d3872f0e3a0b540f285e300121f0c33d867d0d02107c1c082372d9a227c093868909d619244b489bf0a9a216405b934d17711536004800b0caa3a3c6a08537171d049e38e8009001610ec39682d909a104162f78009024e04ac08283838b9e219a082c71d0e4a041400485ef024e04ac671879282572f2c4314127820a17bc00487250e5e19ec38e867d0d02049c0d085cf1b0a0b54961915b19ba23fc209886706225d2484c882c824f06ac26081050e5e1f0c093838524d2456a093c5ef00121c743928cb50356104c397967b05a20decacc830d2d6a1c42082d0f70bde0024005843b0f860b6473b8db71b0a1c541c096692d9a2cbc095889f024e38ec2a683832da60abc082940313fa21f238ac0090cfa19ec37b85ef196a216420982d921ee1f0c340875706b60e143ed8715055251641c1881115951d5e004867d0cf63c741bc47118e22379c3ab8aca902339fc0098d6c8eaf3f9c0dd81c519f10e0eb448d2284c309844598dce82571f0c1c1964702550ece004867b0cfa31d41d94731a2b60e02388cda91af206e46844669801600e417a93948cbb36a468481c71c890ece004867b0cfa31b2004c65d0012) (ReplayFast.packedGroup 6 0x88e111837e8c13061c74045e78fce542a2f0c7f915ba12322efc401195916d62018936861f18641874005800a3e5a2cfc0050ef515f60028d4689bf001426f4579800a3a122bbc00523490276002809c814f00140534575800a448a2b9c0051ae515be0028bc6856f001415b4551800a34822a6c0051c19152e0028ce88a8f001467e4545800a33da29cc0050ae9132600284c88a5b001437d450d800a2a6a1c4c0050711140e00293c689ff00142b744fb800a389a27cc00525a912de0028928891b0014525447f800a5c2223ec00510350dc6002837088df00143c0445d800a56ba22dc005096d1106002850c886f001492e43ff800a4b421e7c00525950f360028736879700143e343b3851e4fea1d8c60d27e221bca1143ad8c1a427a1c3c9b7251d0e0e075920286f7052c0a4802500fe034a1bcc8cb198d002e3d2800a865b071482b43299ec23d241ca8f04861f185c61c42f588022ce216cc3cd19890b463f182d0816702ccbc042d7a5da0014079914485a31d3c35342cd859a5e3c0e381c31e190b36a40912e858719343bb8f910ede3cac84242939ace06f40e1900884d75ed4663412b8e8a04ac5bd8eeb201509863f0880c84bb07245bd424f849e09740ea81c903ba3c5212ec24f1412428c0e88f3c849f093c12e8eff213509760de81c71e3d093e50491168467332cbca8c7e8427182488242058ebe0f3a0b8c5850c61058e0bc8f8a82bf177c999415b8bca454a01fc347007d0556b8c8a2682a31ec48e5412b837a370a093c5ff292504863f08b7e822b1da4187410f8f5e3bb2084c769049d0416161820481f720e45f040cd8fce203a05bc115086d02367e0940e807f0ffc730401b84da03da009c0e101990046386870a80171fbc4a540098bde00fa002c009002601d4038801b0b6e004c082800500360044005843b00aa0ec40cc934a8027004400981730036002438880b7011a0044392871d075902de05b80110026006c871408d803600242a680138212023400980fb000a2a5400d8011001610ec396867b0e3a19f433f8c230762066470f810f024e0482087c00b1d1e35046cb8e7502b65c1a084c0050022002c21d8afe811b004c07d800500220024005843b0f8619ec34091b720ee0ec43ed954114465b345c740138036004c0048005002205cc005843b02aa16da009c011000a002c21d90770762068c0cc808d0025031e0728884811b001400484f92a824b244fc827f070d004e0028e95001610ec1d890771d0e0044396871d0cfa19fc69e80130a6e056c70f8e6f0f22042408780992e79006e0fa8011800a0024005843b0cf619f4340801b00e601440298fc9002258346e38aad292246dc1194011803600247e4807100e601d40468005001610ec33d871d0cfa1a040638a93002218fc8db933b0b6e00247e4805300a2002c33d867d1bba54dc3428aac8023006c0468009020a00442a485b4818f002400d8fc9009e01346b581bf1a3500460048fc900a645ec027801100a2010c002800b0072358c6fc8e6f1d2a054413284270d4a1174435401b811a0014004800b087619ec38e8681003604ac83b8495236e5aac0af949d0b6e348c063933b02ea14ec6e3857d2922591c5c4415f800a002c21d91b7152a006c83b84950256023400487b50e5a1f0438e867d0d0219fc0af8581293a16dc360933b02ea05a42be96cd0caa387cb0a891d0b05057e004800b293a16dc06381691a8235ac0e189ff1d2e597c73a412b800a36fc17a801b011a0024005843b0b024ecca4e85490256022c0aac49520ed04ae0058005018e3a5423f80390cfa1a040a6816f02ea05a469e8e2b1ac6040c138893d072a095c6fc40c7801253ca00dc08d000a0024005843b0cf619f40638af30762006c09585e501f6590c9a580090cf619f46518c230d8a3272095c01b011a19f4002867b018e048454a8c23024f1b146384121801231f200dc00b087600141d8808d001219f433d80c715e659646df8e8705ea057c27f8e6f021214dc69e96431356006c4554109800a002c1d98a0b0f2209bc70840c7818e0014046800b007219ec38e867d1d2a371c74782f522ee11f4299815f18c6295c54a91b72b6a042496c8a0b0a921be473a41098cf61a0412e821304663792082caf100123f240298051009e001433e8e951bf239bc4f18a96818f048405b408d811a199c05b408d90c2031c002800b08761cb433d871d0cfe5e7c4d5819d00360232063c0090cfa19ec37b862f001643dc00980fb07663a3c05b86571d2e13fc73a84270a9615da05bc005018d023600282cd0361004e004867d0cf61bdc002800b1d0e3a5469e8537076500160028013011a002403a892a811b0014578801300123f24029805100e61cbc3e1867b0e3a19f4340808d034a069c0cd931908420b54119838519ba23fc36b8de713b22c14a9b408d8cca004e00285ef001201c403a85b7000a17bc009808d10b2025603780750a1d02362f78005016e2bc404685cf0c45023649780048027002c21d85e70e3a1c9400480051f92004c3c9804f02aa014c8bd801100a2010c00580391b0a06ac04a9341112e10741354013800a17bc05b8009009a013c39787c310c602344289267020a1074009819f02c50416027815500123f24029801100a2010c026800b007219ecb468fdf1cd6))) (q (ReplayFast.packedGroup 6 0x10e551880300e201bc028804f00e601d45678863190221446228ac700861b2c8c9908724420e64515417d947e216457281ad1455008e56d88570045010e2778a50804707f400b80230c51005e00b8861159d005e0fe8245071a217c2f88adb002e1b2c9a689c512ce283cc4a8a2a802f1b2c2f8934d138e260c354899d13864c5c021835b139a299c528853d072e115463c8a790c362a2cbe6977f2f6206040be81ff002d0e3642f81fd048a218457286a30c3a187c56d8acf0d961d62122ca51048a2b1c0fe838d10be2b6a1c6cc8100a601441c686c126f61af451583ad035a137409e8a32875b137420a8a42871b17c4640865b0ca6193c029804f075a186c731869927a214443a68ae514560e3429ec7cd14cd0e363f3883f138a014402691d1071a0e544d28cff037e36721d6cc810be2014c028853d0d7e2434395874d0b121f9c30693ed075918364d8862c8b13200c5178a1d17c6162229ec5f10fbe137429e8a2f143a1d742c4c83f138a259c93c8a1a8a7b1f7c20a83ac89bb1edc38e4415835a04f453e43ad948628cc3ae883f138a259c93c8a30848b218442f841514f207f420a84dd159e194c122865b0be2186c572853d157e2a041d68a5a8a7b014c028937b0d321b0439487690b110eb67af89c3262e01c4010804d009e127428a83ad0b9614d4563817903061a646988a3f0e5614f22c4c1fd0c9e17c456d8f5f138e25e44fa94511a1a278226ecc810c3e29c220acadb03fa194c122858914cd0916029804d009e420478684dd20f507f60fe885b14a207f4122860d1902014c0268603082a3e047c384ef10b221bc22b8abc882b0134029804f082a06fc0eb89c108324862306c053009a013c53f8a4714da185420a813d143d09160fe807100ea09142fa860714da1b5c2a9c8570b6d09160fe8c8100e2014c0268aa30aa6091430684ef246a1bc46348a5b10fa21e2306cfeb159d154e0fe855300a6013c2c2857b14f1154e551804d00a6013c20a85490aa613bc82a89992469154e5518c8100a601342a98ac7159e115c7f592350c7a09122a9c5170a923204931895d1292183455e84570fde21ac2a9460d80a6013442a8feb048a161c2c68a5e83fb223c5288053009a013c572860d082a299c28a81fd11060134029804f0c1a105424e86d7257e19ac56d89c11ebe06dc4ad41fd94ce2b9455181fd0fda28aa441ca790c1a1274029804d009e4c2428b89c3262e172c33881cb0cd6220a447c88f1515224e22b8ac6911f2b94528802314ce014c026804f0c3210544478a79027a28aa447c91f2fae2b6c51f84b3145522361fd9464910b247c2db4631834a18c2011c5ed004521f6028804d0d4a3d3c26e919090f3014c026923f1f1e1374925486f94e6291c541486d90da297c2c68a5490db078c2c38a7490d729cc2c38a5c90cf1cec60f43a98ea60ea2416c51d10721fe4699409f8e8e027a26dc4db23f5206e0d884b50369204679a81c703863c1a407c6190c1e3292406d7831dba070c0db90ba80fb01f4606417182e247048e1863521e1201e526896c8fe318ec5ce42d18d960b444a287028fc7025c1a983ca8f8f009c1a983bf043d1f0e3ea97b289cb18643ae80cb09c91f067e781ae8f6b2f540d947ada57a619c24780c1221e58ec51d80408f570d2c3f68bd88e6f5cec39b4793880a434ca0345e98bd212940fa879330ce030462184310a4a2d1cbcf84bb1d191e4e25297f930f11e0688e8f7b037e41e23bdc1d5039e418a3b9cd651f26284a3afc26d04e21dca12ed1dd04b91d5e83a81cb1eed1d268768f55037242c22b5d0b920ae072c7b040118faa14543f683470021117622e856b26a51d1631090548e7329340cb94ae8e6f12040b088788e630124a06472f90da06aa396c3632e8234d21e3c09704fa59243eb83c682cb05949d84609859e370476187488adf14d408345579c4a1644820441593ee3c4219dd1e706c63ff20f7c64323cd038e31d863923c1036e07180db1e7900262ab932f01821d2c0f782992ab62edc00484152ae20cec0c58031089a13442b787af254e330a2b7c44d0e96341c2684415a65e07bc197957101820a64aad80090ade499420a81ab026a235cad2844d00624bb405d41ef86ae061ca0b4009976e237414c92f1265e09ec06080090bde07bc7fd81b1089a1822392cc7f137631da173c7f105cd1c76a34862c874b0e94b11882e8e231da496b42e78eb6090c173470d837e392a385d513195d1bf61d089468aab0e9c82d439d873a201c2aa46fb827a179a37cc48f30cd1bb63058a4088bb1174975434d8306183c24e834c8c9309d432446e9874e3c0236fcc1b16220f9c5cf421d892a087236bc04f279d1396272893528891b1e42b83868d5f036406a46a78ff20e221c3ccb13006319a008c011070d1a260c185150c220e82323c5870bca191a340c0cb07fa38ca03bc23b062e01da33fc5ef0cdd19f628a867b8bee37ba334c28d06920f9c6f646618fc25454a9893a08cbb19d43f790031365191e4b08871129a599432381b72679195627786f084470d441114649ab5a34da25dc29b23b512b625d84ad079918c60cf888a8c4735a43d58dc4855b0ab48f2427784ee5d0a29ed4bd026909765a1853c82571d1412e812a861f246c18786111235185e5f38ca30966306a17ac40305e9) (q (ReplayFast.packedGroup 6 0x47d2371c77b217a076c80446d583b60774781450d8286052429081190a19165606082cf1a0a165424783ac8da70bdc976452982de14a234ad189188241c41ca91d28d170264253454b90d61fe43d485830a96147c3e383f48cdb0864ac0959a8c2b07bcbf9440f871e0b0420780688b9319b46cd407b856201ea2bfc27f0d2a4952276d5a708dd13a642b858089434ec40d544579fee3e940e68fa0888747d483181d91ec90f562b48fae87272f540d187ba86db3df40e7c36d03a6073c782436d9e3e076480543698ea21b8a005c4e9027a185422b800a857f14742bf95fc83cf0fdc24e860f030613b43d087950f361e8c3cf41858e762912092c18510c204920c2cc5918fe04940f385b90bba4fc456f818512bd079e2f28cb2830b1d0c4198cb318b212740c28009165204345b887650886514a0c2cae3030a30bca5281e716e106165e28185185d049615f8125001230ba15fcb290e7e0afc3398cc916e20a2c18e8c0307fa1c6462c42bf824a30bc5e28cc918b231fc28a86731066300c15f8a1119950afe63f82bf198a0024594836d301e0da21b6c7690ea612744af93a3126a357c36097eb08a60db430784e286db13bc1b4c85f19650afe60183470a2a1a0c6ea867310664e1c361888112ea357c0048b28824b2f1466482bf07921a0c63f8dd512de2ca41a4828d30c604920c2c6691651049614682150e760d244ba88cd11d21a2c6af852b06da2b8c36986d5024a061215fccc9294a19cc39d8b7109da31620c2c28d07ce0d2410a873f0a2a1f4c43d8887030a0f5415f88cf119a23ac45f890306d2577c402839320590f561ea80b0830b0a341f38349042a1cfc3e98a1919b6061405843d587ce024425083d489e3182c27843d58a2a0a341a48a1907aa242448593a312c249b429d85c88023184400848dd854a062c99048b5afda0fec45a47e989de1fa430094d6918f1474c388016902f133c40b48bdae7e11f40d748b38e7a0ea2455c8d7135d228e14b90228aff14e42bf489f97aa06aa44bcbab1781224ebd181b0911f4a7c4b847ad8eda1eb231bd21f22f2445a19dc33b240d01be03790fd21f618dc87f407d8c5e01f2442c3ff0269220e395884f259d15ce07a857290fb2c5483747a5b0961e941fd949a90f31bd411693348e73107c20c87388dd71bac004486f9daa43d40728ec08ccb190c31b90a48cc712042429236886f1cac39180f5086d0ade0b482b68c9f193c33186650cbe19fa3f1c581135d005e00b87e28f8f005c3e347ad802e1eb23c9c0170f2517a600b85e88013005c00444bb802e12ea2f0c0170bc121b600b8fd889c3005c2704567802e159a435c0171f79057e00b815e90ab005c7b843bf802e0efa049c0170125142600b8508814f005c053483d802e5cba3f8c01720b103ee00b80fa8717005c1c547ef802e3f722a2c0170a89110e00b84428eb3005c54c4727802e27c2285c0170a151c7600b89d08a03005c28046eb802e323a36bc01714751aae00b8c8c8d53005c4f44699802e3212338c017137919ae00b8c6a8ccf005c62d463d802e314230fc0171859184e00b8b488c1b005c61445df802e2f6a2edc01717a116a600b85da8b13005c5de4579802e2eda2aac01717050d4e00b83528a7b005c5b144f7802e2d2a22ac017168d105600b8b3287f3005c57043f5802e2b7219ac0170669064600b81908787005c56b43ad802e2b421cbc01715990e3600b85a8842f005c5614213802e2aea0ffc017156d07be00b8ab48063005c018408b802e022a094c0170785038e00b8a7a812b15e422089ae80eb38d48de407380e636c47bf40739de24082038ce35237d01be07181ef23c5015602a92250c86487a02ac6390251014e90e91792229014687a87f121dd013e3938422809b075c809402183863cca00bc095002e01440378a8b26a2217c22a401f8ea240a200bc5b9075a025400b801f004228d41fa8a2080430144038806f03ea0254026804f080a085c2ef8a20803f014403781f500aa025441e8021003e0134027820d0c5a457200bc053075a025400b821280a71274528401780de07d400b804d009e195c3384051875a01bc0fa8095002e13ac52889f52782100c30989c711b224d40ff8acf00a24964a4589e11516063c621405183fe2b3c03a8017075a294404a84030c26271c49a88d900e213ac029805100e628fc14792592916032ca5389e11516139c18b80c130ce0e341678dc10d760e5c27b43ad80aa29e210bc055012a20f49a8862c83ff005c282806e80e3015410b406f80de005c03a86ab00e2025441e80550c5501c602a838710da01c400b88c7012a01340278605059a422c7c4841903ae489202ac07100a6013c03a84150af60eb444283ad1546014c02784150af6161404a801709d62a2c2fb853d03fe2b1c02a83f88a7b0eb4029804f082a3bbc2bd44dd9b7618a220ac01700de01d41d6850f075a105404a883d0c52063c42e8454875b0eb400b4415802e0eb420a4455945628fc0d68ada882b025441e95b90c510eb633386570dad085e10b809483ff01bc029807503fd0e5e029805129990e364498a5083ff1bac287409595ca216c42c809483fb04f42aa4095812a005a0bed6ef2b0201a2021c63d1209008e2f68628802f005c0fe8023008605f40ff82458c5256ec31541ff90b2) (ReplayFast.packedGroup 6 0x3b04073912901b621bc06c8dc501ee13b4887834283ef21bc76080e70f2244a207bcec101ce44a406d886f1b8a0b6c17b82ff05e611fc873846f1d82036c0739129175e4484437801b226e371425684bf0e8e4474899842701ee125489785330596248c464959b03ee07e49d290de81ef3b0407391292c7621ba00dc77d01ee006cb1e886e80371abc3be8dc50036445c13f90f501be3cf418196b484ff12c476784c30ae9006e3be80f72c7a1df487a80df1e7a02648d6877d0f161df424b90f501be3cf403086af07de0b6c13f87791b8a0b04873828301b203dc25882c50e5612f488e8065175e448426b84270d06111449188c900d213f486f86a3050a006c37f83bf21fd0b1624b859f0a1d0b0618382c080371de4260913321ea0fbc6e284bd223a0a141ad81331f6e14ec00d838f21ce4b7c160c30108810a16b1082c5266e235a07bc6af0efa0184032806301b2371431780f721ea21bc06f8f3d097a130488e91332d6a0b6c181911704fe0b04401838d225e14cc89d8829129e43fc487895508920d6c1cc86832bc909fe88b8279050a09fc87390ff21be0e64207430386120c0c2204399a1be43fc1b09108858303dc43790f501be3cf43be84bd09825ad416d9133223a141424b806500c637143bc86ff0e021a8c3b4868308820c0487382830496230c48784490a7614cc7db816f225d0a0e1cc838f2056059c87f40f78d5e1df4030806500c63b3c20a878f05b617bc899885f2a2e381c07b86830d463b0406d82f705f6439c88b841d28fe43fc884838f0496230c460890f11ee0b0446790df2b9e4474299844881ef1df435784b10f1e17bc8998ecf05b60a0c20a849700c603646e295171c0e1a0c35187691256439c34b868f2b9e15d488e857d222e0d6c285813321fe51fc7db838f0a6603da34bd0df0d2e233c884492b9d9e381c3b482ef85de1102357c6af01b6030476046af8d5e558443746af865e1aba3bec77d21fe1e14850892b05fe44a40738ec11b8a0bcc19b896d12ea19fc04a838692eb0a0c6e290d50e8e0b5a4b6c785214224ac17b90e705f6445c1c782ff2252039c7608dc505e6116c89984c9223a01840318803104e0ed489780951202255c89d492ba252039c76096b50f09233e1b383611f6e05b487f4785a12644a40708f3c8efb1074850469183363b4a335c6430c761dbc928407180e243d22fec1e305d717943e687e10bee233c28a8a8f068a0bac1d18381127e5f1a2f4c1ad17e1174658d812516250dc608883708b470fcc37d457781ca0acc1934573a19a43143b790b0843f0d4410f44b99e2e42a41728f1887b73d8c77b83651e8d0ee63a585e8843b414c894414f829e25b20c8cf9f037e3bd201cc73910c21e143c587910efa532442c83db043a0d3c1ad883b01260ee4526837f2c2a15ccaec95ad1cf20644316854109721304437803883230ee4b0a8859043a21841ed80930f0a1df42bb86710ba206422bbc86110b20f6c31543b987760ee4284450b87760ee40454437832e1e1a1edc859069e0f6c98c92cf0a16087441d94c927621df43c5878510c2104c2bb837f2b5a5e5cac7857b0cd618a21edc7910b4610642858509053e168c43083db086e0ee45268bd52b761a4444545a38a161424a57834f0b46065c531827d07010b8e1718f4f05be3d72285c3bb026629321c2c92b0bfa2d4210ec34f043a49ec1a7821d070205d41c2827d0a1508760b7885d0439211e140884692db011c01a8bba92d35d0c98949658eda235a4afc85111421a420eacb71019631620e7c1cf03b607740ea8ef892b70aa4b1044db88d2136a38fc71b23fd182678b90b084ef020413b42d5852a0b5438f8608929745648a78367239925168479199072a47aa49ec18f0ce124de3fb9298912340041b191ea8f0f067c04940398c9a0b34bc3845f0f0e00e440847878c9a0b3461a87b28eb32e7c5f383a7194518de44b91b08c6b05945ea81b481675e044488ee9038602ca319c74309a1175e527879883e724dc430816f03fe0cfc1a0833710ba108420b88590f0e16041c3816f0eb207cc49e87350c6618a42eb8b568c67014c12e8e6924cd014e02986370c6618d4888493d892205bc3ac84cc926f05bc0d4886103fe124419f8759084221643a1819f09a212943148bd5111501ce0398f9d0c821a52497c3ad2749015602a9113180a445a495cb5b0be62d521f4d4a107d124a695281b0923f246c2998e64923b20c43f68d17251d246e8358f6d037e4432486cea71d6a06fc75e48ff90021232422c15928111e9642289c324e225c44b087a48d7f5764a8781aa8d731afcb0b86b891f7462c8dc82e11ee911ae081846a8f8f03043e342bf90720afa463c8351ee51f2e41c88c68d130fec34446638f963e622d6c4930b5911de23b8662886f1ccc21b46598cb23882306c60d001123ae1678bc291c701246e440fb812e03ea270c5df09c1237e28a89b6919f20cc71b454583de151227fc02509fd151e40e8546919b062c01848bf831e18a2443c62b111521ee65e81251949201657c8bcd07ce2dd23e3c74b03de26e4a28479b82ca1e6a3d4c3f307fa2d021c8cbf907223f2c1ca8f9a87230e441c78f948d2b310434a47a396562dda3cfc40307fa30023cdc3df06ae51f23cacea11add1dee8088afc8dc71b8c83490c1039a))))) (q (q (q (ReplayFast.packedGroup 6 0xe0a010c1d9004111a614f945688b307d40d7444988ca398a220cd1f0f0d109e0228f8c884b161c32a440f8a7e38f43b7840f084a3ca40e68eda884b075c0e89014881f38f429f876f0eae15ca1fac8110f010a4e1498c16878b20e4c02824c857f0ef415f43598ba61c7218fd037206a190c80b421384260c7c90985351fdd0c7e29b85331fe9084e6c3922282bf084c151815f07ca12a4255830b86ae00c215fc839078a207c28183f510be215c20e841f0826217440a882b105218ac35382bf0bda184c4428839035e06d423e9561063e0d64b18830b0d620974aca820f18ce247c5e443f59072107c415885f10ae20541e2881f0a06553c2f68092878720e42918f4c877f440432191f08407120c242820284df09bc132903a876b441c2e78afa849f093cab0889f02550e662b282b6871f1db4431438d97022f045c784b316e90dc642d83868623252c7e142d399ca2b0436286cb155d09360d881b50a4e0dc206fccc1158a309205dc0bb01be3b441578ec681bf0ad41599140817745548d182b11db102a628e855b0abe093416980a90176378c20c885704ba0db205dc7c50f5e1fe41e1841924cd02a61fa82d3049a157c2ae855b0a3e14743e285110f5e16942d085a708421fe42c28c6910ba10641fc80bb04b61adc2e4871b0e561ca49a2819b015102ee42e80bb0332066c2e484a6817709fc42b841910ba04a40f285dd0b92039486c80df034a49ec05d839885a7547c126c5a50b4e022c126956108420b4c20c8d76849b1f14a29855f0aba156c28e87bd0b4a1084126831105a6009c6f1838c849b16942d3842101160e3c013824d01a61064185438f8a3a16842d3855b0ff251ec2ee85a50842608c3e281a524f6178ca29855f0a421ef4288812903ca16141fa82d303de0e3c29684f90aa2134418487650ace0e661cc869320c22fea1cccde70dbe20144b787ed0cf50e3e2108747098a08dc6e68b1b0ba231a420c88eb19361004402438d8a9606ca188c5a50b4e03c404585a10abe1ebc3e287bd09be156c290851d06220fd42a5824d036603c4a3584052e850c4629684a685a70fd42ad8419062206640cd82d286230a84188872926890b4e2d085a718d21ebc3e287bd09be432428e87b70832514c1c682d3061658cc6f19299263637340878b1b2b6a45a21c6d47b0bb90cb609e8c0280eb011c0a98d3e80e3202c9fa405180a201c431c8074860f04945d943039876313217fc5130fa2231a0fcc62103f10bf625c860885f317ec4d142f189de14c2177c1790c79010e3b9820f00862f22032c065203a3cbc0eb90f883a720cc0e942e3892649da16bcc3d1862301c2598bd28597531c5748251181d0b163f5851305890b264078c470c223162163cea928161dda162c7d5284d0b06202845884a71f9416041498292052c042802d0056094c35c42c18f9e0d24376429d8e9603040d881b303da10840f885952f8a3b0c26a848f011608a411596f6852318d43da428588e650d2141c03107ea350a12fc2911991092e24b80fd0115086634489c283f31ff4b8587ca83a70d2c1f98517312613c428b989082fb47643a580c10bb6228c41e40f7899e1f02072c2e311f5037e26d849b0d2a2cda026c16306da013479340db8ed64bea04cc1c503763c62034d11f00d207740e48f2c80d33d740e290f480cb393c0df832c80c7018c78d90bb038e425a031c0631e5e06f47b140638372074c87f401b8036036c3c240619492177a00dc6af00c6006c87380651b8a018479e80df21ea09d467682f905dd018600d90e700ca03646e280990582034200dc0db1e7a037c87a879100d2371400d806501b63cf406f90f500c2039486f81f9226e03640be911705ca03dc244848f17d6448488e82a90cd907de47c83b682fb036c79e80df082e43d2034c0db1e7a037c87a806905ca105c88b40e5858e09ec2588ced08de1e2425e91ec80d3018406d8f3d01be43d403280d900c601a416389a680d3018c03080db1e7a037c87a8065003644dc86f8069118622e40be911d0d0a0864b7782a916be0e62031c0db1e7a037c3c890f480c3036c79e80df21ea0cdc07290ff00c20b6c06d8f3d01be43d4275806301b207dc17e9117071e092c46088f704be44bc24f92cc84bf006c709913683ef036c79e80df21ea371403280e500c20b6c00d817d223a07dc13d8db5088107de00d913721be0e648a4417d897a0192072c0db1e7a037c20e90f480c3036c79e80df21ea006c03080d90d46312424481f70e361c4417e876508d211b4953911d222e00bc21285490c5e17bc07b913302fa14f4072417d85b63cf406f90f5065e447400d913723be437c34290df073205f20fbc0db1e7a037c87a86a300363124ac780651b8a122489b80d9097a1104261911d053a0bc497c91172a5a437c3428bf101ef0e3c14190ff0502022a072c2c9225d036eab0806581ee07dc42d80f710be21bc76080db050a097c87380e7225203dc31780e5003644dc030806500c61074a3f841721fe445c404838f198e0ed448089570b3a30043f5801f0e7a2c92142c0f70bde3b0406d886f01b20cbca1081b081ef3b0406d80f710de37143a582d684ff1fdc35e40f79d82039c894886f0f223b0406d80f701ce44a46e2872110de1ca42a690e700362ebc25286bb189212bc611913281ef) (q (ReplayFast.packedGroup 6 0x164012947d00ad00960038bd500920c1418082db00b2012c2c286d32ac2000c016802b004a045c08c811b01a65cf41f2808101ea095c33f821d116e1ffc4bd80510c8601bc0368ec1006e3efc00b895a80b3012c2c280490da65584003805900b650740b3941b2c022f546ab802d0056009408c8301060a588c069973d07ca22dc3ff80f526d619fc10e976b00ba25ec02886430cca3b0485180c715f501760158e5923723b7c865911700aa13fc03d83c722bd012e02e80490da65584003800300b6012c6ab82db01460ddc8e18ee5037635d48b341bb800e012c02d800300925584369805d1aae0b6c051837723863b94b1082a92be1028e8dd8ee32be20aa4158962122c5017602486d32ac2001c02580971aae0b6c02e8e7308ba48e202ec0070006016c1bb91c31dca0f44903405785ee108a024c049000e035c06a80252bfd003e3b6800e8093012c024918d2ac2015c02e973d0052028c052842121660c34ad587111242134202ec04921ce015c8c5805d0092558476682db0006016c9ff91752be20acc8c2405d837642b202bc04905f645d4ab08ecd000e015c85693fd00fe4ec202bc2db00b625fc1598049230900de02b805900ba3b0487a8fb3006e437a0d3ccbd165208545e24173a9325454663416387820e1a083c563071218a2076c1f502e616bc23d842103ea12542458491093211c423b8419020e107c11c81a705b64d4cab08917060618ac905840f0a7e38f422b816301da460442290ba834f08e40d381f50b02107c20c849510ba122c2488499020e5ad41c593530842245c401847101123c3c207853f1c7a03b41ca8ff104b22fec1c88693080215ac38a8e890a76430a1c5c2392d6a07d42c084190842125442e849908ee0e2a1cac2ff2fd50e2ea90840f199108e620f841903ea16040f285850842041c23b8499092a124411c85ed036508e604486250a8244ac1c585c524d2356411c8dcd11d617441ca8de688f706640cd8fd088f31894429447783ea13a20fbd57b03ed111660c8b0f07ce2e5a019c033208d10f62f8893d0a810ea61aa8476872b56d436f84790bee4532087d2d7021e160a1afc35f070d0d0e39a97bc85ff3cdcad242f18c020bc2163c1ed03e2022a15dce5f124a39b213dcaf70bce2c9a108cb65033662120dbc1872dc1055e28380bf107904fe2aa874b018200ec44940ff93ce3bca07cc4ad164902b6a4b80d280eb19cc17f406985762422033c5c109c5017e2fb938c808f14542fc882280670b84788400d801a0c745b6400d87521db4006800f8c9e218a006c3a909721db4006804702ae01a420e88630c5e003cb5a8928801f0aa4704800f178212b4a4480ad2aa601941b08160801f0aa47048beb06b6192409f87bb00ca003c1a1827b1b1a058415a819d1219003e06c80ff01f21dcc0338161121a00cc007805f204243941318074801f05745e781eb0b3622bcae794d326fe243c48d8683016211ec007844480cf0ad41348ecb1d6a019c75e4161a1ba40cc0df8f4480d3055c023800d075212e4154842300d25ad405d8161095a30545e04161884609f4b5a9489182a08c20abc3a90eda07d443140478832105c02340ad97aa4ec40d740478752103439e8413008e2f545268bc11cfa08445ff8b6d19960a2c1488841015a150c4e3404787521db4431862f082600340ab90e92036054c16386570ca643bc8788481008e5ad43708bff027a0e5490090e112a656b421e90d6808f054c0238d831d7600cc15a90d72b5a43846dc937c82af0b1c20983a90eda218c32b86530662055c721904f037e502c7ab415787521db4431865302ae41440db81bf216a502c7ac415787521db4431862f01d607ac458938309721cf49008bff027a1fcc8248ad515b2332c95a89d4801b0ea425c82a90eda055c25888630cae194c32d8413082e18bc8d491ab2336003487580eb02c207ac4589383240215240a5904b027a2ffa0abc76d097d01a63b680690b7e02648768f5510c6195c3298bd5264a011431791b3236a5d4c7e9854912a2055a25fd1a31c12108497691011eca1f240dc93b1217912e659d879f16dd12c620c841721d641fc8d790af11ca071c7a944ad87ce30aa1d4cc5716da0c7442d8cb10e7a0ea44ca88d3095912be03b8cb930621892256d25907fa2ffa255c6052a4d12a630b8c60893f50749af941a88ef1f141ab8d010061080e23a820308ee491223fc2e30ae102663a48099212a1d2404c81d11e5911ce1458d030e31002e6498bfb16d231540058cbe80ef216c03b446fa202407c42481db221101de3fa838708de11cc03b87f508fe16342c38bdc88ff01dc2ff87b930361ff4424884b244a0f7ca4f908b0382075c89796111f1111ce3fe905488df212403b87f50ffa1ee44259453293e17fc09e907307fa2db482a858d211511b6234940b07c90e0e04083332fb101de3fa87fd0f7232542039461161e0e0c5cb87cf21e601dc42c8c9280ef1fec3fe8c9117ca1fd464a87df0d961d3c39e977b2e6e57ac03b8b5287071ff43dc840728c22c3c3fd8c9117ca1fd464a94c916a621648078c92865b18a4127400b84861d6c00542a3857e20ba0eccad30d510696151931326420f7c39582a506ae322a0b5c32d192d041e0fa816b034606947e885ae80d701ac1b18e890b2e041a0abc157006a) (ReplayFast.packedGroup 6 0x2fb204cc0050842215c203885b070e0264127819f096a22acbd64099800a2f5420382db0842213401b97ad0c1a382201bc83b26421eec39184b6800b06f4203885b00ee07c401b8853000a06640cd8a36806f101c0de82db03e22d143cd94890016026418e885b01a200dc78994330112143c20740378016026418e81bd01a2101c16d81f1168a1e6c9978af9083e0bf41fe8329039600da068c40705b607c45a2932f2912216c0c7819b01a2096cada849a81a3063c0688624837b101c0de81e900ee214c395849f084507a60de883b084614e43d8941d07bd06f60de87bb0132216c03b88570316063c0c39489084607a442682db001618940718c8b1e3a517412d94150a1e1dcc3b78f3f0b3607040e282df1df907a60f488b710ae002c2118f1d28ba505428782c2837b215c16d885b00ee2d1454680e3095d03f68ce904903ae3d42078c81d08b902662038098817706e40de8f5c813302ec07885bf0132507421140f181760b6c078940b113903c623680d50f6201fc28640bb85b602ec0788b44817702ec0c78211293e38f205dc0bb0f3638f205dc25910b6062c0c3816503360664a44803104be03f405d8433090d02eea4482db2736096c24d8009198656d411b80bb153e075c172903a81fb216c0cd8199030e062ca44803104be03f424785c881fb03f428784891a01097ea4487c5072e10c4933872309a9096642d8077012e0d3ca608883080e0fe423c4255832e110211cc59105d5082e30c85b483ff0a0413b41db87f61e92010c1db004107ce28f844881b7102c06d41e980ee32e20ecc5f30c8d06962f2867c81f7173c07d40d1a9124e6c0d2846501a106ee3a3822703b10526a44842d25ae0694068c187119902be0fa813e81471d2c81291a709a900feab08893014206c2005c03f00160de202dd3fd0142005c546403f90ae33240058c27007e32bc02d8ca103060fec057400b8016028c2038bfb2912315406883e1264206945b4825b08d21a0465f40d18316061c0518bfb00161ff420380e3177e0d1c62a9489007e32bc02d8ca1106615e463d8515301e1f544ae94b1197e303c355828310ae11fa051cbfb199200fc657805b1942002c05180d102f218f466385fd18f50346664803f195e016c65086b5015f226c63d40a3999200fc657805b19421ad45df85c318f500fe62a885b1992217c66387e100b63284aaf89c3262e00fc61397cd18f500fe5fd885b199202bc42f80d102e627144b388f31386331c02d8ca1001600fc5b480a32992501c1f09489177e0d143e2811d0316179c6378031026e16142248cbf2f6231ea01fc85b199200fc5df8097069e31ec3758b23029232fc6548c548293216c66480af10be03440b989c3262e016c650800b0cce554462a403f90b63324057885f01a205cc4e2896711e6271c49a8cc700b6328400583a7068e625401f8a150d8232fc11d937b08a6450c62a40d190b61ad466440af80b632843078c5480b7002c02d95f3195d016e02d860318a9016e0688179015e332462a875d17f6100494789c324e2016c61389eb0f562c8ca528b6881a3002c068861b015e2d5a068d7cf001502bec17800b80162fea053c0751389002e0578cc90016309c0538857198d002e0578cc910b632bc649800b10ae5324663870b177e31bc4d69351125a29a4650400b80162da41fe80af1992324c09e876716d201dc649885b195e17fc62a814901960344788815f81ae355c01486b881a3214431294131e0a502c0af40af9926315463d85130eba339c2c3826b10be32ba053c3c9119502761f985ff0a2e29a40c186fc80df1ff4429876b049e502c02a406183d2410202ac05504163dac0e291f480ab440479881dd2211014e03d838c800b01dca084001866e0d0406a8053000a00040cf841708421eea029cbd5000300142f6886110b2105c210832d00a620ec3bf8743082e52242bc83cd054a00142f1833d067e1074526857d19ea0cdc7418341168a17b442e8861070e1e343c88859084206840c38d7b0c6600c4225844d085a07fc75f814d0c5217740008169195a01ec59580ae8003015457d806f04aa080c7da88e310ee44e40008ecc80a700142f6885d10c20e1c3bf879110b21d0c20b842100c2027402980a6813b0cdc00285ed0842105c42c886104ba018495286290bba32b2030c5ed0659014e314806c800b0cfc19e878d0e861e44569841d066e0d04068885d10c20e1c2108005135e07cc03081b5035e105c02988592de60974a4481870e4e3a0c0dd80730f45001642c88610c521d0c3c88ad310b22174210886110da0e1c3bf841d067a0cdc20b88392b7213dc2529809000a02740ce880703760e32030c0611ab1087606f8c76842b5ad40d8420b8392620a0ddd61510ea3d2c3208310823729342064119966a0f5a063c7eb17c902be1838ba08147101412f405780ae2c9203dc05d1a5101ae43a879d0fb20d9472e81bf1e850176bc383630165016e27b818f282619c202cc36300b201ac2c9858f12d5016601a85572729000645c937f06c20ad400080ae80af12b45e0404bab2a3fcc96b404984ea045c3dc820b1d0637cc2089442806f40fc1708f04805b12ec6274025a0d247d40e09108800701246ab8049060a0b6c3699561000e000c02d837b004a46e476f83d123e900960038049060a))) (q (ReplayFast.packedGroup 6 0x1eec97680f310ae18ac199886a802700d4089803f27fe42744158827100601940688159002e169c2d280e3066a0eb407597ad033a004c3248b092eb103ae032827102b21dcc5e48d5107aa1cb48108f6f01d62f3a071c35b06c65eb41ea4035ade6067c9ff909d1056209c401806501a21dcc0ac8d5107aa09c42418363076e068447e890d08361cb4782401388464ffc84e885710060d6c00981a1033e36345cc96f31cf201940688773121a354413884830d65004e4098113002e038c00985f10bba3b4c3e540138226005c0bc8813012e32b431485610d4e03ec1a2843b0025005e31583031959004e01f838f105629244098113104e0c340fc8013299213dc246818b281618a41fa84310bbe5d82009ca4900260d640c680a101363f4425386292b6a1ecc78482891a51004e009841727fe2f22009ca490642065400987c50baa14741c08255245d004e52484230642065441c840d05b61c741e580170bb24e7c0b7862b06e64a642b081b51aa23954751956122162fbc0c882ab006a004c7c2836b1eb5004e0df907d21064114352801286430634050862921a105be1be819d02de0d443df8893002e1c742d4939f0c5615841a2818d031213dc0bc832108461fbc19a864904ba1af41ac4321868a06340c484f702f20fbc20b8fe10642510c1acc5df18a60d645f48c1d162e31cc6594359a0320d641d58b95181644f41788c2e875740645948b031e420bc21acc90926b64e8c4e58d710e4a33144108cbc83f3204c0d881af2ac2222c3dd862912be20e41ac854682275bcc5ea81ae807f41543fe8005007e62140fc862125a612d40da94772de634a442b8413075500fe82a803f10a215940028113102e5e945e4403f800a0f1c01f83c0878f2f540d781172e7d0f0682a800510b6222c1e0816f033a0f1a1e0c85b1a521ff441b973f117a148404b881d29e20eae02e838c8227216c08990550ffa001441b856510a20eac04b88bd02de0f041e3cfd10aa50f06ab08fb08757206cab080bf01820bac6f386df0ee617942778c36822741541d5856510a2044c04b81592ac2206a1d5d0550ffa0014a3d83ab012e206cb5a8d2925c23e9a1d5c7fd106e47e445e8bd507fe34a4a358292822741543fe8005106e1d142b28851079e22f40898bf328d605621cbc7cf17010e165dc86c3176105663e48f3b0709054e0ae815302b240ac5ea8fb6872b3d8c1b18ef6872353b4167987d0e3d0e2e22186d520d2075c7b54385ac12407a0eec0210392077477d4379892e14b21b8c1330bb508f60dd8fed0d5100364bc877509062364bf488d1051633444c7934f001a08f41b84377801a2c921b8c0ff1b4243a44c383ab09b2109a1b2d89f17d10d5657c8afd035a2c921a0cb29063a2dc2053c0a712b10cfe2328454867b0f3c3134337874e036c6a5432d994a2ca462c8b7103aa1cf418e847282e72374a44817306ae1aa20b9c74715a652241ef81870d51013e3b6804e800b1db400240738eda01ca051c76d0145002e3b68172800300040054329a6e6002a169c76d05a500e601c800a862b1db42e44311a8c6002a186c76d20990c2e3b686588283050400543078eda2eba182c76d1b350c066fd800a841b083400542fdadd6002a17dc50900150bde3b68d9085eb1db4a6942eb8eda4b32172c76d1c110b8e3b68bea85bf1db43cb42c38eda1a7a15ac76100150ac6a6a800a850f16640054283af2e002a140ca53001509de27d800a84eb1db4a0a426b8eda4bd212fc76d27e509664cd800a846f1b94005421190ba002a0f4c7650015072e3b1800a837b1d04005414790b2002a082c76d0ded036e430800a80ef216400240118c26004442f90d900ee066c0cb8b3106221e6cad68695167901de309801103e2108442f885d0016215c46e948924ca0f7c990879b0f620d143dc83570e5601dc04c8c8b104e21ac2de828709c22e6a008c6130846217c42e88572912036ca3083df2aa638240c390d9026a004206dc42310be2174005885710761ec41a287b90012382428180772912554c46e883b0132151c86c801196621e545b882f5167a00445a740998c521bba027c005009d01de5ae838521b22d645b88b3d16622d3c3f688df264501261ab8355181e39a2002c61300160014024806b10ae2db45a68b5925022d3a035c85706e1012620388dd2992215c035804880e71a341714049b036101c1ab87b129124c4c14f94c907ba1dac42b80db062a01dc28684110092021c0394077b0361dac14f8407062a036c81888dd006e4c4c0c783570f625224a6483dd10ae216c31281f3181e3eb4a1c80738a8a49da035ca8d01a500de1aa830a800b001420e8857080e0b6c03b8037012e12341a794c128e2038c967837f149210d45f5900d0e4658740824037880e0014a4482db1d0610742108857013201cc01b8187254a00247048beb2aa6050ca6997af01a218dc032887500d60d8c2b440d18d5a166a01bc407000a0b6c210926507be4c8470483570e56050c01b407380e60264002840711ba5224210885705b6034493283df035638245f58ced0f620d5c76b84e081a3061c0d08031001215e43a3844d1c12554c26884150d3901ce002840711ba52242108099035e061c16d841d036a216c42b83871d06002c0048e0917d6050c2db8ed72f5e58ec0a386a900e6) (q (ReplayFast.packedGroup 6 0x61c01880db03ea012404082e302ce014c06b81ff10be107432980650242073c0f98bc104d6202406840d78052036c01b82e305ca52240c385ef069e4b3c423872302ae022a029c037031e05b402440298092035c199832f2992514ca20842101b617c42f780370102237442f86570ca610740148053033a039a090c16102b20d8403240e7a9120d5c01887b90f6218bc09a82171ca2021c17a84870406510c8188e55196e488488c91d722c23b840738e9c80a75224a29835711ba00c4199832f299251043d8842101b6020403b8d150f2a0cd45e08e510896084c5c88867171100a602480d70bde107442f948928a60d5c46e803106660cbca6494410f8a0c5c06d8037010201dc5ea932508220a443ca8bc11986340401490190876050c165874d0242225cbb389d5176501262f78037010207d40a48021283a2f5499296f310be036c526867f04e213aca44818b02ce014c0ff9453062e1e541488e6900922f0425e845305a2084c5c54149806e0524a05420da7fe00de01b85ef006e087c10683e103ea085210fc03717aa1162106c03701020db432d87ba806f00dc3cd83e111ba55bc0268077048900de990873507be0d5c3e288dd006e0f84127820d043e06acb5a87bb0822131c21c421fa6422f5423487ba841b06c40d796b5072507fe60895530845071645f802082db01dc3164081810201dc0b64167a83a4ec41728422821f4b3c39a8723030e55dc2668157033a112c2858a4c805300a41f093b1010e0ccc19794c928a651043d88001053e20ecb0d83a904be1da43c984c9098a0a42029d4c910be52241f0829f03ea014a084d48907c20a7c0b3932f299207c44b4962107c2522414f82990422514c3dc87b1021209e41d280ed05ee0e0c08782fe82cf1e0c4ed4143853e20ec26440d7a9120f84a64829f10be196c029408180ee020442f821f01ae17c4a2987b107de52241f08187031600c416a80db28da4d44a648e510285035e1f7948907c2061c0c5803105aa0204a36945301ae4d4403b94c907220a7c42f8a7705921184029955327fe0cd4010805502ce2f541ca81c51b59014e211805328ba4ff206bc08107de035c0a4c3e1299233520a1c87b0802219c5f840d785aa0a7c1f7814301ae0f920a1c07726a20b541f793250c5a0082040d35105aa0fbc03b83e10286020499282aa8287052403b82d507de4d441f0827105a6177404093250c4e08340ff94c928a60094a20841d114902069a88143010108361f782d507c205469ff842282935584a6482d507de4d441f08271053e499ca44809b030e00c43d88e511736067403b85dd0722052443a81c50c520f6a0a4c29f07c2522420e805380a6108a0a1c0770c510206a2982d526a20f8403b85dd2992052464482d302864ff49ff8081288237320a1d45307de0b541f0818700ee53241c8829f041a00841ce8bd50286127c042896528823d2a0a4c3ef29120b541f08187031600c4a298a7708c2052403b94c907220a7c0ce9561041a0b04010839d2216127c0a88f4a873b3b142008cb309de316216ad35105a90e465e2840116e90b561f78421299201dc0fa83e103e206644b482d52c420b4c2ee86291b990b4e57c84011651087e665840117fd05d680c8b211e422c0c3f48b1682db0e7460183fd16e1045615f842281f31f6c18040d7ae321eea029c1ff13b500560fa95f310b6005430f80270756035c4458021031e103200ac5eb002a187c01380d301ea19bc42f9042802b0eac07c888b031e0054bd6802110be104c0294015875617acb85816d2e66245c30f802706a6008444580f90c5e105c42f8777022a50b42d986e101b6104c23884992f0e0e041bf864d04da067411382d31c3a00520b6c5eb0c3e0eac01080f90cde104c10f85da81f3187c013807f01a6008407c839102da17acb85861f004e0d4c0ba83808723187c013807f01a603e4445818f004205b42d5817500a505b6209817681f3222c0c78021033a04cc0b68d292f0e217c20b838d072203e41d388048757187c015814a87434a94010439d8806100459e434dabb218c20e9c60b0306145c3f2834b03a604f41f983a111e2251c1ce409d90b6019c1c381c7007a001445383ab25022f7c1a5809c80cf216c0e3803d070e0eac277928100ce2d3ca458933262e49c41a64067870e00f400293d70ed6127494087530bf2060c3fe94a516161cf41468067132e4c5c4cf898a80cf1cf494084ef0ea612742fc88db0d821b2c63b86b717be114c0338d26875730dc2598bd6838f0014254403d838e328c0028c2b18ae216c65894a50079071e651800518562c94146885b19622ffc0238c7c807b2db40c184ef007a31f20e1ceb10f66070c0e38e9a873348145b640358c4221241e24021804200d2166c35f05990dae0da95611a510d663f098068643107c09540a98ff202a42c14003808a000c79341dda36a1dbc913402183ba00820e7c9051cc900860108f05038e4082026c1cf00990c4e202940a861b204c18683ca855715043138035806a32b214cc16526be51f2052c0a52359089611286a88513153c64a427180120a64a5c92ce832307cc316416f986e082c5a740f396ba032c62540eb88260e52071c15320be43fa01fcd930625005e181862b002e00d64f691ce8027004c1278035073215947564035849e) (ReplayFast.packedGroup 6 0x1b41af88192bb206acb5a845b05e65804211406d86be194201fd055000a20dc42884090826213c402803f1116052caec82a7012a06aa01fc803028a20341d3838c8043001400bc85b1bcd003e8f9906703ae3da2003d055002e001c3298626800f005c0769055061e4d4c0108413082e038c0038e2f1c8e38546e28d690c4609b40df8d192ac2502c9618cf105b601b415985ba800f03b40108413002e4154187935301c6105c2c2803f000e0e3c007948300f606d429484ca80f734a4445809b033a215403d80b30719001e07697870eee09b4694888b1006217c409881d104e11f432680a1000e026c0ce819510aa02ce1388002800f34a43bb888b000e21bc0e181b505660954ab283f481435e1c3bb826d1a52222c0d0819f10de070c03d80b3056607da01fd561007e06c4007864f104e3adc6ae403faac2502c0508043032a224c08f811d001e193c1864021a6a6005c0768011025600849fe93ff0142558401f865f1125005e05d80ed20aa20e4066801701a20adc44340d1802e02ec94480cd01da415415688270c563adc09584171ab9005e05d9289031a034cb8780bb251203340769055104e0c0c315801705d6193420b8777214a1dbc4ef40cd8b0202ee329801481531f5ca7d409986ca2c5a047c5150bee17944474077a1024c94a90837b219e44940dc8f8280e707040e681d7224a433c3c18f8280cb019430385f31895019664385f5187d018e30e801480bb1b7436d81f5068e1f3c1d380cd01fe109c4be8da5142d016604e8c0a80a73604125404f8e7a30bc6018c59226a25da024c82f126e44b2022c4130041010e202801080671dbc18b84eb0cca19ac8984027b05e1b1c0a384ef0086149401985cd0baa13ac252885120aa215c36480f710a251f42108f232e7a547cab082df004e1a2c85984cb090e0224249857104ad010e019814709d612942f6945f0086066426984cb08421b1c277943b0f06065c1f69055000a107c42888572c6601cc2b88ff10d9207743d480450ede03f48d5905108d63f52022d20923d242342358ffe8087517c992803310a22124a2f85ed028e415427580051072215c1c3804327fe55841268422806761e427587b72aea17b401983870fc60664584841910a500ce0a390550bda4af4aba85230f6e1f143d78005054600cc0cc819d135e011447083811bcd0116992836a8067129426985ad0995006e00884131499000e01b8011082e10141e4841300925ad402780031f6e02cc7eb8ef71fc603a40ae81b91f4a0684b7990011ffa18fc0f588af11ce0faa001c0110826012402784052d6a00dc20b80030eee43d405d9089216e0684b7991c502e215bc8e140038022104c024804f080a5ad401b883b0792014c0a9801b2b4606bc445864f000600cc851400384da03a4019800315ea01641578ee7214e03c4a4e82308067296444c891507d5006e00880370826012420296b5009e014c0a983c90036011457a82af207256b401981bf199e3d3a019c033166101168158f3d199e040c38683e92c42424200dc049034205e4008803708261014b5a804f00a609b40a9808100ee04dcb79805d0036077c897978d1e7a22a445697251d26011447989cb10063894a8a827b0b2e2dc45d4831d01b501761368011006e054c20280e915ea0abc02e91671f1256b48cb82e116610176506805880a7018c87f8e0503425bcc07491eb23ce18fc2b7404f80221014b5a8037082e0174075804f06c60d9c031919f22a20684b7995ad11220cec8bf853505c22d3a027c03700221014b5a805d082e3edc7eb8fe301d205740dc826d06c23e947e2818f03425bccad6889106763f3431f82e103d622c43aa90d91ff212f433f40498022104c01b8417080a06ac02488e5009e03ac73d80531fae3f8c04783611f9a56b47e2405386c60d9c8cf9151011e56b48bf404f8022104c01b81ab00925bcc439840511ca06d432781ab031e05e4040807707922e9c5e283eb173e2444489889b112a22240968eae809300dc0088417082601243d9877700f60acc57a4049806e06ac1898010806f1064008c037009e063c0148077083e18a403b802911ba00dc0c79489030e0124027819b032e014c3fc8165013220940f88421015204245c696110022177407240538842200c04080770c4a03b421e836f23ea46e48ea8e931fed013e0248029006e020403b8053009e23740c79489084609c440a941d105220ac0ff80990c4a10f488b91f52372457c8399225245603a41338485086e3fdc1b3814e809f013c1084053809200a401b80770002522402994c9259e515495282a502ce1784c1882aa80a708340149489006e020403b82712aa6063c31485dd0042015488b8f7522be4ec4a0e8bd52de6011406e814d23aa3fdc912826900b10126014807700920e3c0004049805200dc03b804900a6108ca0e81c52992502a029c03719a60124014803700ee108ca0e81c4809301240148037291223740c3819b03da00c402982810b6d014ea4488dd006e061c018819b031e06640b280490052020403b8629291215e417e85dd085a48942bd835e809301dc1c78029806e01dc2f78049005223740c7818703ea036ca44803100a6108c42f86570ca650740329421021e2a32032c7730b7e1dbc068819102e60412029c271006e00a4952948911ba)))) (q (q (ReplayFast.packedGroup 6 0x1160028bc4804b0014a564023800a030400082b104b2515cad680e50046126a00bc017008a30740128271162d01360028007012501160228c9918ce00145f48cb30fda0f244bd804527a214541a580210fa219cc4d289c52bde312a022c005070e0844633804d008a00846598c87014e2fa2026c021070e01141e48683009a0146002851d0bda5294c3392bd01821034aca848f0522264c1d68211062a0452026c005070e14740228cb317d22c5c14682110ea22c62024c0050c5501163098c1c807b089c1a88f0a806751247f984df000d009e1de822f297625cc1be86f30266022c1d680bc8043329c0108555162e00146598be90fda009c4bd906d1962084498189c5129223cc60e828d0ea226a40bc89c7030605fc0bd8c99006656e400280211962319c1de8a49196608443a88be906961fb41ad8a9d1542321c00393d5029604f49a495071ce2162c2898ff31aa6098c1db8559195661dc47b842b04822192019c021000a105c0138c1d19660a345f4906d196208443a889a9030632643f6897b2606271447989c712f205e4633873d06960d6c54e8aa1083200cc1918325007a1dc4adc8c872a0e39c42c58736807b00146338cb304221d441ad8a9d154200f4adc8c86807b541c22f8e70806700146598be90fda084498189c712f2319c1de8a490ea2025c4ea87750d8256e46438007029600cc09e804904dd00ce0028be919662a745508c87029604f4738858b1de6406a013c017004b0014659808117d21fb40134021800a32cc5f487ed002e1d440108b17004a0204013c04326062d744e3831d051623640798918804b00146598c1d1bce0262010c271294a001460e8cb317d21fb400b84012606270c9388ba7068e2d74a778c99000a2d745d38c1d069232cc6258619040a1eb46f3401784220e1a002c005028d003e598831d15e90016019800f002e216c002840910a200845ea806b21562bec260896509410086694940b0525001642d8857070e0094426800510b6215c019800f002e0084b028159004e17b43e04027876a2594a874025800a003c00b80548043008402c4005809a001407793fc800b013442d8857000a20dca0593fd25861dac041807f004e51cc7ed946b0202047c08880250ffa016a012c857007a216c019800f002e1894233802510a601140e4846e804f003c00b8027309e47c488186bf03824192026c00f002e558444f8bf2808b418c8f891f323de3f941df81e309022b9a019c85710b60e1c9d990550ffa003c00b8ea5006651ec037841701aa34a40b493b118d240bc830863b1f563d9a019c85b10ae4ecc82a800f002e15944288bf327fa0562007c03310a2005c42b841f006607b40fa8005008a013482a8625004e01441858053094a17b42b68387001e01f402b906323de471c144405783ea0fcc0b140519ece47c47f481d12a1e42fa026c857009a00ca022c85700660114026c62103ea018a022c1f100664ff400b842103da07d40568625004e3c946c0830700e500ce20c803302ca54845b280568067005c1c587830dc5005e42d80330832107c00b40358bfe180c16b4017802e00d403b81550066011442b8387000a013434881970fe2063402c40458842547cb9e8783081251ec15087b90642274c1bf4033802e01dc42b838702aa415401a809500f60114ab081ab28164b0c9ff93fd0812014404188b704ea00cc1af806680f701dc00b815510ae415401a82cd00f6005c098807710ae055401a8005011a1024a3d824f0f6e51ac0cf9400812b01dc00b815510ae415401a807b059a02342048151049d023697680d528164fe41618d5c80f7005c03b815510ae415401a87670ff651ec0af82cc80ef60bc02b4035806a216c42b83870042216c42b8387006a016604e80051832016460d84251825018e0108386806b214400b862110ae05543a28063004e00d40f8842106be019c6c08305061601cc2478f23109203ea039c063106e547c069876b06f215c40464067a43601cc03b40658df20c1201ac621002e055442b874500c600d4211835f039e4ffc40c4035802e018c310885702aa1d141af81cf103255842e78034802f005c03280630f59019600b805700ca001442d8c99183a019c6434065800a015c00b80651826001460c8c1b10ae109402c406580ca215c0e340658c5e0194a52818300ce2e5c5a9834907ee4d1c48589611a3a317a033d4a510ae00f40e98b3d04a62dd202bc06b10ae008201fc4ef188d00860028059007a019c60992811835005e00280170042001401f885700ad01b6146828f15d5015e010800500ae16e400280592502019c0028c12807f60bc36f402180da0014222802110ae015c2c6807b026e1f94aec85ff2ba21b7c99e803f128e05e408b93172e7e178cb31407b800a005c002844520aa17fc03d8805027a2c5203dc005088a415403681cf1032201403d813d012a10748288afd055e026c13e90368137001422285ff0c5e01b482a8837211610744268fb9258641442be82af063d025609e83f3082641ba03dc005088a415442b885b00ae379c03d85ff027a0fcc43e407b83fa2e02036c005088a41540fa8de710ae107c036805717021634a9081fd100901b600281f51bce111482a88570832015c2c695211262201201fc00510b6379c82a8837007e093c42680f71006) (q (ReplayFast.packedGroup 6 0x21e60c804316a5021642f800a80eb217c00b4065801e22cc57a403b8fda031a014c08101650036524823c8017002c006804301590036005800d002b09c4056400d801600340298067020207d402a80150052020420b864f2956041a00ac73d0016016c0f38056801b002c08085eb09ee02b2005c101001a021461583fb00ca0054005807513862db498b927100760ee4651403b8306497c1d9803b178100562f88611002a328a03ad4a500cb00340428c2b0ea22c9414680651946060cb254065810a2c9439e800d18560fec032875102020054af985f1192a002c45a89c7138a2f044bc88f318fa2ffc1a580752a0e32ec1d18086810b0034042877b02020ee404481ad010a02c40578af881630224042800d01920e341fd96370c22060c4e192710fc24fec05890108193003425440b18e2e00ac28d40af801a01940578100811302140068065020207d40448afd311e27144b380b11826032493c8c192be604fa064c6c10da252ec61040b1820200340448bf7311e27144b388f3138e24d43f08b81072e2f3437d83a72602625460c97d304761b04af980d1298e4dec05884a8810b00345fb8084811317c43088015183502160069637138a270c4b39271011202141c695df312a2f32042c089010a58dc4e19271138a23cc4e389350fc200343a881010d821b2c1c680df2bbe2f3437d83a72602229c11d95f326f6531c074805d016310fc22991431681022604287cd2c6e27144b389c712f22364468873d0fc21d44080862f0162334418e8d0d0eea5fa436e80ff12fa0222058c0850f9a58dc4e19317138a259c39e800d00ca04040fa839901120e8c1dd82612fa65d4436080df114e2ba4af994c708c612a421f8aa72efe05e4a594089ac6e271c4bc800d00ca040404380890da2028e2f48c20811358dc4e19317138a259c006810124f2229caf9843f09525f7cbe695011841021e524809703ea1d1c04386c1132213ac0dd8ad306fe586c1a940878e8e025c2ef869b01722b4c1168371036902160068a4e80bb2e7c45a8c1a801b0194021808109ee09c41bb9637138e23640068b591622007e92c8c46801b0204138804306ee58dc4e19317138a25244e38983020200a403281f50c2200345758af916165464c4b8b0f16421ffc58197df2efe54040bc8b1b08b206c434c92e12ac22bd420986e8801b040403283c900860204138837700521844b1b89c3262e27143f0875100ba00344f78b3d003e1f3428a861112ce23cc3f08831074e179c48e9301312a546c09d87130cee19e413282470302172a00fc029008607d4598834f036e06145b08413088e03ec0dd822d06e100363e6873d2c6e27144b389c712f2236446887e1082e1d44418810103ea18bc042828b19a20c749a78d0d131e24ec49c801f0826038406486db0e62003445d88c526fe02c41d782490579017639e86112c6e27144b388f3138e25e446c88d10fc218bc5308b4f14ca2f7c042828b063a4d3c686898f127624e400f95c701c2032436e823f11764dfc473805d043602c41f582b8810b496439e831d269e343400f80e11ca501962f781008083076c5ac83b3173d00b625485e501d500ae060802b0bc60214044803b023a0ce42ca822b008204d40da8ec3014603042f1802b010a022401d8009067216541158041026a06d401681b324d20a6c0ca817903ca529410887dd07861f7c1cc80ad03c210fa020c74b01823b0c7dd84d4805703042f180650056010404381b5022206c2043c74b018207c4210808b1d86113c26a404183da021a015c0650056030401d85e3008208d42108595010f04bc0da40658182178c0328421036a000408e803b026a021c4b2874b0182046a08ed4a50e96030401d85e303ea5e140d892e102225eb4043808500ca105c1d086570237128c6828ad3044901963a580c10076178c761802d0b8e010201dc5e3007647640328595026208a40be403b8bc600ec078c0c10e96228c03281330262165441e822902020bea032c74b018236540da81ed03e2108404597c51d8626e201dc0650bc60ef401380c10e9600ec0788855036503c61de822314921f1c013874b018207bc26a8b2d012e04cc2ca83ad06e608a4934808b0e6607c41e581b10ff203c2032c5010bc6046c6ca80c1257a06d403281ed05f5046e099811b0bc65f7408e851d28be5294c3380c10e964af42aa8595032e01f424788a306ea24bc211411d8b0202f407781a308423b0c04e411b8bc60ef411185a90092045e01397dd00a100160028358809f00140274115800a1772087c00506810426002816a820f00141964105800a0cf2081c00503f10406002838e81fb001408340fb800a046a07bc005034d03ce002843c81e3001412a40ef800a10da075c0050bad03a600282c881cf001461d40e5800a23fa071c00503a90376002836881af001409240d5800a1372069c00516ad034600282d8819b001411940bd800a21b205dc005289d02ce002825c815b00143cc4093800a024a053c00512dd027600288a0813700149e84099800a4e1a04ac00515c502360028cbc8107001456f407f800a200203ec005081901ee002862680ef00143144073800a31fa037c005180501ae0028cca80cf00145b84063800a325a02dc005185d01660028cc480af001462c4055800a2ca2029c0051949) (ReplayFast.packedGroup 6 0x217c007808d0012002c37a80730fae0884a52835b1ca2016c02a83e706920a3400b8ded00a617b4252845501390066007808d00121d1c005912b00b61f5c0338019058e25cc37a887907ee015405386b1008a01a44d04019801e0234004800b225600841de8129005202fc00c810f014e5dd200cc029001e023493486d700e61cac14b82cf00a61454007808d0016009c022800900e61f5402d8349005625cc03388350fae01bc60480590cea0264bb780191102409c1b186c1127e5eecb164021884601f4004c00b001e02343eb80950106200c41d8043010201bc033800906b6217c1de8027004200f41a7801100aa043c4348033082e0a2c01b805905ce090c36686cf22d6018487040098012105c0084009801e010c0128009021d0096005885f002e009400780450086019c03787d7002200dc2098ff300b2090c01892fd04e662642de93191cfa53ec0774031a2da45ac870917106c618fc3218fc722e645bc970819f27f23802012c00f0086019c41d800b0fae217c2a3800900aa043c1458043001e005c0398067010220ec22e8011006e009406196b5123206ac46a8179031e4c5c02981151a39009641d8e010eee063c1ec8104803b009400583bd10be01340d48155000e0cc4077813314920b6c01e86f30116036401f84c50afe0dfc3df801d019e39341848031085e0f3200ec00b077a0d6c4018f011c020aec1938577055e3ae400e8eb2807f00fc024834c804b002c1de8155000e29241be927b0a321f141a897e7083235642bf86e70de621cc0bb808b007e0d0c0128031161a10e2012c00b077a217c0268155002e200c05a82a10156009407380a0807f022c07a87790c29007e005885f104a5bfc00380ee801f00fc00f8089001e320c0038075018a35c44e488710c0a31842c3805c807f007c044803f16221cf400780750c5e01ec6418a89150a001c0628d71138a25244e389790162318403a84f309ea1fac30287510016200c2c381270b62479c09c875f25b900fe0078089003e320c03a802b007e01d40448df518c1007e007800700ea03143a88041003d0176317864b0c8a07942f18092808318bc2f6802b257a024c27581e50955007e007800700ea03146b889c324e2271c4bc86050c5e1d440058049003e1b04309987901a61f14077927b018e13bc46d87030e0a1cf40438afd16160b1457a401f80ea18bc0078049000e02c400595c530f1003e00795bb001e022400f82711621007e007804301122d6403a80c51ae2271c46c801e801f031403a86050082017429886c1001d0176020809f00161fe403a80c51ae2270c938862f01121c24383873b0e7a0194054805d0f5a1f5c58d40a99622311ca5284e516b1019639e873b0e12002c3fc809700ba2c440138c9c80bb56e4ade83888083027c03a80c51ae2270c938808909d613bc62395b9257a05e458189eb17ad003e04f8075018a35c44e19271138e25e4058860501121d44005800f1bae12ac2c281e529f602a404b804105521cf445a805d015e14c403283852b7206340c482ca8083002c05894fb012e571404f8075018a35c44e192710c5e02240648b1100ee5294060976d008205e439740c980ea18bc3d680c8801f027c00587f900ea03146b889c324e218bc044802b001e2c44adc818d02f2062406480970bbe0e240ba834505960462064c089162256e40c48179031a147441c809f00161fe403a80c51ae2270c938862f15ea0d2408c82cb02ea1f5c5d697e4801f00ac2f1809f00ea03146b889c324e2271c4bc80b10c0a02243a8800b0e7a22d43ba85310192017400795b9031a05e40c482cb172a0e141a2882c81931d4403a8d71138e25e439e87750016272443889c324e218143178097149253ec2c2864b03ca044c081817907a62e5415983450d4e49ec07e946b033a070a04fc075018a35c44e388d90c5e022460d809f1682002c605925915fa045c3d6409f813e1cf4a528afc813f002c0448c1b019220b403a80c518160bc436095b92fca027c226820708a9032603a80c51ae2271c4bc8c210e76032489e88db181503260448c1b001601d4062876918160bc436094c72fd656e4128833e816302c4062c08117ed02c600580b1057e0312063c0af1815031600583bd00ea1814044875116220174059c4130021021e03a86050ea22e5c58788b5063a021a058c07500160ef4317808901621eb462340b180ea002c1de862f011202c43d68be6816301d42778d71138e25e449a88d900160ef4302862f01121d443f694a50162082c06582dd0e0e0bb427382f10f5a08ec12184530d8209fc64f40b180ea002c1de862f01121eb45ac407580ea002a057cb852fda2c0a044c0af011218443a88bd7186e302c947834b043102be00580750022105c997808112e22534021800b016202bc59e8b4f024e170c44d8b5305de2cc2058c971129a2c2c57c889b024e170c0bc8b0f0c7a2bd2057c011082e02bc38380811ae2271c4bc88d912e2258401b80890ea20c749a7898f1a1a1dd4bf480c3018a09942418413186e14542f2889b05d237c487590e917aa1c547d440af810202240478c3681131274042801709de139404480430102023c5a740898112304c0428017093a2fdc0474089810a005c24e86110ea20fec0c181db111a53d404789c70b961e8401598771615))) (q (ReplayFast.packedGroup 6 0xa1c63b401597be004e00380170c0a0844062800f138a27244b3887100262ffc5f38a2514521f843e6859127ea17941d8880b0349004e0038211002609c402180170c0a031400789c512ce1fb400a8ca316b22c443308d4b0d821d6400695ad0506327c6548c46802b001c3f68211002e1814062800f139221c44e289671286179404783b10b861c3c62b8007002e17943e685912b8201e49fa8239141a202a009c0070422005c30280c5001e272443889c512ce00b4254801503b6023c1d880130fda28e451e870f0f9a164403895c0804300240518cba803f0d54004401d800e00243ae82111ebe20fc3f68bfe803306a41c0401580122fdc5e6892717bd004e0048c2b124e31f2007c0092a2a4cac62b400d8166111a004c007042201ac037800d00c6003c02c8073015a033428987cd008602040338243001213dc2c4818f0ce217342c095a301ca096c0228df7218d002600380ad0086019c040806b00e61f3400680630a26003c03f8059001206f4037809b218e0114005801b00721ce424680b70179003e003800900020a1c006806300d601bc03980ad010200e41f18044801b001c056804300ce020403580730f9a0004007805500de025404195bb0136014c28a800d0876004c02c8243218e0114005801b0326004401c80b3002e078c8be8bd50832111c2f2815b22e246548c783310afe0c6c18c814108ea4de2009c00700020024143805701b613ac00b81e30de100360038073015a56ec02985150136010c033808100d61f340078009037a01bc00980b9002a003402290c700b208dc2978282801b001c01c80b300190056003804300ce0204000806f0fce002426081a9050e006c02c80450cea090c1a383a72929004e00380ad2b76014c021806700d601cc3e685490002003c02a8009037a1a0c0378057093a004c2f185ef002e078c03b811502b600dc07181fb1b9a455c14295ad024606ac121940b1e9d004e0038043062213542658017014a179403b8940801f003c00a4009800e002410880148013003c009800700320024000800f015a00e400d8447033e52f4ad180f880330234004800f002601ac0058017012e01bc03980ad0086006c1a78739088e13dc0338bd5017a4b04029811510fe179402c80d51289004e05980ac8017001c06d4009800e0844005806300de01141a380f7011a015439f867300d60e9c3f38009014e010c04080670516004c11d839b11ea015c50b95bb00a5004e003804500de01ac1d38009014e010c0338347010228b402c81cb0fce0154a5a86c11abe4e8c4da91268013001c037806b0fce01141d387d3068e015439f8673012a020c1f8835d0f4e23b447486c10db21b1446888ef12060164141823b073e0e6c040802900b6002416d8835051a26140858881230e14ac100832b08520244b29400b811a004c007806f00aa011403583f111d223bc00585a300b5004e06b80530c26029a007c0070421002e04086fa8013011402d8055014e519a003c00f000e016c00480730fa2002c42f80170026018c3398a8700dd001e007801300c60064039800b10be005c2c383bd1492010c00f80110296043c003810930490066007801900a6184c0078073001e016c00e8055008a008448395df07e601ba010c00f008a004c031800900b6144c3e98673118e01ba00ec00f008a016c1a488350032014c2f680090fa6004c031873b0d06002cc3392bd294a030414e807308765654247806702f211441fb9347005e2424483955b27461f0c395868700b21b04bf54019801e035c0044013801e006402d801300a6002c0c1807310be005c08a8d1d12c64d6c00e8055294a019c4c6806e803b003c00980530032016c0c180730016217c00b81151a3a258c9ad800f0026014c00c805b1a4e01ba00cc00f0026014c004873b0ce6010c04080670022105c9978055021e0a2c38c805680270024341800f0016184c009805100a9004e007861300b601bc1f995f3002e015c27780dd2b7206340c4817900121cec4f5890911b225e4c2e80670ee20024341800f0d820b2c05d40098016217c00c8421082e003c004805b00de0fcc0098115003a04243129073264a093a00ec00f0012016c03783f30026014c005885f002e0064046912b003a169c03983ad066a01b4023401d801e002402d806f07e6004c029800b10be005c00c841d011a1f5c7f994fb00b21b04039801d008e529414680548027002c42f80170032108420b800f011a44ac2f680130412083a00ec00f00de006418b800900b6019c014828f05cd00660078009011a0084039801d008a1f5402d834900165d5402c8747266a1b0441a801900c6197402b40198012003c00c94a5003a029c022800b011a1d1c01093350d8201cc02a805b010a005c33480532b7205e4027401d8016003c046912b0e8e008499a86f5058e5d543eb86a1003252941de803d06fe0df421182570f8a2f54413801d009627ca010c00f0012016c00c94a500aa0a340468747001644ac3eb8021008a217c1de8a4910f201cc00b82c700de011c02985ed03760134353910b06e606d2010c00f00325294005808d06b65884705805900425104042800f0012529402a805b001602343eb8017004a1a9c029866900e5009600b800f00c601cc007800900b60d2441a87d505f2015a010c0190016) (q (ReplayFast.packedGroup 4 0x51ac1af8aec8003001c00784130006292420c8211000a02f40008271001a0d3c01c801b0032067cad194bd06021f6c2bf86148007001c00784190422001405e83ef002e17b4004803b06be017c4218003139203ac45381d90951000e003800f0832084400280bd0bda01ec07982710b02481c00192e1033e2bb2007c005009200440074013800e001400b82110069003e00380050422000400b800f084654840768013006a0d7c59f4013800e000400784230f06001c002821101da548400b803506be3e2491281d72115003e00296e7083e001404980070bc600141088009087e17b42549431114d00160078613000e004c108838d002a003c28e98790be2007c0048a4f087e00743ae89c5116a259c5e68c2b000a0cda00fc0070422007a00ac01500fa001c00781e9052a09da00ac0070652002400380170c0a08441cc80070056008a009c00f0026001c10885ed01e1004e00795b9000e00240078211002e05e40c7818d0312181421f801f003a03144e19271002630ac4f58bfe8027001c00b80090c0a00744e28967018a084452787e10cc2164436085df0042198c10e82cb056a0e62007c009002631840078013186d003e00a80130136127400387ed0422005c30280c5001e271c00080eb008609c45a7816f1616043465484eb18e2) (ReplayFast.packedGroup 1 0x580010026001c00784190422001405e85ed000e003c0028211083200042098003149216040aa807b059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41121 : (runProg 6 (evenMask 217) (s41121,get4 s41121 0) p41121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h91 h94 h96 h102 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3050 u91 91),Z7167,(R u1 Z4 1)⟩,⟨Z833,Z4287,(R Z7755 u94 94),Z833⟩,⟨(R u15 Z1572 15),(R Z5507 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2409,(R Z6453 u94 94),Z2409,Z2409⟩⟩,⟨⟨(R u68 Z169 68),Z3359,Z7278,(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),Z4632,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),Z5789,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6664,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z387,Z3587,(R Z7444 u94 94),Z387⟩,⟨Z1167,(R Z5140 u103 103),Z1167,Z1167⟩,⟨(R u102 Z2067 102),Z6050,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2718,Z6906,Z2718,Z2718⟩⟩,⟨⟨(R u15 Z614 15),Z3787,Z7586,(R u15 Z614 15)⟩,⟨(R Z1337 u94 94),(R (R Z5338 u62 62) u126 126),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,Z6266,Z2240,Z2240⟩,⟨Z2895,Z7019,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3092,Z7193,(R u65 Z25 65)⟩,⟨Z894,(R Z4356 u91 91),Z7785,Z894⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5575 u62 62) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2439,Z6506,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z212 65),Z3427,Z7303,(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z4667 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R (R Z5833 u62 62) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2611,Z6717,Z2611,Z2611⟩⟩,⟨⟨Z436,Z3637,Z7471,Z436⟩,⟨Z1192,(R (R Z5185 u62 62) u126 126),Z1192,Z1192⟩,⟨(R u121 Z2125 121),Z6108,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2740 117),Z6926,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3833,Z7641,(R u78 Z687 78)⟩,⟨Z1367,Z5396,Z1367,Z1367⟩,⟨Z2274,Z6301,Z2274,Z2274⟩,⟨(R u57 Z2926 57),Z7050,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3233 u64 64),Z7220,(R u68 (R u65 Z65 65) 68)⟩,⟨Z932,Z4418,Z7833,Z932⟩,⟨Z1726,(R Z5724 u103 103),Z1726,Z1726⟩,⟨Z2469,(R Z6554 u94 94),Z2469,Z2469⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3498,(R Z7359 u94 94),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1102,(R (R Z4701 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u102 Z1965 102),(R (R Z5866 u62 62) u126 126),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2666,Z6790,Z2666,Z2666⟩⟩,⟨⟨Z523,Z3708,Z7503,Z523⟩,⟨(R u96 Z1228 96),(R (R Z5233 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2159,Z6162,Z2159,Z2159⟩,⟨(R u117 Z2780 117),Z6947,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z711 15),Z3881,Z7678,(R u15 Z711 15)⟩,⟨Z1436,(R (R Z5415 u62 62) u126 126),Z1436,Z1436⟩,⟨Z2313,Z6336,Z2313,Z2313⟩,⟨(R u121 Z2942 121),Z7089,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u128 (R u96 Z3310 96) 128),Z7246,(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1793,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1793,Z1793⟩,⟨Z2493,Z6610,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z341 4),Z3547,Z7411,(R u4 Z341 4)⟩,⟨Z1135,(R (R Z4730 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1995,(R Z5990 u94 94),Z1995,Z1995⟩,⟨Z2691,Z6854,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z566 4),Z3739,Z7537,(R u4 Z566 4)⟩,⟨Z1299,(R (R Z5301 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2220,Z6214,Z2220,Z2220⟩,⟨(R u53 Z2822 53),Z6983,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4184 u62 62) u126 126),Z7718,(R u15 Z729 15)⟩,⟨(R Z1497 u94 94),(R Z5476 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2347,Z6390,Z2347,Z2347⟩,⟨(R u57 Z3000 57),Z7124,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3072,(R Z7178 u94 94),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z4305 u62 62) u126 126),(R Z7761 u94 94),(R u65 Z849 65)⟩,⟨(R u96 Z1588 96),(R Z5534 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2413,Z6462,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z173 68),Z3376,Z7283,(R u68 Z173 68)⟩,⟨Z1023,(R (R Z4643 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5801,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2582,Z6677,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z396 1),Z3594,(R Z7450 u94 94),(R u1 Z396 1)⟩,⟨Z1175,(R Z5154 u106 106),Z1175,Z1175⟩,⟨(R u102 Z2072 102),(R Z6062 u94 94),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2725 53),Z6910,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3801,Z7601,(R u78 Z632 78)⟩,⟨Z1342,(R Z5376 u106 106),Z1342,Z1342⟩,⟨Z2245,Z6273,Z2245,Z2245⟩,⟨Z2901,Z7028,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3096 128),Z7198,(R u65 Z30 65)⟩,⟨Z901,(R (R (R Z4363 u62 62) u91 91) u126 126),Z7791,Z901⟩,⟨(R u1 Z1668 1),Z5583,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6514,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z219 65),Z3463,Z7320,(R u65 Z219 65)⟩,⟨Z1076,Z4674,Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5842,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6725,Z2635,Z2635⟩⟩,⟨⟨(R Z462 u14 14),Z3644,Z7476,(R Z462 u14 14)⟩,⟨Z1205,(R (R Z5192 u62 62) u126 126),Z1205,Z1205⟩,⟨Z2137,Z6122,Z2137,Z2137⟩,⟨(R u117 Z2744 117),Z6930,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3840,(R Z7646 u94 94),(R u78 Z696 78)⟩,⟨Z1403,Z5402,Z1403,Z1403⟩,⟨Z2285,(R Z6310 u94 94),Z2285,Z2285⟩,⟨(R u121 Z2930 121),Z7070,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u128 Z3243 128),Z7227,(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,(R Z4528 u103 103),Z7838,Z941⟩,⟨(R Z1738 u38 38),(R Z5731 u103 103),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2478 u64 64),(R Z6562 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u15 Z295 15),Z3505,Z7366,(R u15 Z295 15)⟩,⟨Z1115,Z4706,Z1115,Z1115⟩,⟨(R u102 Z1969 102),(R (R Z5871 u62 62) u126 126),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2670,Z6803,Z2670,Z2670⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3719,Z7513,(R (R Z544 u79 79) u91 91)⟩,⟨(R u57 Z1242 57),(R Z5263 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u117 Z2786 117),Z6962,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z715 15),Z3885,(R Z7691 u94 94),(R u15 Z715 15)⟩,⟨Z1447,(R Z5424 u91 91),Z1447,Z1447⟩,⟨Z2320,Z6344,Z2320,Z2320⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3321,(R Z7254 u94 94),(R u4 Z156 4)⟩,⟨(R u4 Z984 4),(R Z4586 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1814 u103 103),(R Z5773 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2498,Z6622,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z351 4),Z3563,Z7423,(R u4 Z351 4)⟩,⟨Z1153,Z5066,Z1153,Z1153⟩,⟨Z2003,Z6006,Z2003,Z2003⟩,⟨Z2696,Z6884,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z581 68),Z3758,Z7561,(R u68 Z581 68)⟩,⟨Z1310,(R (R Z5308 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2224,Z6224,Z2224,Z2224⟩,⟨(R u117 Z2845 117),(R Z6996 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z767 15),Z4220,Z7725,(R u15 Z767 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5492 u62 62) u91 91) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u102 Z2376 102),Z6406,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u57 Z3010 57),(R Z7131 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3078 u64 64),Z7184,(R u1 Z15 1)⟩,⟨Z864,Z4309,Z7771,Z864⟩,⟨(R u96 Z1638 96),(R Z5548 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2417 15),Z6478,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u1 Z180 1),Z3412,Z7288,(R u1 Z180 1)⟩,⟨(R u53 Z1041 53),Z4651,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R (R Z5809 u62 62) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2600,Z6690,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z418 65),Z3601,Z7455,(R u65 Z418 65)⟩,⟨Z1179,(R (R Z5170 u62 62) u126 126),Z1179,Z1179⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u53 Z2729 53),Z6914,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z644,Z3809,Z7620,Z644⟩,⟨Z1347,(R Z5381 u106 106),Z1347,Z1347⟩,⟨Z2254,Z6280,Z2254,Z2254⟩,⟨(R u128 Z2905 128),Z7037,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 (R u53 Z3116 53) 57),(R Z7205 u94 94),(R u65 Z34 65)⟩,⟨Z911,(R Z4384 u106 106),Z7818,Z911⟩,⟨(R u65 Z1694 65),(R (R Z5708 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,Z6526,Z2455,Z2455⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3471,Z7334,(R (R Z250 u14 14) u38 38)⟩,⟨Z1088,Z4680,Z1088,Z1088⟩,⟨(R u102 Z1954 102),(R (R Z5850 u62 62) u126 126),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2648,Z6749,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z472 78),Z3651,Z7481,(R u78 Z472 78)⟩,⟨Z1212,(R (R Z5206 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R u117 Z2749 117),(R Z6936 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z3860,(R Z7650 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1415 u32 32),(R (R Z5406 u62 62) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2291 u106 106),Z6320,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2934 121),Z7075,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 Z3247 128),Z7233,(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R (R (R Z4548 u62 62) u103 103) u126 126),Z7846,Z956⟩,⟨(R Z1762 u106 106),(R (R (R Z5745 u62 62) u103 103) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2485,Z6581,Z2485,Z2485⟩⟩,⟨⟨(R Z328 u79 79),Z3531,Z7385,(R Z328 u79 79)⟩,⟨(R Z1124 u94 94),Z4719,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z1973 102),Z5958,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2677,Z6820,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z551 4),Z3727,Z7519,(R u4 Z551 4)⟩,⟨(R u121 Z1270 121),Z5277,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R Z6196 u94 94),Z2207,Z2207⟩,⟨(R u53 Z2808 53),Z6971,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z719 15),Z4162,Z7700,(R u15 Z719 15)⟩,⟨Z1470,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1470,Z1470⟩,⟨Z2330,Z6358,Z2330,Z2330⟩,⟨(R u57 Z2954 57),(R Z7108 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3337,Z7261,(R u68 Z161 68)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1818,Z1818⟩,⟨Z2507,Z6642,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z365 68),Z3574,Z7429,(R u68 Z365 68)⟩,⟨Z1157,Z5082,Z1157,Z1157⟩,⟨Z2040,Z6020,Z2040,Z2040⟩,⟨Z2703,Z6892,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z589 68),Z3762,Z7573,(R u68 Z589 68)⟩,⟨Z1317,(R (R Z5312 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2232,Z6242,Z2232,Z2232⟩,⟨(R Z2880 u64 64),Z7004,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4246 u62 62) u126 126),(R Z7735 u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1564,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1564,Z1564⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨(R u57 Z3014 57),Z7139,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3088,Z7189,(R u65 Z20 65)⟩,⟨Z887,(R Z4316 u91 91),Z7779,Z887⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5557 u62 62) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u15 Z2421 15),(R Z6494 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u65 Z202 65),Z3418,(R Z7297 u94 94),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),Z4659,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R (R Z5821 u62 62) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2607,Z6704,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z427 65),Z3620,Z7459,(R u65 Z427 65)⟩,⟨Z1183,Z5177,Z1183,Z1183⟩,⟨(R u57 Z2100 57),Z6092,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2736 53),Z6920,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3828,Z7627,(R u78 Z680 78)⟩,⟨Z1358,Z5389,Z1358,Z1358⟩,⟨Z2264,Z6294,Z2264,Z2264⟩,⟨(R u57 Z2918 57),(R Z7043 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 (R u117 Z3148 117) 121),Z7212,(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,(R (R Z4413 u62 62) u126 126),Z7824,Z916⟩,⟨Z1706,(R Z5717 u103 103),Z1706,Z1706⟩,⟨Z2461,(R Z6542 u94 94),Z2461,Z2461⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3489,Z7344,(R u102 (R u78 Z263 78) 102)⟩,⟨Z1097,(R (R Z4688 u62 62) u126 126),Z1097,Z1097⟩,⟨(R u102 Z1961 102),(R (R Z5858 u62 62) u126 126),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2661,Z6779,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z500 15),Z3690,Z7498,(R u15 Z500 15)⟩,⟨(R u96 Z1219 96),(R Z5214 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2152,Z6148,Z2152,Z2152⟩,⟨Z2753,Z6941,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z707 15),Z3866,Z7657,(R u15 Z707 15)⟩,⟨(R u96 Z1431 96),(R (R Z5410 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,⟨(R u121 Z2938 121),Z7083,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u128 (R u96 Z3299 96) 128),Z7242,(R u4 Z145 4)⟩,⟨(R Z968 u91 91),(R Z4564 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R (R (R Z5752 u62 62) u103 103) u126 126),Z1787,Z1787⟩,⟨Z2489,Z6592,Z2489,Z2489⟩⟩,⟨⟨Z334,Z3540,Z7400,Z334⟩,⟨(R Z1128 u94 94),(R (R Z4723 u62 62) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1981,Z5974,Z1981,Z1981⟩,⟨Z2681,(R Z6839 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z560 4),Z3733,(R Z7527 u94 94),(R u4 Z560 4)⟩,⟨(R Z1282 u91 91),(R (R Z5290 u62 62) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨(R u53 Z2818 53),Z6977,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z723 15),Z4172,Z7707,(R u15 Z723 15)⟩,⟨Z1485,(R (R Z5466 u91 91) u106 106),Z1485,Z1485⟩,⟨Z2342,Z6374,Z2342,Z2342⟩,⟨(R u121 Z2976 121),Z7119,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3352,Z7269,(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),(R (R Z4616 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5783 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6656,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3582,Z7435,(R u68 Z372 68)⟩,⟨Z1162,(R (R (R Z5100 u62 62) u91 91) u126 126),Z1162,Z1162⟩,⟨(R Z2052 u38 38),Z6038,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2714,Z6901,Z2714,Z2714⟩⟩,⟨⟨Z599,Z3778,(R Z7578 u94 94),Z599⟩,⟨Z1330,(R Z5330 u106 106),Z1330,Z1330⟩,⟨Z2236,(R Z6254 u94 94),Z2236,Z2236⟩,⟨(R Z2885 u64 64),Z7010,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4252,(R Z7743 u94 94),(R u1 Z814 1)⟩,⟨Z1568,(R Z5502 u91 91),Z1568,Z1568⟩,⟨(R u15 Z2405 15),Z6434,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 Z3028 121),Z7149,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3052,Z7173,(R u1 Z8 1)⟩,⟨(R u65 Z840 65),Z4292,(R Z7756 u94 94),(R u65 Z840 65)⟩,⟨(R u15 Z1573 15),(R (R (R Z5508 u62 62) u91 91) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2410 15),(R Z6454 u94 94),(R u15 Z2410 15),(R u15 Z2410 15)⟩⟩,⟨⟨(R u68 Z170 68),Z3372,Z7279,(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),Z4636,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R (R Z5794 u62 62) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,Z6666,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z389 1),Z3589,(R Z7447 u94 94),(R u1 Z389 1)⟩,⟨Z1169,(R (R (R Z5146 u62 62) u103 103) u126 126),Z1169,Z1169⟩,⟨(R u102 Z2068 102),Z6053,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2721 53),(R Z6907 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z615 15),Z3789,(R Z7588 u94 94),(R u15 Z615 15)⟩,⟨Z1338,Z5339,Z1338,Z1338⟩,⟨Z2241,Z6268,Z2241,Z2241⟩,⟨Z2897,Z7022,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3093,Z7194,(R u65 Z27 65)⟩,⟨Z895,(R Z4358 u91 91),Z7787,Z895⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5576,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2448 u103 103),Z6510,(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3428,Z7304,(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R Z4668 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5835 u62 62) u126 126),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨Z440,Z3639,Z7472,Z440⟩,⟨Z1195,(R (R Z5188 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z6110,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2741 117),Z6927,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3835,(R Z7643 u94 94),(R u78 Z689 78)⟩,⟨Z1394,Z5397,Z1394,Z1394⟩,⟨Z2275,Z6302,Z2275,Z2275⟩,⟨(R u57 Z2927 57),Z7053,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨Z88,(R Z3234 u64 64),Z7221,Z88⟩,⟨Z935,Z4420,Z7834,Z935⟩,⟨(R Z1734 u38 38),(R Z5725 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2472,(R Z6556 u94 94),Z2472,Z2472⟩⟩,⟨⟨Z281,Z3500,Z7362,Z281⟩,⟨Z1103,(R (R Z4702 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u102 Z1966 102),Z5867,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2667,Z6791,Z2667,Z2667⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3710,Z7509,(R (R Z540 u79 79) u91 91)⟩,⟨Z1231,Z5234,Z1231,Z1231⟩,⟨Z2160,Z6170,Z2160,Z2160⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6949 u94 94),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u15 Z712 15),Z3882,Z7679,(R u15 Z712 15)⟩,⟨(R u96 Z1438 96),Z5416,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2316,Z6338,Z2316,Z2316⟩,⟨(R u121 Z2943 121),Z7091,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u128 (R Z3311 u126 126) 128),(R Z7248 u94 94),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R Z5768 u106 106),Z1799,Z1799⟩,⟨(R u128 Z2494 128),Z6614,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3548,Z7412,(R u4 Z345 4)⟩,⟨Z1137,(R (R Z4731 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1998,Z5994,Z1998,Z1998⟩,⟨Z2692,Z6866,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z574 68),Z3741,Z7549,(R u68 Z574 68)⟩,⟨Z1300,Z5302,Z1300,Z1300⟩,⟨Z2221,Z6218,Z2221,Z2221⟩,⟨(R u117 Z2833 117),Z6989,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z731 15),Z4186,Z7720,(R u15 Z731 15)⟩,⟨(R Z1498 u94 94),(R Z5478 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2348,Z6392,Z2348,Z2348⟩,⟨(R u57 Z3001 57),Z7125,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3073 u64 64),Z7179,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4306 u62 62) u126 126),(R Z7763 u94 94),(R u65 Z851 65)⟩,⟨Z1594,(R (R (R Z5540 u62 62) u103 103) u126 126),Z1594,Z1594⟩,⟨(R u15 Z2414 15),Z6466,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u68 Z174 68),Z3378,Z7284,(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R (R Z4644 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5802,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,Z6678,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z398 1),Z3595,(R Z7451 u94 94),(R u1 Z398 1)⟩,⟨Z1176,(R (R (R Z5155 u62 62) u106 106) u126 126),Z1176,Z1176⟩,⟨Z2073,Z6066,Z2073,Z2073⟩,⟨(R u53 Z2726 53),Z6911,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3803,Z7602,(R u78 Z633 78)⟩,⟨Z1343,(R Z5377 u106 106),Z1343,Z1343⟩,⟨Z2246,Z6274,Z2246,Z2246⟩,⟨(R u128 Z2902 128),Z7031,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3097 128),Z7199,(R u65 Z31 65)⟩,⟨Z903,(R (R (R Z4364 u62 62) u91 91) u126 126),Z7794,Z903⟩,⟨(R u1 Z1672 1),(R (R Z5584 u62 62) u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6518,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨Z225,Z3465,Z7323,Z225⟩,⟨Z1077,Z4675,Z1077,Z1077⟩,⟨(R u117 Z1917 117),(R (R Z5845 u62 62) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z6728,Z2639,Z2639⟩⟩,⟨⟨Z464,Z3645,Z7477,Z464⟩,⟨(R Z1207 u32 32),(R Z5193 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2138,Z6126,Z2138,Z2138⟩,⟨(R u117 Z2745 117),Z6932,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z3854,(R Z7647 u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1404,Z5403,Z1404,Z1404⟩,⟨Z2287,Z6314,Z2287,Z2287⟩,⟨(R u121 Z2931 121),Z7071,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u128 Z3244 128),(R Z7228 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,(R Z4542 u103 103),Z7840,Z942⟩,⟨(R u102 Z1739 102),(R (R (R Z5736 u62 62) u103 103) u126 126),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2479 u64 64),Z6570,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z3506,Z7367,(R u15 Z301 15)⟩,⟨Z1118,Z4708,Z1118,Z1118⟩,⟨(R u102 Z1970 102),(R (R Z5872 u62 62) u126 126),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2671,Z6809,Z2671,Z2671⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3721,Z7516,(R (R Z545 u79 79) u91 91)⟩,⟨(R u57 Z1248 57),(R Z5264 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6186,Z2194,Z2194⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6964,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u15 Z716 15),Z3886,(R Z7692 u94 94),(R u15 Z716 15)⟩,⟨Z1450,(R Z5425 u91 91),Z1450,Z1450⟩,⟨Z2321,Z6350,Z2321,Z2321⟩,⟨(R u57 Z2948 57),Z7098,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3323,Z7257,(R u4 Z157 4)⟩,⟨(R u4 Z986 4),(R Z4588 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R Z5774 u106 106),Z1815,Z1815⟩,⟨(R u128 Z2499 128),Z6630,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3566,(R Z7424 u94 94),(R u4 Z352 4)⟩,⟨Z1154,(R (R Z5071 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨Z2697,Z6885,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z583 68),Z3759,Z7567,(R u68 Z583 68)⟩,⟨Z1311,Z5309,Z1311,Z1311⟩,⟨Z2225,Z6226,Z2225,Z2225⟩,⟨(R u117 Z2847 117),(R Z6998 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4226,Z7727,(R (R Z784 u14 14) u32 32)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R Z5493 u91 91),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2378 78),(R Z6410 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3011 57),(R Z7132 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3084 128),Z7185,(R u1 Z16 1)⟩,⟨Z877,Z4310,Z7772,Z877⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2418,Z6481,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z182 1),Z3413,Z7290,(R u1 Z182 1)⟩,⟨(R u53 Z1043 53),Z4652,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R (R Z5812 u62 62) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2601,Z6692,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z421 65),Z3602,Z7456,(R u65 Z421 65)⟩,⟨Z1180,Z5171,Z1180,Z1180⟩,⟨(R u57 Z2086 57),Z6082,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2731 53),Z6915,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z645,Z3823,Z7621,Z645⟩,⟨Z1348,Z5382,Z1348,Z1348⟩,⟨Z2256,Z6282,Z2256,Z2256⟩,⟨Z2908,Z7038,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 (R u53 Z3122 53) 57),Z7206,(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,Z4388,Z7819,Z913⟩,⟨(R u65 Z1698 65),(R (R Z5709 u103 103) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2456,(R Z6534 u94 94),Z2456,Z2456⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3472,Z7337,(R (R Z254 u14 14) u38 38)⟩,⟨Z1090,(R (R Z4685 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u102 Z1955 102),(R (R Z5852 u62 62) u126 126),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2649,Z6750,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z478 78),Z3682,Z7483,(R u78 Z478 78)⟩,⟨(R u96 Z1213 96),Z5207,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2147,Z6138,Z2147,Z2147⟩,⟨(R u117 Z2750 117),Z6937,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z3861,Z7654,(R (R u78 Z703 78) u94 94)⟩,⟨Z1418,Z5407,Z1418,Z1418⟩,⟨(R Z2292 u106 106),Z6322,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2935 121),Z7076,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3263,Z7235,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),(R Z4552 u103 103),Z7849,(R Z964 u91 91)⟩,⟨Z1765,(R Z5746 u103 103),Z1765,Z1765⟩,⟨(R u128 Z2486 128),Z6582,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3536,Z7389,(R (R Z329 u79 79) u103 103)⟩,⟨Z1125,Z4720,Z1125,Z1125⟩,⟨(R u102 Z1974 102),Z5962,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2678,Z6823,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z554 4),Z3729,Z7520,(R u4 Z554 4)⟩,⟨(R u121 Z1271 121),(R (R Z5283 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6197,Z2210,Z2210⟩,⟨(R u53 Z2809 53),(R Z6972 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z720 15),Z4164,Z7701,(R u15 Z720 15)⟩,⟨Z1471,(R (R Z5455 u91 91) u103 103),Z1471,Z1471⟩,⟨Z2332,(R Z6362 u94 94),Z2332,Z2332⟩,⟨(R u57 Z2955 57),Z7109,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3339,Z7262,(R u68 Z162 68)⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z5779 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6644,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3575,Z7430,(R u68 Z366 68)⟩,⟨Z1158,Z5083,Z1158,Z1158⟩,⟨Z2047,Z6022,Z2047,Z2047⟩,⟨Z2706,Z6895,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z590 68),Z3763,Z7574,(R u68 Z590 68)⟩,⟨Z1322,(R Z5324 u91 91),Z1322,Z1322⟩,⟨Z2233,Z6246,Z2233,Z2233⟩,⟨(R Z2881 u64 64),Z7005,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4247 u62 62) u126 126),(R Z7736 u94 94),(R u78 Z799 78)⟩,⟨(R u15 Z1565 15),(R Z5498 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2402,Z6426,Z2402,Z2402⟩,⟨(R u57 Z3015 57),Z7140,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3089 128),Z7190,(R u65 Z21 65)⟩,⟨Z888,(R (R Z4332 u91 91) u106 106),Z7782,Z888⟩,⟨(R u96 Z1649 96),(R (R Z5564 u62 62) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,Z6498,Z2428,Z2428⟩⟩,⟨⟨(R u65 Z206 65),Z3420,Z7298,(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),Z4662,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5822,Z1871,Z1871⟩,⟨Z2608,Z6714,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z428 65),Z3632,Z7462,(R u65 Z428 65)⟩,⟨Z1185,(R (R Z5181 u62 62) u126 126),Z1185,Z1185⟩,⟨(R u57 Z2102 57),Z6094,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2737 117),Z6921,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3829,(R Z7633 u94 94),(R u78 Z682 78)⟩,⟨Z1363,Z5390,Z1363,Z1363⟩,⟨Z2266,Z6296,Z2266,Z2266⟩,⟨(R u57 Z2920 57),Z7044,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 (R u117 Z3149 117) 121),Z7215,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R (R Z4414 u62 62) u126 126),Z7825,Z917⟩,⟨Z1712,(R Z5718 u103 103),Z1712,Z1712⟩,⟨Z2463,(R Z6546 u94 94),Z2463,Z2463⟩⟩,⟨⟨(R u102 Z264 102),Z3491,Z7350,(R u102 Z264 102)⟩,⟨Z1098,Z4694,Z1098,Z1098⟩,⟨(R u102 Z1962 102),(R (R Z5860 u62 62) u126 126),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2662,Z6781,Z2662,Z2662⟩⟩,⟨⟨(R u15 Z505 15),Z3691,Z7499,(R u15 Z505 15)⟩,⟨(R u96 Z1222 96),(R Z5219 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2154,Z6150,Z2154,Z2154⟩,⟨(R u53 Z2754 53),Z6942,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z708 15),Z3868,Z7670,(R u15 Z708 15)⟩,⟨(R u96 Z1432 96),Z5411,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2299,Z6329,Z2299,Z2299⟩,⟨(R u121 Z2939 121),(R Z7085 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u128 (R u96 Z3300 96) 128),Z7243,(R u4 Z146 4)⟩,⟨(R Z969 u91 91),(R Z4572 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,(R Z5753 u106 106),Z1788,Z1788⟩,⟨(R u128 Z2490 128),Z6594,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3542,(R Z7401 u94 94),(R u4 Z335 4)⟩,⟨Z1129,(R (R Z4724 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1982,Z5978,Z1982,Z1982⟩,⟨Z2683,(R Z6843 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z561 4),Z3735,(R Z7528 u94 94),(R u4 Z561 4)⟩,⟨Z1288,Z5291,Z1288,Z1288⟩,⟨Z2216,Z6210,Z2216,Z2216⟩,⟨(R u53 Z2819 53),Z6978,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z724 15),Z4175,Z7708,(R u15 Z724 15)⟩,⟨Z1487,(R (R Z5468 u91 91) u106 106),Z1487,Z1487⟩,⟨Z2344,Z6378,Z2344,Z2344⟩,⟨(R u121 Z2981 121),Z7120,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3353,Z7273,(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),Z4618,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6658,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3583,Z7438,(R u68 Z373 68)⟩,⟨Z1163,(R Z5104 u103 103),Z1163,Z1163⟩,⟨(R Z2053 u38 38),Z6042,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2715,Z6902,Z2715,Z2715⟩⟩,⟨⟨(R u15 Z611 15),Z3780,Z7582,(R u15 Z611 15)⟩,⟨Z1334,Z5331,Z1334,Z1334⟩,⟨Z2237,(R Z6256 u94 94),Z2237,Z2237⟩,⟨Z2891,Z7013,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z817 1),(R Z4256 u91 91),(R Z7744 u94 94),(R u1 Z817 1)⟩,⟨(R u15 Z1569 15),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2406,Z6440,Z2406,Z2406⟩,⟨(R u121 Z3036 121),Z7160,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3061,Z7176,(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z4295,(R Z7759 u94 94),(R u65 Z843 65)⟩,⟨(R u96 Z1581 96),(R (R Z5532 u103 103) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u15 Z2411 15),(R Z6455 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩⟩,⟨⟨(R u68 Z171 68),Z3373,Z7280,(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R (R Z4641 u62 62) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z5795,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,Z6673,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z392 1),Z3591,(R Z7448 u94 94),(R u1 Z392 1)⟩,⟨Z1172,(R Z5148 u106 106),Z1172,Z1172⟩,⟨(R u102 Z2070 102),Z6054,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2722 53),Z6908,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z619,Z3791,(R Z7594 u94 94),Z619⟩,⟨(R Z1339 u94 94),(R (R (R Z5371 u62 62) u103 103) u126 126),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨(R u128 Z2899 128),Z7023,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3094,Z7196,(R u65 Z28 65)⟩,⟨Z897,(R (R (R Z4361 u62 62) u91 91) u126 126),Z7788,Z897⟩,⟨Z1659,(R (R Z5579 u62 62) u126 126),Z1659,Z1659⟩,⟨(R (R Z2449 u79 79) u103 103),Z6512,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z214 65),Z3430,Z7305,(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),Z4670,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5837 u62 62) u126 126),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2623,(R Z6721 u94 94),Z2623,Z2623⟩⟩,⟨⟨Z456,Z3641,Z7474,Z456⟩,⟨Z1198,(R (R Z5190 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2742 117),Z6928,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3837,(R Z7644 u94 94),(R u78 Z691 78)⟩,⟨Z1396,Z5398,Z1396,Z1396⟩,⟨Z2276,Z6305,Z2276,Z2276⟩,⟨(R u57 Z2928 57),Z7065,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3235 u64 64),Z7223,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R Z4520 u103 103),Z7835,Z938⟩,⟨(R Z1735 u38 38),(R Z5729 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2475 u64 64),(R Z6558 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),Z3501,Z7364,(R u15 Z289 15)⟩,⟨Z1108,(R (R Z4703 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u102 Z1967 102),(R (R Z5868 u62 62) u126 126),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2668,Z6795,Z2668,Z2668⟩⟩,⟨⟨(R Z541 u79 79),Z3716,Z7510,(R Z541 u79 79)⟩,⟨Z1235,(R Z5261 u103 103),Z1235,Z1235⟩,⟨Z2161,Z6174,Z2161,Z2161⟩,⟨(R u117 Z2783 117),Z6950,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z713 15),Z3883,Z7682,(R u15 Z713 15)⟩,⟨(R u96 Z1439 96),(R (R Z5417 u62 62) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨(R u121 Z2944 121),Z7092,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3317,(R Z7251 u94 94),(R u4 Z154 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,(R Z5769 u106 106),Z1805,Z1805⟩,⟨(R u128 Z2496 128),Z6618,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3550,Z7414,(R u4 Z346 4)⟩,⟨Z1146,(R (R Z4732 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨Z2693,Z6875,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z577 68),Z3743,Z7552,(R u68 Z577 68)⟩,⟨Z1302,(R (R Z5305 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2222,Z6220,Z2222,Z2222⟩,⟨(R u117 Z2836 117),(R Z6992 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z758,Z4188,Z7723,Z758⟩,⟨Z1499,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1499,Z1499⟩,⟨Z2349,Z6394,Z2349,Z2349⟩,⟨(R u57 Z3002 57),(R Z7128 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3074 u64 64),Z7182,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4307 u62 62) u126 126),(R Z7766 u94 94),(R u65 Z854 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5542 u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2415,Z6470,Z2415,Z2415⟩⟩,⟨⟨Z175,Z3380,Z7285,Z175⟩,⟨(R u53 Z1032 53),Z4646,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R (R Z5805 u62 62) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,Z6680,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z404 1),Z3596,Z7453,(R u1 Z404 1)⟩,⟨Z1177,Z5162,Z1177,Z1177⟩,⟨Z2076,Z6070,Z2076,Z2076⟩,⟨(R u53 Z2727 53),Z6912,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3805,Z7615,(R u78 Z634 78)⟩,⟨Z1344,(R Z5379 u106 106),Z1344,Z1344⟩,⟨Z2248,Z6276,Z2248,Z2248⟩,⟨(R u128 Z2903 128),Z7032,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3098,Z7200,(R u65 Z32 65)⟩,⟨Z905,(R Z4366 u91 91),Z7809,Z905⟩,⟨(R u65 Z1689 65),Z5585,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6522,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨Z228,Z3467,Z7329,Z228⟩,⟨Z1082,Z4676,Z1082,Z1082⟩,⟨(R u102 Z1951 102),Z5846,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2645,Z6734,Z2645,Z2645⟩⟩,⟨⟨(R Z466 u14 14),Z3647,Z7479,(R Z466 u14 14)⟩,⟨(R Z1208 u32 32),Z5194,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,(R Z6130 u94 94),Z2140,Z2140⟩,⟨(R u117 Z2747 117),Z6934,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3858,(R Z7648 u94 94),(R u78 Z700 78)⟩,⟨Z1409,Z5404,Z1409,Z1409⟩,⟨(R Z2289 u106 106),Z6316,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2932 121),(R Z7072 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u128 Z3245 128),Z7229,(R u68 (R u65 Z115 65) 68)⟩,⟨Z944,(R (R (R Z4546 u62 62) u103 103) u126 126),Z7843,Z944⟩,⟨(R u102 Z1744 102),(R Z5737 u103 103),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2481,Z6578,Z2481,Z2481⟩⟩,⟨⟨Z304,Z3527,Z7368,Z304⟩,⟨Z1121,(R (R Z4714 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u102 Z1971 102),Z5923,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2672,Z6815,Z2672,Z2672⟩⟩,⟨⟨Z546,Z3722,Z7517,Z546⟩,⟨Z1256,(R (R (R Z5266 u62 62) u103 103) u126 126),Z1256,Z1256⟩,⟨Z2196,Z6190,Z2196,Z2196⟩,⟨Z2806,Z6967,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z3966 u62 62) u126 126),(R Z7693 u94 94),(R u15 Z717 15)⟩,⟨Z1452,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1452,Z1452⟩,⟨Z2322,Z6353,Z2322,Z2322⟩,⟨(R u57 Z2949 57),Z7104,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3325,Z7259,(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z4596,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1816 u103 103),(R Z5775 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u128 Z2500 128),Z6634,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3568,Z7425,(R u4 Z353 4)⟩,⟨Z1155,Z5079,Z1155,Z1155⟩,⟨Z2035,Z6014,Z2035,Z2035⟩,⟨Z2699,Z6886,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z586 68),Z3760,(R Z7568 u94 94),(R u68 Z586 68)⟩,⟨Z1313,(R (R Z5310 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2228,Z6234,Z2228,Z2228⟩,⟨Z2859,Z7001,Z2859,Z2859⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4228,Z7730,(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5494 u91 91),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6414,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u57 Z3012 57),(R Z7133 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3085 128),Z7186,(R u1 Z17 1)⟩,⟨Z882,Z4311,Z7773,Z882⟩,⟨(R u96 Z1640 96),Z5551,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2419 15),Z6484,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u1 Z186 1),Z3415,Z7295,(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),Z4655,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R (R Z5814 u62 62) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2602,Z6694,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z422 65),Z3603,Z7457,(R u65 Z422 65)⟩,⟨Z1181,Z5173,Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z6086,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2732 53),Z6917,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3826,Z7623,(R Z651 u79 79)⟩,⟨Z1349,Z5383,Z1349,Z1349⟩,⟨Z2258,Z6284,Z2258,Z2258⟩,⟨(R u57 Z2916 57),Z7040,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z3123 53) 57),Z7209,(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,Z4408,Z7820,Z914⟩,⟨(R u65 Z1700 65),(R (R Z5714 u103 103) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2458,(R Z6536 u94 94),Z2458,Z2458⟩⟩,⟨⟨(R u78 Z256 78),Z3483,Z7338,(R u78 Z256 78)⟩,⟨Z1093,(R (R Z4686 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u102 Z1957 102),Z5854,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2658,Z6755,Z2658,Z2658⟩⟩,⟨⟨(R Z490 u106 106),Z3684,Z7484,(R Z490 u106 106)⟩,⟨(R u96 Z1216 96),(R Z5208 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2149,Z6142,Z2149,Z2149⟩,⟨(R u117 Z2751 117),Z6938,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z3862,Z7655,(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1419 u32 32),Z5408,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,Z6324,Z2293,Z2293⟩,⟨(R u121 Z2936 121),Z7077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R u128 Z3295 128),(R Z7238 u94 94),(R u4 Z143 4)⟩,⟨Z966,(R Z4556 u106 106),Z966,Z966⟩,⟨Z1777,(R (R (R Z5748 u62 62) u103 103) u126 126),Z1777,Z1777⟩,⟨Z2487,Z6589,Z2487,Z2487⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3538,Z7395,(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1126 u94 94),(R (R Z4721 u62 62) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z1975 102),Z5966,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2679,Z6826,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z555 4),Z3730,(R Z7522 u94 94),(R u4 Z555 4)⟩,⟨(R u121 Z1279 121),Z5284,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6198,Z2212,Z2212⟩,⟨(R u53 Z2810 53),Z6973,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z721 15),Z4167,Z7702,(R u15 Z721 15)⟩,⟨Z1472,(R (R Z5456 u91 91) u103 103),Z1472,Z1472⟩,⟨Z2334,Z6366,Z2334,Z2334⟩,⟨(R u57 Z2956 57),Z7113,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3341,Z7263,(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),Z4612,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5780 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6646,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3577,Z7431,(R u68 Z367 68)⟩,⟨Z1160,(R (R Z5086 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2050,Z6030,Z2050,Z2050⟩,⟨Z2707,Z6897,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z592 68),Z3775,Z7575,(R u68 Z592 68)⟩,⟨Z1328,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1328,Z1328⟩,⟨Z2234,Z6250,Z2234,Z2234⟩,⟨(R Z2883 u64 64),Z7006,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4248 u62 62) u126 126),(R Z7738 u94 94),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1566,(R Z5500 u91 91),Z1566,Z1566⟩,⟨Z2403,Z6430,Z2403,Z2403⟩,⟨(R u121 Z3026 121),Z7141,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3090 128),Z7191,(R u65 Z22 65)⟩,⟨Z890,(R Z4336 u91 91),Z7783,Z890⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5570 u62 62) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2430,Z6500,Z2430,Z2430⟩⟩,⟨⟨(R u65 Z207 65),Z3422,Z7301,(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z4665 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R (R Z5826 u62 62) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2609,Z6715,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z430 65),Z3633,Z7465,(R u65 Z430 65)⟩,⟨Z1186,Z5183,Z1186,Z1186⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2738 117),(R Z6922 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3830,Z7634,(R u78 Z683 78)⟩,⟨Z1364,Z5394,Z1364,Z1364⟩,⟨Z2267,Z6297,Z2267,Z2267⟩,⟨(R u57 Z2921 57),Z7047,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3211,(R Z7217 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,(R (R Z4415 u62 62) u126 126),Z7827,Z922⟩,⟨Z1715,(R Z5722 u103 103),Z1715,Z1715⟩,⟨Z2465,(R Z6548 u94 94),Z2465,Z2465⟩⟩,⟨⟨(R u78 Z268 78),Z3493,(R Z7353 u94 94),(R u78 Z268 78)⟩,⟨Z1099,Z4696,Z1099,Z1099⟩,⟨(R u102 Z1963 102),(R (R Z5862 u62 62) u126 126),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2663,Z6784,Z2663,Z2663⟩⟩,⟨⟨(R u15 Z512 15),Z3696,Z7501,(R u15 Z512 15)⟩,⟨(R u96 Z1223 96),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2157,Z6154,Z2157,Z2157⟩,⟨(R u53 Z2757 53),Z6943,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z709 15),Z3875,Z7673,(R u15 Z709 15)⟩,⟨(R u96 Z1433 96),Z5412,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2302,Z6330,Z2302,Z2302⟩,⟨(R u121 Z2940 121),Z7086,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u128 (R u96 Z3308 96) 128),Z7244,(R u4 Z147 4)⟩,⟨Z970,(R Z4576 u106 106),Z970,Z970⟩,⟨Z1789,(R Z5755 u106 106),Z1789,Z1789⟩,⟨Z2491,Z6602,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z339 4),Z3543,Z7402,(R u4 Z339 4)⟩,⟨Z1132,Z4726,Z1132,Z1132⟩,⟨Z1984,Z5982,Z1984,Z1984⟩,⟨Z2684,(R Z6845 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z563 4),Z3737,Z7531,(R u4 Z563 4)⟩,⟨Z1294,(R (R Z5296 u62 62) u126 126),Z1294,Z1294⟩,⟨Z2217,Z6212,Z2217,Z2217⟩,⟨(R u53 Z2820 53),Z6979,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4181 u62 62) u126 126),Z7712,(R u15 Z725 15)⟩,⟨(R Z1495 u94 94),(R (R Z5470 u91 91) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,Z6382,Z2345,Z2345⟩,⟨(R (R Z2998 u106 106) u126 126),Z7122,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3355,Z7274,(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),Z4620,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6660,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3585,Z7439,(R u68 Z378 68)⟩,⟨Z1164,(R (R Z5113 u62 62) u126 126),Z1164,Z1164⟩,⟨(R Z2054 u38 38),Z6046,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2716,Z6904,Z2716,Z2716⟩⟩,⟨⟨(R u15 Z612 15),Z3784,Z7584,(R u15 Z612 15)⟩,⟨(R Z1335 u94 94),Z5334,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2238,Z6258,Z2238,Z2238⟩,⟨(R u128 Z2893 128),Z7016,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4275 u106 106),(R Z7745 u94 94),(R u1 Z819 1)⟩,⟨(R u15 Z1570 15),(R Z5505 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2407,Z6442,Z2407,Z2407⟩,⟨(R u121 Z3037 121),Z7164,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3068,Z7177,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z4296,(R Z7760 u94 94),(R u65 Z845 65)⟩,⟨(R u96 Z1583 96),(R Z5533 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2412,(R Z6456 u94 94),Z2412,Z2412⟩⟩,⟨⟨(R u68 Z172 68),Z3375,Z7281,(R u68 Z172 68)⟩,⟨Z1018,(R (R Z4642 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u68 Z1848 68),(R (R Z5800 u62 62) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2581,Z6674,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z395 1),Z3593,(R Z7449 u94 94),(R u1 Z395 1)⟩,⟨Z1174,(R Z5150 u106 106),Z1174,Z1174⟩,⟨(R u102 Z2071 102),Z6058,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2724 53),Z6909,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3799,Z7599,(R u78 Z631 78)⟩,⟨(R Z1340 u94 94),(R Z5375 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨(R u128 Z2900 128),Z7024,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3095 128),Z7197,(R u65 Z29 65)⟩,⟨Z899,(R (R (R Z4362 u62 62) u91 91) u126 126),Z7789,Z899⟩,⟨(R u1 Z1663 1),(R (R Z5582 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u79 79),Z6513,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z218 65),Z3462,Z7317,(R u65 Z218 65)⟩,⟨Z1070,Z4672,Z1070,Z1070⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5841 u62 62) u126 126),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2634,Z6722,Z2634,Z2634⟩⟩,⟨⟨(R Z461 u14 14),Z3642,Z7475,(R Z461 u14 14)⟩,⟨(R Z1203 u32 32),Z5191,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),Z6118,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2743 117),Z6929,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3839,(R Z7645 u94 94),(R u78 Z693 78)⟩,⟨Z1398,(R (R Z5401 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2278,Z6306,Z2278,Z2278⟩,⟨(R u57 Z2929 57),Z7068,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3237,Z7224,(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,(R Z4524 u103 103),Z7837,Z940⟩,⟨Z1736,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1736,Z1736⟩,⟨(R Z2477 u64 64),(R Z6560 u94 94),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u15 Z290 15),Z3503,Z7365,(R u15 Z290 15)⟩,⟨Z1114,(R (R Z4704 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u102 Z1968 102),(R (R Z5869 u62 62) u126 126),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2669,Z6797,Z2669,Z2669⟩⟩,⟨⟨(R Z543 u91 91),Z3718,(R Z7512 u94 94),(R Z543 u91 91)⟩,⟨(R u57 Z1239 57),(R Z5262 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2162,Z6178,Z2162,Z2162⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6956,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u15 Z714 15),Z3884,(R Z7688 u94 94),(R u15 Z714 15)⟩,⟨(R Z1444 u91 91),(R (R Z5420 u91 91) u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2319,Z6342,Z2319,Z2319⟩,⟨(R u121 Z2945 121),Z7095,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3319,(R Z7252 u94 94),(R u4 Z155 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1813 u103 103),(R (R (R Z5772 u62 62) u106 106) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u128 Z2497 128),Z6620,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3559,Z7420,(R u4 Z347 4)⟩,⟨Z1151,(R Z5058 u91 91),Z1151,Z1151⟩,⟨Z2002,Z6002,Z2002,Z2002⟩,⟨Z2694,Z6878,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z580 68),Z3756,Z7558,(R u68 Z580 68)⟩,⟨Z1305,Z5306,Z1305,Z1305⟩,⟨Z2223,Z6222,Z2223,Z2223⟩,⟨(R u117 Z2843 117),(R Z6995 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4196 u91 91),Z7724,(R u15 Z765 15)⟩,⟨Z1505,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1505,Z1505⟩,⟨(R (R (R Z2372 u14 14) u38 38) u62 62),Z6402,(R (R (R Z2372 u14 14) u38 38) u62 62),(R (R (R Z2372 u14 14) u38 38) u62 62)⟩,⟨(R u57 Z3003 57),(R Z7129 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3075 u64 64),Z7183,(R u1 Z14 1)⟩,⟨Z859,(R (R Z4308 u62 62) u126 126),Z7770,Z859⟩,⟨(R u96 Z1637 96),(R Z5544 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2416 15),Z6474,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R u1 Z176 1),Z3385,Z7287,(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),Z4648,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5808,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2599,Z6682,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z415 65),Z3599,Z7454,(R u65 Z415 65)⟩,⟨Z1178,(R (R Z5163 u62 62) u126 126),Z1178,Z1178⟩,⟨(R Z2081 u103 103),Z6074,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2728 53),Z6913,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3806,Z7618,(R u78 Z635 78)⟩,⟨Z1346,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1346,Z1346⟩,⟨Z2253,Z6278,Z2253,Z2253⟩,⟨Z2904,Z7034,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3102,Z7204,(R u65 Z33 65)⟩,⟨Z908,(R Z4368 u91 91),Z7812,Z908⟩,⟨(R u65 Z1692 65),(R (R Z5586 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6524,Z2454,Z2454⟩⟩,⟨⟨(R Z249 u14 14),Z3470,(R Z7333 u94 94),(R Z249 u14 14)⟩,⟨Z1087,Z4677,Z1087,Z1087⟩,⟨(R u102 Z1952 102),(R (R Z5848 u62 62) u126 126),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2647,Z6745,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z467 78),Z3649,Z7480,(R u78 Z467 78)⟩,⟨(R u96 Z1210 96),Z5203,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2141,Z6134,Z2141,Z2141⟩,⟨(R u117 Z2748 117),Z6935,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z3859,(R Z7649 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1410,Z5405,Z1410,Z1410⟩,⟨(R Z2290 u106 106),Z6318,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2933 121),Z7073,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 Z3246 128),Z7232,(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,(R (R (R Z4547 u62 62) u103 103) u126 126),Z7844,Z950⟩,⟨(R u102 Z1750 102),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u128 Z2483 128),Z6580,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨Z310,Z3530,Z7383,Z310⟩,⟨(R Z1123 u94 94),(R (R Z4716 u62 62) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z1972 102),Z5954,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2673,(R Z6819 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z548 4),Z3726,Z7518,(R u4 Z548 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6194 u94 94),Z2198,Z2198⟩,⟨(R u53 Z2807 53),Z6968,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z718 15),Z4127,Z7699,(R u15 Z718 15)⟩,⟨Z1469,(R Z5430 u91 91),Z1469,Z1469⟩,⟨Z2325,Z6354,Z2325,Z2325⟩,⟨(R u57 Z2950 57),Z7107,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3331,Z7260,(R u68 Z160 68)⟩,⟨(R u4 Z989 4),Z4600,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1817 u103 103),(R Z5776 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2502,Z6638,Z2502,Z2502⟩⟩,⟨⟨(R u68 Z361 68),Z3572,Z7428,(R u68 Z361 68)⟩,⟨Z1156,Z5080,Z1156,Z1156⟩,⟨Z2038,Z6018,Z2038,Z2038⟩,⟨Z2701,(R Z6891 u94 94),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z587 68),Z3761,Z7572,(R u68 Z587 68)⟩,⟨Z1316,Z5311,Z1316,Z1316⟩,⟨Z2230,Z6238,Z2230,Z2230⟩,⟨Z2878,Z7003,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4245 u62 62) u126 126),(R Z7734 u94 94),(R u78 Z797 78)⟩,⟨Z1553,(R Z5496 u91 91),Z1553,Z1553⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6418,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u57 Z3013 57),Z7137,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3086,Z7188,(R u1 Z18 1)⟩,⟨Z885,Z4312,Z7778,Z885⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5556,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u15 Z2420 15),Z6486,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u1 Z193 1),Z3417,Z7296,(R u1 Z193 1)⟩,⟨(R u117 Z1056 117),Z4656,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R (R Z5816 u62 62) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2606,Z6702,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z424 65),Z3613,Z7458,(R u65 Z424 65)⟩,⟨Z1182,(R (R Z5176 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6090,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2735 53),Z6919,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3827,Z7624,(R u78 Z679 78)⟩,⟨Z1351,(R (R Z5388 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2259,Z6286,Z2259,Z2259⟩,⟨(R u57 Z2917 57),Z7042,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 (R u117 Z3142 117) 121),Z7210,(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,Z4410,Z7821,Z915⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z6538 u94 94),Z2459,Z2459⟩⟩,⟨⟨(R u78 Z262 78),Z3488,Z7340,(R u78 Z262 78)⟩,⟨Z1095,(R (R Z4687 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u102 Z1959 102),(R (R Z5855 u62 62) u126 126),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2660,Z6761,Z2660,Z2660⟩⟩,⟨⟨Z493,Z3686,Z7486,Z493⟩,⟨(R u96 Z1217 96),(R (R Z5211 u91 91) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨(R u117 Z2752 117),Z6940,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z706 15),Z3863,Z7656,(R u15 Z706 15)⟩,⟨(R Z1420 u32 32),Z5409,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2294 u106 106),Z6326,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2937 121),Z7079,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 (R u96 Z3297 96) 128),Z7239,(R u4 Z144 4)⟩,⟨(R Z967 u91 91),(R Z4563 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,(R (R (R Z5750 u62 62) u103 103) u126 126),Z1782,Z1782⟩,⟨(R u128 Z2488 128),Z6590,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3539,Z7399,(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1127 u94 94),(R (R Z4722 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z1976 102),Z5970,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2680,Z6836,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z557 4),Z3732,(R Z7525 u94 94),(R u4 Z557 4)⟩,⟨(R u121 Z1280 121),Z5285,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z6202,Z2213,Z2213⟩,⟨(R u53 Z2817 53),Z6976,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z722 15),Z4171,Z7703,(R u15 Z722 15)⟩,⟨Z1473,(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),Z1473,Z1473⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨(R u121 Z2974 121),Z7115,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3351,Z7266,(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),(R (R Z4614 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6654,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3581,(R Z7434 u94 94),(R u68 Z371 68)⟩,⟨Z1161,Z5087,Z1161,Z1161⟩,⟨(R Z2051 u38 38),Z6034,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2713,Z6898,Z2713,Z2713⟩⟩,⟨⟨Z595,Z3776,Z7576,Z595⟩,⟨Z1329,(R Z5326 u91 91),Z1329,Z1329⟩,⟨Z2235,Z6252,Z2235,Z2235⟩,⟨(R Z2884 u64 64),Z7007,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z811,Z4250,(R Z7739 u94 94),Z811⟩,⟨(R u15 Z1567 15),(R (R (R Z5501 u62 62) u91 91) u126 126),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2404,Z6431,Z2404,Z2404⟩,⟨(R u121 Z3027 121),Z7142,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3091 128),(R Z7192 u94 94),(R u65 Z24 65)⟩,⟨Z892,(R Z4344 u91 91),Z7784,Z892⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5571,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2433,Z6502,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z208 65),Z3424,Z7302,(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R (R Z4666 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R (R Z5830 u62 62) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2610,Z6716,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z431 65),Z3635,Z7470,(R u65 Z431 65)⟩,⟨Z1189,Z5184,Z1189,Z1189⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2739 117),Z6923,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3831,Z7640,(R u78 Z685 78)⟩,⟨Z1365,(R (R Z5395 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2268,Z6298,Z2268,Z2268⟩,⟨(R u57 Z2922 57),Z7049,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3232 u64 64),Z7218,(R u68 (R u65 Z64 65) 68)⟩,⟨Z928,(R (R Z4416 u62 62) u126 126),Z7830,Z928⟩,⟨Z1720,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1720,Z1720⟩,⟨Z2467,(R Z6550 u94 94),Z2467,Z2467⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3495,(R Z7356 u94 94),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1101,Z4700,Z1101,Z1101⟩,⟨(R u102 Z1964 102),(R (R Z5864 u62 62) u126 126),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2665,Z6787,Z2665,Z2665⟩⟩,⟨⟨Z517,Z3707,(R Z7502 u94 94),Z517⟩,⟨(R u96 Z1226 96),(R Z5221 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2158,Z6160,Z2158,Z2158⟩,⟨(R u53 Z2760 53),Z6944,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z710 15),Z3880,Z7675,(R u15 Z710 15)⟩,⟨Z1435,(R (R Z5413 u62 62) u126 126),Z1435,Z1435⟩,⟨Z2306,Z6334,Z2306,Z2306⟩,⟨(R u121 Z2941 121),Z7087,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u128 (R u96 Z3309 96) 128),Z7245,(R u4 Z151 4)⟩,⟨(R u4 Z973 4),(R Z4580 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1790,Z1790⟩,⟨(R u128 Z2492 128),Z6606,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3546,Z7408,(R u4 Z340 4)⟩,⟨Z1134,(R (R Z4729 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1986,Z5986,Z1986,Z1986⟩,⟨Z2690,Z6853,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z564 4),Z3738,Z7536,(R u4 Z564 4)⟩,⟨Z1296,Z5297,Z1296,Z1296⟩,⟨Z2219,Z6213,Z2219,Z2219⟩,⟨(R u53 Z2821 53),(R Z6982 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4182 u62 62) u126 126),Z7714,(R u15 Z728 15)⟩,⟨(R Z1496 u94 94),(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2346,Z6386,Z2346,Z2346⟩,⟨Z2999,Z7123,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3357,Z7275,(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),Z4624,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6662,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3586,Z7441,(R u68 Z379 68)⟩,⟨Z1165,Z5114,Z1165,Z1165⟩,⟨(R Z2056 u38 38),Z6049,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2717,Z6905,Z2717,Z2717⟩⟩,⟨⟨(R u15 Z613 15),Z3786,Z7585,(R u15 Z613 15)⟩,⟨(R Z1336 u94 94),Z5337,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,Z6262,Z2239,Z2239⟩,⟨(R u128 Z2894 128),Z7018,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4276 u106 106),(R Z7754 u94 94),(R u1 Z825 1)⟩,⟨Z1571,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1571,Z1571⟩,⟨(R u15 Z2408 15),Z6450,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 Z3039 121),Z7165,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41121 ok41121)
