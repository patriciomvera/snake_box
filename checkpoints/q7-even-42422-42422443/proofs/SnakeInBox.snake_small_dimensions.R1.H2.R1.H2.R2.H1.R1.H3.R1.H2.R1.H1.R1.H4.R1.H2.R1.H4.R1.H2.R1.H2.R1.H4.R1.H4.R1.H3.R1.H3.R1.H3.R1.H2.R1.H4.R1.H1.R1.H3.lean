import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s25287 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178841) (lf 548869) (lf 548869)) (node (lf 6715398561535624495238) (lf 9371756733043346669614) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489772093574) (lf 855780692867924016) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257863) (lf 8117423177522647384120) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 1008900883457245228) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1144013269855240244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758551622) (lf 8560280119092047478796) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16040911055)) (node (node (lf 83418980732527781374738436) (lf 1144050653720461432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639143) (lf 9371873843126332932172) (lf 12416639143) (lf 12416639143)) (node (lf 119311441649815) (lf 8117423157731438084116) (lf 119311441649815) (lf 119311441649815)) (lf 2089151)) (node (node (lf 33537319477261) (lf 1144034160575987740) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341879) (lf 9371981933915436531796) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218701) (lf 8117396142730743578656) (lf 139103322218701) (lf 139103322218701)) (lf 3326241))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 8043708253324154880046) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 7674512144379207122956) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 8560226103384309628990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 774698310208405636) (lf 1116991672560844852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 981884781841825846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 7674638246268285353998) (lf 62127843434569) (lf 62127843434569)) (lf 958515)) (node (node (lf 10268893331) (lf 981880382318559260) (lf 10268893331) (lf 10268893331)) (node (lf 1116994424628740248) (lf 9150593979034708475980) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 136903762043033) (lf 7305757412386998288406) (lf 136903762043033) (lf 136903762043033)) (lf 8121098337)) (node (node (lf 12819112079) (lf 8043564137036567134252) (lf 12819112079) (lf 12819112079)) (node (lf 4228358177) (lf 1135024762163953750) (lf 4228358177) (lf 4228358177)) (node (lf 2089179) (lf 6936768495413189017636) (lf 2089179) (lf 2089179)) (lf 3522863))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 9371954891426951331886) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 6936696424625011425292) (lf 13758980235) (lf 13758980235)) (lf 1941675)) (node (node (lf 2214731791) (lf 1144030862041055237) (lf 2214731791) (lf 2214731791)) (node (lf 97318457409680) (lf 9150503897146556252218) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 7010456383720266088468) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2040039)) (node (node (lf 10805780631) (lf 981884780365135900) (lf 10805780631) (lf 10805780631)) (node (lf 104466155389082) (lf 8043744299713359953998) (lf 104466155389082) (lf 104466155389082)) (node (lf 104576584816600607743361050) (lf 7010510430214329516058) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195149)) (node (node (lf 123156108083344) (lf 9297996777246626889772) (lf 123156108083344) (lf 123156108083344)) (node (lf 1597507) (lf 1026943867859796064) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 8117414160427787976742) (lf 15101305049) (lf 15101305049)) (lf 3522875))) (node (node (node (lf 1187973) (lf 3408255) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 7896161325630509187124) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 7010591487311040937996) (lf 121509793849485) (lf 121509793849485)) (lf 16980484325)) (node (node (lf 14027071633) (lf 1144037459715145824) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 9150593969139103825978) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 6789194534027151147028) (lf 121510599237781) (lf 121510599237781)) (lf 16711884985)) (node (node (lf 14698111115) (lf 113257214492700) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 9372081009808703979598) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 7674701303260138422298) (lf 68725718605853) (lf 68725718605853)) (lf 3162391)) (node (node (lf 125906229436579) (lf 8265123224305089069100) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 9372081021903331885156) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 7305766433879904206896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3342681) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 9371765740242601426990) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 6124958620587021942796) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 7969849227131725791292) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 8264979114614571089974) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 8117234003248553295886) (lf 114912858300559) (lf 114912858300559)) (lf 1144045712428351662)) (node (node (lf 117108257235091) (lf 783720896249823260) (lf 117108257235091) (lf 117108257235091)) (node (lf 855785096552431766) (lf 9150539935839179931724) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 8117540251321749930004) (lf 1777753) (lf 1777753)) (lf 1040509)) (node (node (lf 51129237020685) (lf 1144037459110920220) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705583) (lf 9372062998708729348180) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135030266232520908) (lf 7969840204539308245024) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 8043735274921919152174) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 7010438364923710062604) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 8560280156475442823248) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 100064484524086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 9371954895824997842998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 7674692289463813898254) (lf 62127843418129) (lf 62127843418129)) (lf 13651140117477859147826)) (node (node (lf 7896026202252887867526) (lf 95665028186140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 9371972922318135263308) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 8560136009401529499670) (lf 136903762026697) (lf 136903762026697)) (lf 3293443)) (node (node (lf 12819062927) (lf 9371729710346070769708) (lf 12819062927) (lf 12819062927)) (node (lf 4228259873) (lf 1008926170815397978) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465285902542) (lf 7010609514903689986084) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3506485))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 1116988373153480750) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 8117288045344570212364) (lf 14698504331) (lf 14698504331)) (lf 130857723052202)) (node (node (lf 3288473613) (lf 1144034160575987717) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9371873833230728282170) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8559982885914686996500) (lf 1744981) (lf 1744981)) (lf 2089175)) (node (node (lf 12416393365) (lf 1116992771199516700) (lf 12416393365) (lf 12416393365)) (node (lf 4094124061) (lf 981897975981359182) (lf 4094124061) (lf 4094124061)) (node (lf 14698504347) (lf 7231916395095520575514) (lf 14698504347) (lf 14698504347)) (lf 3326221)) (node (node (lf 11476967587) (lf 918828889500385324) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1035951067114553440) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 7010591507102250238000) (lf 15101206689) (lf 15101206689)) (lf 3178821))) (node (node (node (lf 1253521) (lf 3539327) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 963869283820683316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 7674692288364302270476) (lf 121510062301325) (lf 121510062301325)) (lf 16980484269)) (node (node (lf 1812111379) (lf 1144039658738401380) (lf 1812111379) (lf 1812111379)) (node (lf 101167217803412) (lf 1035930176393625658) (lf 101167217803412) (lf 101167217803412)) (node (lf 120960776315028) (lf 7674638249566820237332) (lf 120960776315028) (lf 120960776315028)) (lf 1040507)) (node (node (lf 18143888236557) (lf 981901273039798300) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 9150548947436481200212) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555702301) (lf 8560226083593100328986) (lf 53332555702301) (lf 53332555702301)) (lf 3293463)) (node (node (lf 8412490009117514285188) (lf 1008900882047959084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 9372063008604333998182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 8560145030894435418160) (lf 128108474179749) (lf 128108474179749)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 837765195719196718) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 8117206980551277395980) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 7969876248729490063420) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 981880385204600878) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 918834387058524214) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448463) (lf 7010456380421731205134) (lf 14027448463) (lf 14027448463)) (lf 7584161873)) (node (node (lf 954846693886673028) (lf 1144008871808172060) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120639543) (lf 9150548943038434689100) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 6936696430122569564182) (lf 66526963769429) (lf 66526963769429)) (lf 1040497)) (node (node (lf 85837127663781805736280076) (lf 1117019159478976540) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140200551866551) (lf 9371927891819419615318) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843419) (lf 7969849211738563002400) (lf 1843419) (lf 1843419)) (lf 3309863))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 8043744282121173909550) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 6936669403027247153164) (lf 1663051) (lf 1663051)) (lf 909355)) (node (node (lf 81605370723237347941498886) (lf 112159112429644) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 1144014369366868022) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 8117423154432903200782) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8121131061)) (node (node (lf 3825410071) (lf 918833285130780700) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 1144026463994773580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187843240088) (lf 6493974574551758274586) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3547567)) (node (node (lf 1564823) (lf 8264961094718503436332) (lf 1564823) (lf 1564823)) (node (lf 4094042145) (lf 1026940569324912730) (lf 4094042145) (lf 4094042145)) (node (lf 53332555800609) (lf 6936768496512700645414) (lf 53332555800609) (lf 53332555800609)) (lf 3473719))) (node (node (node (lf 335897) (lf 3449251) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 9372080992216517935150) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 6789194529629104635916) (lf 51132727140365) (lf 51132727140365)) (lf 7584194637)) (node (node (lf 9731956877) (lf 123154228707424) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 963872582355566650) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 6936696429023057936404) (lf 48933972254741) (lf 48933972254741)) (lf 1761463)) (node (node (lf 14564139161) (lf 1135009369000722460) (lf 14564139161) (lf 14564139161)) (node (lf 33539064438813) (lf 9150593980134220103758) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817037) (lf 6936804518712649908250) (lf 53332555817037) (lf 53332555817037)) (lf 3260687)) (node (node (lf 55528894308389) (lf 9371873825534146887724) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 1135030259722092640) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 7010609521500759752752) (lf 123709622460577) (lf 123709622460577)) (lf 3342661))) (node (node (node (lf 1646745) (lf 125353251864604) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 1008905280094470196) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 7969849200743446724620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211023)) (node (node (lf 10403094675) (lf 138547391594608) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 1144016568390123578) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 7010591491709087449108) (lf 1761367) (lf 1761367)) (lf 114852565098911132447113276)) (node (node (lf 33537051025429) (lf 1135023662652096540) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198964) (lf 9150566961834990714964) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718556701) (lf 6936768493214165762080) (lf 68725718556701) (lf 68725718556701)) (lf 3375389)) (node (node (lf 56628540153895) (lf 9371972904725949218860) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 1144052852273938544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757741613220) (lf 8560280138883256778800) (lf 129757741613220) (lf 129757741613220)) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 918829989012013102) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 6789068428839538032652) (lf 7047159881) (lf 7047159881)) (node (lf 108807751456828358694338600) (lf 7674728344649111994430) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 80999653353768227677749252) (lf 1144009971790233646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 954863184077553718) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 6936723447322287325198) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 111225344864161882050265136)) (node (node (lf 10256632912558071889926) (lf 918829986595848220) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614280873) (lf 9150566957436944203852) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297584074776) (lf 7010555464011580047382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1024121)) (node (node (lf 12819112091) (lf 139646433361948) (lf 12819112091) (lf 12819112091)) (node (lf 12819292335) (lf 1026938370301657174) (lf 12819292335) (lf 12819292335)) (node (lf 2089185) (lf 8117504229121800667168) (lf 2089185) (lf 2089185)) (lf 3506477))) (node (node (node (lf 1613957) (lf 3506539) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 9371927869829187059758) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 8117261023746805940236) (lf 6107521035) (lf 6107521035)) (lf 614443)) (node (node (lf 13892968591) (lf 1144026463994478599) (lf 13892968591) (lf 13892968591)) (node (lf 97318524526737) (lf 8043699252721969889338) (lf 97318524526737) (lf 97318524526737)) (node (lf 8265082710607389065360) (lf 5903651739295679725588) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7852564565)) (node (node (lf 5972893717) (lf 1135006070465789980) (lf 5972893717) (lf 5972893717)) (node (lf 104466222637226) (lf 8043735292514105196622) (lf 104466222637226) (lf 104466222637226)) (node (lf 1794139) (lf 7674566195271317061658) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 2214830105) (lf 8043618180232095678508) (lf 2214830105) (lf 2214830105)) (node (lf 466993) (lf 1135026961187209306) (lf 466993) (lf 466993)) (node (lf 6510288977) (lf 7010591501604692099110) (lf 6510288977) (lf 6510288977)) (lf 3391803))) (node (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 918833287546896436) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 7674638245168773726220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315693613)) (node (node (lf 10805715085) (lf 1135030260460388448) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 981886980865081402) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632852) (lf 7969714097152671875092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8120901689)) (node (node (lf 10404224881745549475850) (lf 1008918473160097820) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4094009373) (lf 1117005965339525198) (lf 4094009373) (lf 4094009373)) (node (lf 68725718605909) (lf 7674692296060883664922) (lf 68725718605909) (lf 68725718605909)) (lf 3227925)) (node (node (lf 88255274414891845003001860) (lf 9371900847131911159852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9372081019704308629600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 7969840213335401267248) (lf 1876069) (lf 1876069)) (lf 3342663))) (node (node (node (lf 1812045835) (lf 139646903238684) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577741) (lf 9371972909123995729972) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 7969930265536739541004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927727)) (node (node (lf 46731190542357) (lf 139646433361927) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680295) (lf 7896134317226884448332) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 8117414150532183326740) (lf 14564384967) (lf 14564384967)) (lf 16980345020)) (node (node (lf 51131384569883) (lf 1144031961552699420) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341815) (lf 9150593983432754987092) (lf 4228341815) (lf 4228341815)) (node (lf 139103053766869) (lf 8560081971703559094304) (lf 139103053766869) (lf 139103053766869)) (lf 3178785)) (node (node (lf 88859811120682653817520134) (lf 1144008871808729132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 846758100450377748) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208364209916567371814) (lf 7969840217733447778360) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3490133))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 6863008546213539004462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 855785090914435128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 7231979464182001549372) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 1026915281966759980) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 9372062981116543303732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920481182758551566) (lf 5903624714399380570126) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16040911023)) (node (node (lf 83418980840614172431630340) (lf 1144052852273938437) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639127) (lf 7896161338824648720460) (lf 12416639127) (lf 12416639127)) (node (lf 14564384919) (lf 8560172037099036901396) (lf 14564384919) (lf 14564384919)) (lf 8523849849)) (node (node (lf 51129505521677) (lf 123152819290140) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341871) (lf 1117009263874408532) (lf 8523341871) (lf 8523341871)) (node (lf 139103053717709) (lf 8560118000500578123808) (lf 139103053717709) (lf 139103053717709)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 927837188266770478) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 8117234002149041668108) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 8117540274411494113342) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918813498284261508) (lf 1144013269854748677) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 9371927874227233570870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 8117360104038119899150) (lf 62128917192783) (lf 62128917192783)) (lf 811091)) (node (node (lf 118207768879251) (lf 1008901980485435420) (lf 118207768879251) (lf 118207768879251)) (node (lf 9150418326558640242840) (lf 9298167931624653324364) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 123709622493385) (lf 7674692293861860409366) (lf 123709622493385) (lf 123709622493385)) (lf 991345)) (node (node (lf 1319055) (lf 8264925065921484406828) (lf 1319055) (lf 1319055)) (node (lf 4228325425) (lf 1144031961552912470) (lf 4228325425) (lf 4228325425)) (node (lf 1761487) (lf 7010555471708161441828) (lf 1761487) (lf 1761487)) (lf 3375413))) (node (node (node (lf 1171591) (lf 3359091) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 9371972905825460846638) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 7010483400919983849484) (lf 14698537163) (lf 14698537163)) (lf 1958091)) (node (node (lf 3288473615) (lf 1144030862511161428) (lf 3288473615) (lf 3288473615)) (node (lf 97318457376912) (lf 9371864826031473524794) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839167571) (lf 7231817312605183361044) (lf 5839167571) (lf 5839167571)) (lf 2040023)) (node (node (lf 12416393367) (lf 1008906378532012060) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 963883577471844430) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 6789194537325686030362) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244301)) (node (node (lf 2617548835) (lf 9371783753541599313964) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9150612004428334268512) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 7969849215037097885734) (lf 15101305041) (lf 15101305041)) (lf 3350935))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 59926403915789) (lf 8043735278220454035508) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 8117396131735627300876) (lf 121510062301381) (lf 121510062301381)) (lf 15906676941)) (node (node (lf 14027202705) (lf 125353251962980) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 9298167921729048674362) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 6936768486617095995412) (lf 119311307415701) (lf 119311307415701)) (lf 136904835801273)) (node (node (lf 14698373275) (lf 1117005965339246620) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 8043744303011894837332) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 7969849208440028119066) (lf 68725987057749) (lf 68725987057749)) (lf 3211543)) (node (node (lf 99517413531813) (lf 981879284283686956) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1117019159479058534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 7674701315354766327856) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539277)))) (node (node (node (node (lf 548875) (lf 3359067) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 7527109347266800336942) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 6936615359831718608908) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 8117423179721670639676) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476885643) (lf 1144008872278605868) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 837769593765707830) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448519) (lf 6936651389728249266190) (lf 14027448519) (lf 14027448519)) (lf 62129856913489)) (node (node (lf 117110136283283) (lf 837764092583575580) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 9298113888429124780108) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 6936669408524805292054) (lf 53332287348821) (lf 53332287348821)) (lf 8523817073)) (node (node (lf 51131384569877) (lf 125351842578460) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216672815) (lf 9372081013107238862932) (lf 69823216672815) (lf 69823216672815)) (node (lf 1135030266232471756) (lf 8117414157129253093408) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162407))) (node (node (node (lf 106501) (lf 3539303) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 954858786031042606) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 5903651734897633214476) (lf 15638077641) (lf 15638077641)) (lf 892971)) (node (node (lf 1171471) (lf 1116992772072472630) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1026920778115612726) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 7969840194643703595022) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389599349)) (node (node (lf 1253401) (lf 1116988373152940060) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 9371981929517390020684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762026649) (lf 7969849206241004863510) (lf 136903762026649) (lf 136903762026649)) (lf 3416479)) (node (node (lf 1269903) (lf 8043591158634331406380) (lf 1269903) (lf 1269903)) (node (lf 516145) (lf 9150593986731289870426) (lf 516145) (lf 516145)) (node (lf 1843297) (lf 7674692301558441803812) (lf 1843297) (lf 1843297)) (lf 3522869))) (node (node (node (lf 204817) (lf 3506547) (lf 204817) (lf 204817)) (node (lf 12550791339) (lf 1135002771931398190) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 8560009903114404757516) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 5435957261) (lf 1144034161046044762) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 8265096210403906191418) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 6051252713483388846100) (lf 48933972369429) (lf 48933972369429)) (lf 2089143)) (node (node (lf 14563877013) (lf 1144014369366392860) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 9150566958536455831630) (lf 8389107771) (lf 8389107771)) (node (lf 120960977551514) (lf 7674638252865355120666) (lf 120960977551514) (lf 120960977551514)) (lf 3162383)) (node (node (lf 93469629776035) (lf 9371864818334892130348) (lf 93469629776035) (lf 93469629776035)) (node (lf 111063963566275) (lf 9150621011627589025888) (lf 111063963566275) (lf 111063963566275)) (node (lf 123709890961617) (lf 7231952435987167510576) (lf 123709890961617) (lf 123709890961617)) (lf 3195205))) (node (node (node (lf 1384593) (lf 95666437472284) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 9371909858729212428340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 7969840193544191967244) (lf 130306155323533) (lf 130306155323533)) (lf 15906480301)) (node (node (lf 1812127763) (lf 126452763590758) (lf 1812127763) (lf 1812127763)) (node (lf 103366241058964) (lf 9371981919621785370682) (lf 103366241058964) (lf 103366241058964)) (node (lf 118761551593620) (lf 8117360107336654782484) (lf 118761551593620) (lf 118761551593620)) (lf 1007707)) (node (node (lf 33537319477275) (lf 1008922871206674460) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021037) (lf 9371909876321398472788) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057693) (lf 8117540254620284813338) (lf 68725987057693) (lf 68725987057693)) (lf 3326231)) (node (node (lf 8412526037914533249156) (lf 9150593961442522431532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167501956) (lf 9372081023002843512934) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129757943210180) (lf 8117450194722365145136) (lf 129757943210180) (lf 129757943210180)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 9371783754641110941742) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 5682263784414951669772) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 7969930291925018607676) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957921293) (lf 95666438012974) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 9371864823832450269238) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 8117261024846317568014) (lf 131405666967695) (lf 131405666967695)) (lf 7584161841)) (node (node (lf 954862087049461892) (lf 810743593928343580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639541) (lf 9371909871923351961676) (lf 8120639541) (lf 8120639541)) (node (lf 103971162662587912732344344) (lf 6936714444521079078934) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1040481)) (node (node (lf 85837127663780156267462668) (lf 1144040757645852700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325103) (lf 1008923971792142422) (lf 12819325103) (lf 12819325103)) (node (lf 1843415) (lf 8117423164328507850784) (lf 1843415) (lf 1843415)) (lf 3375405))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 9150548926545760272430) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 7010456379322219577356) (lf 5302231115) (lf 5302231115)) (lf 811083)) (node (node (lf 9961593105863934074886) (lf 1117004866700378188) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695672361) (lf 9372062982216054931510) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 5903633724897170210836) (lf 114912858316945) (lf 114912858316945)) (lf 8389566565)) (node (node (lf 5972893719) (lf 954862082686615580) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 9372062994310682837068) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150562459341049888920) (lf 6789122479731647971354) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3383707)) (node (node (lf 1564815) (lf 819749697698054188) (lf 1564815) (lf 1564815)) (node (lf 499761) (lf 9371972930014716657754) (lf 499761) (lf 499761)) (node (lf 6510321745) (lf 7010555472807673069606) (lf 6510321745) (lf 6510321745)) (lf 3522871))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 8264961099116549947444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 6936768482219049484300) (lf 51132458639373) (lf 51132458639373)) (lf 7584194605)) (node (node (lf 10805715087) (lf 123154362925152) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 9150548933142830039098) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610133) (lf 7010483405318030360596) (lf 64327403610133) (lf 64327403610133)) (lf 2039929)) (node (node (lf 1269787) (lf 1144016568389681180) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 9371954909019137376334) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 7010591495007622332442) (lf 68725987057755) (lf 68725987057755)) (lf 3326223)) (node (node (lf 55528894341157) (lf 7896161321232462676012) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1144037459111051360) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 7231970450385677025328) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162439))) (node (node (node (lf 1646761) (lf 8926396444) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 9150593965840568942644) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 8117423153333391573004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584210991)) (node (node (lf 10403111059) (lf 138547525812336) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 9372062984415078187066) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 7674674278363839266836) (lf 48934106488855) (lf 48934106488855)) (lf 139104127525053)) (node (node (lf 51129237069845) (lf 1144030862041055260) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198956) (lf 9298140914424935563348) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725718491165) (lf 7010555469509138186272) (lf 68725718491165) (lf 68725718491165)) (lf 3440925)) (node (node (lf 56628540203047) (lf 9371981911925203976236) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 9372081032898448162936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7010609525898806263864) (lf 1892455) (lf 1892455)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 9371864819434403758126) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 6936642381429482881036) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 8117450202418946539582) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000833945388945089052676) (lf 819754097153851444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 9371900852629469298742) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 8117315068041846112270) (lf 53331750412365) (lf 53331750412365)) (lf 1007733)) (node (node (lf 10256777027746147745798) (lf 927837185984806940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614280857) (lf 9298140910026889052236) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297449857048) (lf 6936804516513626652694) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 8389533793)) (node (node (lf 1319067) (lf 1144050653250650140) (lf 1319067) (lf 1319067)) (node (lf 1144019321196298414) (lf 9371972927815693402198) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 14698602703) (lf 8560226086891635212320) (lf 14698602703) (lf 14698602703)) (lf 3522861))) (node (node (node (lf 122887) (lf 3539307) (lf 122887) (lf 122887)) (node (lf 3020251147) (lf 1008901981559586862) (lf 3020251147) (lf 3020251147)) (node (lf 13893214411) (lf 8559982881516640485388) (lf 13893214411) (lf 13893214411)) (lf 109412288176133264657432618)) (node (node (lf 7600842263877932630150) (lf 1008922873689800788) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 8265060181606887161914) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 941365585509941392) (lf 6493947549655459119124) (lf 941365585509941392) (lf 941365585509941392)) (lf 7852564533)) (node (node (lf 3825475609) (lf 1144013269854748700) (lf 3825475609) (lf 3825475609)) (node (lf 104466222637210) (lf 8412670173988967317582) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765696388745191374922) (lf 7969714100451206758426) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260681)) (node (node (lf 53328528777233) (lf 8264979109117012951084) (lf 53328528777233) (lf 53328528777233)) (node (lf 466977) (lf 1144034160576168026) (lf 466977) (lf 466977)) (node (lf 53332287299617) (lf 7010609516003201613862) (lf 53332287299617) (lf 53332287299617)) (lf 3440955))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 9371864822732938641460) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 8117360102938608271372) (lf 114912724082885) (lf 114912724082885)) (lf 8389501005)) (node (node (lf 11879456909) (lf 1144037459110920197) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 9371927876426256826426) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 8117288049742616723476) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 66527500640313)) (node (node (lf 10404368996933625331722) (lf 112157702848540) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8389107757) (lf 1135020364117442638) (lf 8389107757) (lf 8389107757)) (node (lf 51133398294557) (lf 7969840201240773361690) (lf 51133398294557) (lf 51133398294557)) (lf 3277077)) (node (node (lf 88255274414894044227608580) (lf 8043744281021662281772) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681115943860034904068) (lf 1117018059967430756) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930430971941) (lf 8117414165925346115632) (lf 59930430971941) (lf 59930430971941)) (lf 3375437))) (node (node (node (lf 2885787659) (lf 139646432673799) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 9371981916323250487348) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 8117504218126684389388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119)) (node (node (lf 46732801155093) (lf 139647037456496) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 8043708269816829296716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777879) (lf 7305766418486741418004) (lf 1777879) (lf 1777879)) (lf 139104060407996)) (node (node (lf 18143888187405) (lf 1008926169741606940) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341807) (lf 9298167936022699835476) (lf 4228341807) (lf 4228341807)) (node (lf 139103053766861) (lf 6936804522011184791584) (lf 139103053766861) (lf 139103053766861)) (lf 3211553)) (node (node (lf 88859811120685952419553286) (lf 9372062976718496792620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 828759095103651888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208364209366475784230) (lf 8117414170323392626744) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3539285))))) (node (node (node (node (node (lf 548871) (lf 3227993) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 8264961095818015064110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 972891875365814352) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 7305766440476973973564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 94566926385196) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 9372080995515052818484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920480632667160590) (lf 6124985643284297842702) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 17114718383)) (node (node (lf 83418980840616371656237060) (lf 1144052852743716988) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819292327) (lf 8043735291414593568844) (lf 12819292327) (lf 12819292327)) (node (lf 1761479) (lf 8117504222524730900500) (lf 1761479) (lf 1761479)) (lf 8523849841)) (node (node (lf 51131384602653) (lf 1117015860944044060) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576148527) (lf 1135023662652325972) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008927827197329612) (lf 7010609512704666730528) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 9371873826633658515502) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 8559955859918876213260) (lf 14564270277) (lf 14564270277)) (node (lf 1117020816129196200) (lf 8560280146579838173246) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7527046280383705464964) (lf 1144013270325116980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 1008906379606097974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 6936804512115580141582) (lf 62127843434513) (lf 62127843434513)) (lf 811059)) (node (node (lf 12282159251) (lf 1026916379263352860) (lf 12282159251) (lf 12282159251)) (node (lf 1116994424628641944) (lf 9371954907919625748556) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136904298930389) (lf 7969840199041750106134) (lf 136904298930389) (lf 136904298930389)) (lf 991329)) (node (node (lf 1564833) (lf 783720900679024684) (lf 1564833) (lf 1564833)) (node (lf 4228325409) (lf 9372062999808240975958) (lf 4228325409) (lf 4228325409)) (node (lf 2089175) (lf 8117360116132747804708) (lf 2089175) (lf 2089175)) (lf 3424565))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 1035923579323858990) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 7674566187574735667212) (lf 13893197963) (lf 13893197963)) (lf 1958059)) (node (node (lf 5435957263) (lf 119855693824090) (lf 5435957263) (lf 5435957263)) (node (lf 97318323159184) (lf 8265069188806141919290) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107603027) (lf 7674539170375017906196) (lf 6107603027) (lf 6107603027)) (lf 2039991)) (node (node (lf 14563877015) (lf 1035927976698888220) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 9150548944137946316878) (lf 4094124085) (lf 4094124085)) (node (lf 14832853195) (lf 6936768489915630878746) (lf 14832853195) (lf 14832853195)) (lf 3260685)) (node (node (lf 2885984291) (lf 8043699245025388494892) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 9298185957018279116896) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 8117423167627042734118) (lf 15101272273) (lf 15101272273)) (lf 3408193))) (node (node (node (lf 1384581) (lf 3473791) (lf 1384581) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 954862084565925940) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 7010609501709550452748) (lf 130306155323589) (lf 130306155323589)) (lf 15906676909)) (node (node (lf 1204243) (lf 1117018060839911524) (lf 1204243) (lf 1204243)) (node (lf 103366442524836) (lf 9371954898024021098554) (lf 103366442524836) (lf 103366442524836)) (node (lf 121510330671253) (lf 7010555462912068419604) (lf 121510330671253) (lf 121510330671253)) (lf 136904768684216)) (node (node (lf 981886983751221386) (lf 1144027563506122780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570745373) (lf 8412679184486756958292) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767837) (lf 8117423161029972967450) (lf 53332555767837) (lf 53332555767837)) (lf 3227927)) (node (node (lf 125906229502117) (lf 9371927868729675431980) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1135033558256975974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 7969849220534656024624) (lf 130307766132933) (lf 130307766132933)) (lf 3359055)))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 8043618181331607306286) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 7010402336126691033100) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 8560145037491505184828) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624369291) (lf 918829990421299246) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 9371783759039157452854) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 5903651735997144842254) (lf 114912858267791) (lf 114912858267791)) (lf 62129856716849)) (node (node (lf 117110136316053) (lf 94565516541980) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 9371900864724097204300) (lf 3825655861) (lf 3825655861)) (node (lf 66526426882133) (lf 7010456384819777716246) (lf 66526426882133) (lf 66526426882133)) (lf 1040505)) (node (node (lf 51131384569869) (lf 1144039658134208540) (lf 51131384569869) (lf 51131384569869)) (node (lf 105015911309487) (lf 981902374027870294) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101288655) (lf 7305766425083811184672) (lf 15101288655) (lf 15101288655)) (lf 3227943))) (node (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 9150539919346505515054) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 6493947545257412608012) (lf 15638143177) (lf 15638143177)) (lf 909411)) (node (node (lf 9961448974183116652550) (lf 102263507779642) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719405) (lf 1116992771199991862) (lf 3288719405) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 8117414147233648443406) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121131109)) (node (node (lf 1677910037) (lf 1135002771930857500) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 1117004865827897420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843240136) (lf 8117423158830949711894) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3449251)) (node (node (lf 1564827) (lf 810742498443296812) (lf 1564827) (lf 1564827)) (node (lf 516129) (lf 9298167939321234718810) (lf 516129) (lf 516129)) (node (lf 53332555800657) (lf 7674701308757696561188) (lf 53332555800657) (lf 53332555800657)) (lf 3408183))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 1144009971320356910) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 7674584201973245181964) (lf 51132727140421) (lf 51132727140421)) (lf 7584194661)) (node (node (lf 5436088337) (lf 1026943869269082208) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 954865383100809274) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 6493974571253223391252) (lf 51133264076869) (lf 51133264076869)) (lf 1892567)) (node (node (lf 12416458905) (lf 102262098051100) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 9371927887421373104206) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 1351717) (lf 8265069181109560524844) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9371981940512506298464) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 8117396151526836600880) (lf 123709890961569) (lf 123709890961569)) (lf 3227973))) (node (node (node (lf 1646737) (lf 95666571690012) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 981883682330198068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 8117414146134136815628) (lf 121509793800333) (lf 121509793800333)) (lf 7584211047)) (node (node (lf 3422773267) (lf 136348368306288) (lf 3422773267) (lf 3422773267)) (node (lf 846777897163456660) (lf 1116994970223247418) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960574849172) (lf 8560081965106489327636) (lf 120960574849172) (lf 120960574849172)) (lf 1007675)) (node (node (lf 51129505521691) (lf 116555749425180) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905971885) (lf 8412697198885266473044) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718556749) (lf 6789140497428692369440) (lf 68725718556749) (lf 68725718556749)) (lf 3162395)) (node (node (lf 8412526040113757855876) (lf 9371954890327439704108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47834057990211) (lf 1135043453861691504) (lf 47834057990211) (lf 47834057990211)) (node (lf 129757943210148) (lf 8560172052492199690288) (lf 129757943210148) (lf 129757943210148)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 7600977388355065577518) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 5903624713299868942348) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 8117504244514963456060) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42333143965709) (lf 1116988374025961518) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 927841586313281590) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 7010483402019495477262) (lf 13893165199) (lf 13893165199)) (lf 62129454063665)) (node (node (lf 954862087250813060) (lf 819750793317302300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94300641405253634983526424) (lf 8265123241897275113548) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297584173080) (lf 6936723451720333836310) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 8389599345)) (node (node (lf 85837127663781805736230924) (lf 136347495825436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140200551866543) (lf 9150593984532266614870) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603727) (lf 7674728328156437577760) (lf 17114603727) (lf 17114603727)) (lf 3440941))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 9371909855430677545006) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 7674539165976971395084) (lf 6107537483) (lf 6107537483)) (lf 811051)) (node (node (lf 9961593105863866925062) (lf 1144026463994478597) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7583703085) (lf 9372080996614564446262) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573265) (lf 6789077440436839301140) (lf 123709085573265) (lf 123709085573265)) (lf 8389566549)) (node (node (lf 2214797333) (lf 1008905279020367900) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 9372081008709192351820) (lf 105016045559963) (lf 105016045559963)) (node (lf 9150593986187843141784) (lf 6936696432321592819738) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3178761)) (node (node (lf 855771900466610318) (lf 9371765739143089799212) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 499745) (lf 9371981937213971415130) (lf 499745) (lf 499745)) (node (lf 53332555735073) (lf 8117360117232259432486) (lf 53332555735073) (lf 53332555735073)) (lf 3309881))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 819754095744565300) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 7010555458514021908492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389501029)) (node (node (lf 11879456911) (lf 1117015861816655968) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 9371909862027747311674) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 7305631310497920057364) (lf 51132995510293) (lf 51132995510293)) (lf 8121032793)) (node (node (lf 32437539397651) (lf 954875276826345500) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094074925) (lf 1026933972255146062) (lf 4094074925) (lf 4094074925)) (node (lf 53332555816989) (lf 8117396139432208695322) (lf 53332555816989) (lf 53332555816989)) (lf 3178773)) (node (node (lf 88253503491431971867082756) (lf 8043735273822407524396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 9298276029010826690656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 7305757426680649449520) (lf 827491) (lf 827491)) (lf 3227975))) (node (node (node (lf 7379454317793767374980) (lf 9060614172) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 9371954894725486215220) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 8560145011103226118156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735143)) (node (node (lf 84672462880915) (lf 139646433361925) (lf 84672462880915) (lf 84672462880915)) (node (lf 34638441930775) (lf 9372080998813587701818) (lf 34638441930775) (lf 34638441930775)) (node (lf 1540279456911474758) (lf 7010609506107596963860) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 16980476124)) (node (node (lf 33537051025421) (lf 117655261069340) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150149804) (lf 9371927890719907987540) (lf 138551150149804) (lf 138551150149804)) (node (lf 139103322218715) (lf 7674638256163890004000) (lf 139103322218715) (lf 139103322218715)) (lf 3490077)) (node (node (lf 88858040197222780681601030) (lf 1116987273641852972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 720652912837263372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 7231970454783723536440) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 7822347324439237607470) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 7010429357724455305228) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 7969930293024530235454) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 1008905281503756340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 963870383332311094) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 6936768483318561112078) (lf 62127843434573) (lf 62127843434573)) (lf 958563)) (node (node (lf 84023517546404981246148614) (lf 954858784151683100) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 833265998702641304) (lf 9371927886321861476428) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622509781) (lf 7010609507207108591638) (lf 123709622509781) (lf 123709622509781)) (lf 1024113)) (node (node (lf 10805764239) (lf 1144052852273938460) (lf 10805764239) (lf 10805764239)) (node (lf 4228358201) (lf 9371981935014948159574) (lf 4228358201) (lf 4228358201)) (node (lf 1794263) (lf 8117540257918819696672) (lf 1794263) (lf 1794263)) (lf 3408175))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 9150593962542034059310) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 6493974566855176880140) (lf 13758980291) (lf 13758980291)) (lf 1958125)) (node (node (lf 1187857) (lf 116557158940756) (lf 1187857) (lf 1187857)) (node (lf 97318457409704) (lf 8412634134196832010298) (lf 97318457409704) (lf 97318457409704)) (node (lf 1008921229322190992) (lf 6789095454835348815892) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7852433461)) (node (node (lf 5973155865) (lf 927841584031383580) (lf 5973155865) (lf 5973155865)) (node (lf 855787295844155546) (lf 954876378217087054) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696388745191374874) (lf 8117288053041151606810) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3293449)) (node (node (lf 6509830173) (lf 837764096207568940) (lf 6509830173) (lf 6509830173)) (node (lf 401441) (lf 9372063002007264231514) (lf 401441) (lf 401441)) (node (lf 6510288929) (lf 7674692302657953431590) (lf 6510288929) (lf 6510288929)) (lf 3473723))) (node (node (node (lf 1384583) (lf 3359103) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 927840486801653812) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8560081960708442816524) (lf 114912724082829) (lf 114912724082829)) (lf 8389500973)) (node (node (lf 14026940557) (lf 1144037459580928096) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 8486511182484352008250) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 8560009907512451268628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712016089)) (node (node (lf 12550627475) (lf 1135019264605519900) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 1144027563506401358) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605901) (lf 8117414153830718210074) (lf 68725718605901) (lf 68725718605901)) (lf 3293461)) (node (node (lf 99517413499043) (lf 963864885774172204) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1135032458745348196) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 8560136023695180660784) (lf 57731139018789) (lf 57731139018789)) (lf 3440973))) (node (node (node (lf 5033271307) (lf 139647037456412) (lf 5033271307) (lf 5033271307)) (node (lf 6936768500368374268044) (lf 1116991671688364084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 8560226075896518934540) (lf 1695823) (lf 1695823)) (lf 8523735087)) (node (node (lf 46732801187861) (lf 1135043454465704056) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579666835947558) (lf 927853680941187148) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14564384919) (lf 7674701299961603538964) (lf 14564384919) (lf 14564384919)) (lf 2089087)) (node (node (lf 33537319477269) (lf 119854284357660) (lf 33537319477269) (lf 33537319477269)) (node (lf 8523341883) (lf 9371954912317672259668) (lf 8523341883) (lf 8523341883)) (node (lf 123709890928845) (lf 7010591498306157215776) (lf 123709890928845) (lf 123709890928845)) (lf 3244321)) (node (node (lf 100617059360931) (lf 9372080991117006307372) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486430125394151096454) (lf 846773493613166640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 7674701319752812838968) (lf 131407277777095) (lf 131407277777095)) (lf 3424599))))) (node (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 8486322024707362447494) (lf 819750797209681966) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4899528773) (lf 5903597691702104670220) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 7674701321951836094524) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 1116987274514333740) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 7822257256844736544822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 7010429358823966933006) (lf 14027448523) (lf 14027448523)) (lf 16040714415)) (node (node (lf 99516071190675) (lf 1144052852877934716) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282290327) (lf 954875278705459276) (lf 12282290327) (lf 12282290327)) (node (lf 14430036119) (lf 8560226080294565445652) (lf 14430036119) (lf 14430036119)) (lf 8523849825)) (node (node (lf 33537050976269) (lf 1135030259721961500) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 1144030862041284692) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232520916) (lf 7674692299359418548256) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 7896161322331974303790) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 6936651388628737638412) (lf 15638012101) (lf 15638012101)) (node (lf 1117020815994978472) (lf 8117540284307098763344) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 918828891447050372) (lf 1144013269854748679) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 9150593966940080570422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 7010609502809062080526) (lf 62128917192781) (lf 62128917192781)) (lf 679987)) (node (node (lf 118209782145171) (lf 1035923578652311580) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116994424494424216) (lf 1026932872743518284) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622493337) (lf 8117414151631694954518) (lf 123709622493337) (lf 123709622493337)) (lf 925793)) (node (node (lf 1269911) (lf 9297942734051098345516) (lf 1269911) (lf 1269911)) (node (lf 516153) (lf 9372081014206750490710) (lf 516153) (lf 516153)) (node (lf 2089167) (lf 6936804524210208047140) (lf 2089167) (lf 2089167)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 9371981913024715604014) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 7969714092754625363980) (lf 14698504387) (lf 14698504387)) (lf 1663147)) (node (node (lf 2214731789) (lf 1117012563281772634) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 927843785336537146) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 8117261028144852451348) (lf 6107619411) (lf 6107619411)) (lf 2089191)) (node (node (lf 10805780629) (lf 100063074762780) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 9371909873022863589454) (lf 4094124077) (lf 4094124077)) (node (lf 14832853147) (lf 7010555466210603302938) (lf 14832853147) (lf 14832853147)) (lf 3293453)) (node (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 9371972933313251541088) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 6936804530807277813808) (lf 15101272225) (lf 15101272225)) (lf 3547567))) (node (node (node (lf 1646725) (lf 3506559) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 9371900851529957670964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 7231970430594467725324) (lf 114912724033677) (lf 114912724033677)) (lf 16980484301)) (node (node (lf 1543675923) (lf 1144039658604183652) (lf 1543675923) (lf 1543675923)) (node (lf 103366442524820) (lf 9371972912422530613306) (lf 103366442524820) (lf 103366442524820)) (node (lf 120960776315076) (lf 7231916391796985692180) (lf 120960776315076) (lf 120960776315076)) (lf 1024123)) (node (node (lf 18143888236565) (lf 963886874261880860) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399665325) (lf 963886876006727764) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057741) (lf 7969930273233320935450) (lf 68725987057741) (lf 68725987057741)) (lf 3277079)) (node (node (lf 6641602578041397330052) (lf 8412724198492798189612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 1144040757645934694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 8117423173124600873008) (lf 130307766132901) (lf 130307766132901)) (lf 3408207)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 8264979110216524578862) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 7674485122781442850828) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 7674728343549600366652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 954858787440328750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 8265060179407863906358) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040730831) (lf 6125012664882062114830) (lf 16040730831) (lf 16040730831)) (lf 62129722695761)) (node (node (lf 810731505810817156) (lf 1135001672419213340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 963882477960216652) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 6789122477532624715798) (lf 66526963769431) (lf 66526963769431)) (lf 8523751521)) (node (node (lf 85837127663781805736280084) (lf 126451354222620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 9150566962934502342742) (lf 12819325111) (lf 12819325111)) (node (lf 17114603739) (lf 7674701306558673305632) (lf 17114603739) (lf 17114603739)) (lf 3260711))) (node (node (node (lf 303109) (lf 3342697) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 9371900848231422787630) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 6789095450437302304780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 909387)) (node (node (lf 9961593089371192508422) (lf 1144016568860000314) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 1135007169977909302) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 7969849201842958352398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8121131093)) (node (node (lf 2214797335) (lf 1144009971319816220) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 1135019264605814860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8265118743802991411352) (lf 6051252716781923729434) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3514795)) (node (node (lf 1237135) (lf 9371756731943835041836) (lf 1237135) (lf 1237135)) (node (lf 4094107697) (lf 9371954915616207143002) (lf 4094107697) (lf 4094107697)) (node (lf 6510321753) (lf 8117423166527531106340) (lf 6510321753) (lf 6510321753)) (lf 3424567))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 9372062977818008420398) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 7010510422517748121612) (lf 44535388872717) (lf 44535388872717)) (lf 8389533805)) (node (node (lf 5436219409) (lf 1026943869403299936) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 9371900854828492554298) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076821) (lf 6789122476433113088020) (lf 51133264076821) (lf 51133264076821)) (lf 1892535)) (node (node (lf 14563942553) (lf 1116994970222805020) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504349) (lf 1008919573745631310) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 8560081968405024210970) (lf 53332555817045) (lf 53332555817045)) (lf 3244303)) (node (node (lf 29140078370853) (lf 927836088755142700) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128323) (lf 1117015860944175200) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890896033) (lf 8560118009296671146032) (lf 123709890896033) (lf 123709890896033)) (lf 3260741))) (node (node (node (lf 1384601) (lf 123151744991237) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 9371927873127721943092) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 7674701295563557027852) (lf 130306960629901) (lf 130306960629901)) (lf 8523751535)) (node (node (lf 10134659219) (lf 136348502524016) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1135009369001164858) (lf 1499191) (lf 1499191)) (node (lf 990910679573102740) (lf 6936804515414115024916) (lf 990910679573102740) (lf 990910679573102740)) (lf 2072701)) (node (node (lf 15944730714125) (lf 1117009263874179100) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 981901274516242516) (lf 103916332548268) (lf 103916332548268)) (node (lf 51132995575837) (lf 6789194540624220913696) (lf 51132995575837) (lf 51132995575837)) (lf 3244315)) (node (node (lf 1368103) (lf 1026915280557473836) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1144050653250650224) (lf 56630687948871) (lf 56630687948871)) (node (lf 127558718357668) (lf 8117504237917893689392) (lf 127558718357668) (lf 127558718357668)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 8043699246124900122670) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 6493920523659648335884) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 8560226102284798001212) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217805837) (lf 1144009971319816197) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 9371873831031705026614) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 7674566188674247294990) (lf 131405532684431) (lf 131405532684431)) (lf 7583965233)) (node (node (lf 1237015) (lf 837765192095219740) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 981896876469731404) (lf 136901614297269) (lf 136901614297269)) (node (lf 103972048106303450790821912) (lf 6936768487716607623190) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 8389599329)) (node (node (lf 10805797007) (lf 138546787516444) (lf 10805797007) (lf 10805797007)) (node (lf 17114325179) (lf 9371954913417183887446) (lf 17114325179) (lf 17114325179)) (node (lf 1843407) (lf 7969930276531855818784) (lf 1843407) (lf 1843407)) (lf 3457325))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 3020251171) (lf 981880383795314734) (lf 3020251171) (lf 3020251171)) (node (lf 6107553867) (lf 7969687071156861091852) (lf 6107553867) (lf 6107553867)) (lf 1007659)) (node (node (lf 113811198697611) (lf 1144026464464650316) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524526761) (lf 7600977394952135344186) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008921229322191048) (lf 6936651393026784149524) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389566517)) (node (node (lf 3825410069) (lf 98963563118620) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 7896161339924160348238) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187708924056) (lf 7010483408616565243930) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3211529)) (node (node (lf 1318945) (lf 7527109346167288709164) (lf 1318945) (lf 1318945)) (node (lf 3825606689) (lf 1117012562409291866) (lf 3825606689) (lf 3825606689)) (node (lf 6510321697) (lf 6936804525309719674918) (lf 6510321697) (lf 6510321697)) (lf 3359035))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 9371765743541136310324) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 7231916387398939181068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315693645)) (node (node (lf 14026940559) (lf 1117015861950873696) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 8412697184591615311930) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 7674566191972782178324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121032761)) (node (node (lf 50031738724379) (lf 981896874993221660) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 9371972923417646891086) (lf 4094074909) (lf 4094074909)) (node (lf 51133398294605) (lf 7010609509406131847194) (lf 51133398294605) (lf 51133398294605)) (lf 3195157)) (node (node (lf 88255274378863047984037892) (lf 954857686519414828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 9372063005305799114848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 7674692308155511570480) (lf 843875) (lf 843875)) (lf 3260743))) (node (node (node (lf 1006739467) (lf 136348368306204) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 1026919678603984948) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 8117450174931155845132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449927759)) (node (node (lf 1220629) (lf 139646903238768) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7822347340931912024140) (lf 31339772698647) (lf 31339772698647)) (node (lf 1540278906820018198) (lf 7674692292762348781588) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16980476092)) (node (node (lf 51129237069837) (lf 1117010363385823260) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 1008922872280514644) (lf 1564735) (lf 1564735)) (node (lf 121510733455565) (lf 8117360113933724549152) (lf 121510733455565) (lf 121510733455565)) (lf 3522845)) (node (node (lf 88859811084653856798556166) (lf 1135001672419770412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 792714904921833492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208364209916567371846) (lf 7674692312553558081592) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 7896134300734210031662) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 7231790286609372577804) (lf 14564270279) (lf 14564270279)) (node (lf 136904835916005) (lf 8117504245614475083838) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136398098436) (lf 98964972896308) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7010555477762724118670) (lf 9371909859828724056118) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523155985) (lf 7010555459613533536270) (lf 44535523155985) (lf 44535523155985)) (lf 958547)) (node (node (lf 10256777044238889312262) (lf 963865983540641820) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1116994424628740264) (lf 1008918474234003532) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 123709622509721) (lf 7231970436092025864214) (lf 123709622509721) (lf 123709622509721)) (lf 1024097)) (node (node (lf 1319063) (lf 7527055302971760164908) (lf 1319063) (lf 1319063)) (node (lf 4228358193) (lf 1117010363386036310) (lf 4228358193) (lf 4228358193)) (node (lf 1794255) (lf 6789194542823244169252) (lf 1794255) (lf 1794255)) (lf 3457327))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 9298167915131978907694) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 6789122472035066576908) (lf 14698520779) (lf 14698520779)) (lf 1941707)) (node (node (lf 1140973581) (lf 1117009264746889300) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 918836586081779770) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008921229322158224) (lf 6936669407425293664276) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2089209)) (node (node (lf 10268893333) (lf 963870381587218460) (lf 10268893333) (lf 10268893333)) (node (lf 103366643761306) (lf 9371900865823608832078) (lf 103366643761306) (lf 103366643761306)) (node (lf 12765696388745191309338) (lf 8560009910810986151962) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326217)) (node (node (lf 10625756950164750401552) (lf 9150422824656682041388) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11806195463340117327904) (lf 9372081016405773746266) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 6510223393) (lf 7969840207837843128358) (lf 6510223393) (lf 6510223393)) (lf 3506491))) (node (node (node (lf 1646727) (lf 3383707) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 9371873829932193398836) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 6936804511016068513804) (lf 112713566560397) (lf 112713566560397)) (lf 7315497005)) (node (node (lf 11879587985) (lf 1144037459110920199) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 1008908578629353530) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237829) (lf 7010510426915794632724) (lf 121510599237829) (lf 121510599237829)) (lf 16712016057)) (node (node (lf 12550627467) (lf 1144026463994478620) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 9372062995410194464846) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 7231979445490303877146) (lf 51133398229021) (lf 51133398229021)) (lf 3326229)) (node (node (lf 125905692565667) (lf 9371909854331165917228) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1144039658134306916) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 7231979457584931782704) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357))) (node (node (node (lf 1812062219) (lf 783720902088310828) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 1135006070466281524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 8117540246923703418892) (lf 44535523106831) (lf 44535523106831)) (lf 7449731119)) (node (node (lf 83417800140907063963435012) (lf 1144050653250650117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 9150512914241415659596) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384967) (lf 7969849205141493235732) (lf 14564384967) (lf 14564384967)) (lf 1720444884832075838)) (node (node (lf 51129505521685) (lf 1135026961187029020) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228309039) (lf 9371972926716181774420) (lf 4228309039) (lf 4228309039)) (node (lf 139103322218709) (lf 7231952427191074488352) (lf 139103322218709) (lf 139103322218709)) (lf 3277089)) (node (node (lf 127005338427555) (lf 8043591159733843034158) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 846773495223779376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 7969849224932702535736) (lf 131407277777063) (lf 131407277777063)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p25287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fd23e1c7c30fa120b63e1882e90131f0c40447f18f861fc23ecc7c30fb1205e40b882c8f23205c3c84789902e1e223e5c8550f951e2e429878a8d532134354483b90961aa241cc8490d5120d642186a88c7720ec31d473f907218ea39ec8350c75015e39f80568e6f1cf402b47358e6e015a394c73500ad0046394801090b30f4c32b86b908b2024414281cd0bc520361c4867d0dd2055c11e8e428f831f043e388690dfd1bc64308859101a150a195c6ed06550cce3768332865b1bb419643318dda0cc2373c6e70de11bfe37486fe8a7f1bac29f45438dd6150a29dc6eb0a7514f6375853c8a831bac2a045e18baa17822f1c5d50bc5394632f8e509cf3087c73c4e77808e39ea024c0491ced3a861238ea09d2b1a1c74a4e63806a398a732c0351cc909ee06e827a8403011c1004203808e080a102c04704090ffe02483fe8807012420143fd80920ff21fdc04907f510060248400840f011c10341e9806e07a271ec57b1c79029e01980a6814700cc0514113806a044a088c0350221043e01a810e8177010c05d4129808a04a2052c033014902a601980a8822b00d408a41e7806e079a0f6c03703d907ae01b81ea87cb00e41f243e380720f8a1f4c03907d10f9e01c83e687d700e41f54ef9881212ba77bc05701fe1d5c39b49a79dee0ac415a89a69def292c15689f69deb3bd46c385b91b113bd62df85bd1c253bce6d88dc705ee345a6bdcef31af60ee46b84ef387760ef46e34ef18cb2074c1334eef98e634040bd8d9296e7053c0e04b0b96e62574585855b16353bb60b3817b187133560a8831c9907335c641847f19a936366218cd30312364a67dcc8719fa11fc67d4c959b1a325423f8d8e9dd7066c2e94c8d991a301c0b78c8296e73bac2b7855f16e53bae4b8855712fd3b9e01a80391dcd3ba63d3879790821e5a773c52509dd3b9601a803705d53b8e6988ccd02de30f26dcc1f31b713a1e11e8e869c6308f47184ee1898e14f2706cee11c191fae42087ea9dc317747014edf9dba31040b78d349dbb059c0bd8c309db70b2416a4ed98b9e070240fc81f10821e9a76bc239068e3a1a76ac6e90cea1bfa769c2c7061a0bf2768c79f0f79207640e86a89d93015c764809e9d9f018403282ba904f209c42887e89d73210440f474b8076214c3a580ae8e73213c39c80568f031fc40df87c30f0112be2578eb900ad1d8642987609d9b20a4408484590b221143544ec3837e3b0c3b24ecb90061d5e42a87569d933b0439b4e7181ce046a3a0ce710e811ebe42887ae9d8f1aec423c851108e1aa2762c8530e9520164028ec3909e1df2760c8550e813afe0a780df00e93af60708074919f1fcc26c48cd919a233c03a4ebb8a361cee02b873b100d3ae639c884f0fdd1e16427878491d3239c47480749027131c29e881310321efc433832f0c621bfa75bc32f0a863ad63e087c710291ff642887fc9ca71bb40ab855f1ca53ace3e387c0905321044144e878dda0de47434eb181c6130403982c48fcb217c3f24e8d8bae3a32757c3ef0bed3ab604b83d308b13aae21380748aef10fc2bb854a9d53131c29d476d90a61db2753c73b00ad1ed640b87b4906f18143114833906e18ea405c24b0c9114c642f880a8a5b0e3c19d42c18a5a01c429842bd858201ac15e45fb8bae17ea418cea70c751cce39988310c751e7631d8293106621643ce47998fc220643cc4ea7907214ec397c72f10253a961c983409d4721644064441888210f401444bd897a2032750c36b0cd209fa74fce9110c51f7e42087de9d3b160471e4e9b8ca61274219809708ad3a6626285570a753a5e33085ec9d2b02e4125839305491e8612582a48e631cc43d04e7d8dd239f2749c3af05f93a4642888269d1f08f41494321864218ea746c3ef0bf539f611a8383055a1bfc73e82929d1718ec4088841106d3a261c783389c87390c37f4e8785960caa742c5790de93a0e2bf86f49d0314ec22b880b10be1f6a73fc80b10be215a3cfc8410f3d39f63cf884110c939ee1008683040939e602382010d06395a39dc83d0e7539de1e283fc9ceb037c0e04e738eae39c642a877a9cdf00d40a480749cdb071c17381e6879301241e4843b07f539ae0238243048a080a734c221043e09fa733c6810876192213dc03304f611ac0524e6581e2043a731c0f10292043a730c0a10146090c335843f0c91397e036806b00b2081401383fe9cbb012421080749b371a4c34b8d9a9cb709dc1624e598142028c335827e814300cc050478390aa1e0a72bc21f008e071c1024e5581b2037c62847d3808e088410347b790a61f4a314c6e70f6e1efc399872f10ae204c29e853f0d3e18a43784e5386621a9c2a04e5183a60d7c3964e4f8cc21bda726c42b00e9392e39987b710860cac31a86a8903b211c42887ba8e5b15bc1e986b9012e17542f1881d0e5a39263ca87dd1c6738cc31c84589c8f01a4297472b90be1eda0fec1fd055112f63958860896f12dc03684bc9c8b380c632844f1c0d38ce32f8e329c8738d41974e2f8baa1aec32c8e2e9c8303f426c4e3f8eca213c3a74e3d8cce1bea1efc3df005138ee0f28e3987c217c271bc71317cd38d643087b990b21ee2719c09704d538c6164832a9c5f074c2f1432190b220ca18fc32100de0c7a42ec85f10b938b61ac8097032138ae034806f0589) (q (ReplayFast.packedGroup 6 0x1c7449450278e4e24a2812c6091e01408e0e382009c7719ac71d5021887e111c1f244ef85c613ba80fc5e909d538de71b8bc8a03b05dc7e64fa187fe0fec1e48fa0a03710ec3438ff888f71344073810288e711ec31f8472a03311bc23086488f0303343c084aaa02f093c19f4ff7880e0f0c0808ff707a940560a38110820b031c0158135020a1d6c3a28ea70006026a2fec02b01961ca224bc5fd092e0ff2809c60109fe0ffa805c0c7005600f407387350eae402a808c6410c8e11da807c14d01a63aaa806c42b0981402e0bd8100823f0154028847f07e2047c804c7d90ed5401e26883c307a92a361c1837b06fe2a32802c06f0a69400e07184c0a00301a429a4f8780de3e1a006c119001a07d23a6c07f0e9a3eea7ffc14d03813ff6161822d045e1b927fdc63d0c8611da7fcc66b1ec53fde3e1875e9feb053c29a4ff380e601ac25f474b80fe1d2a7f8c0d916e53fbe20687389fdb19a437d446b88ba11ac3244feb842a00bc01e81311d4d3fa609c80e709e604727f3c6c10a693f9624680ba9fc717a41f34fe18b9614ba3c4c5e90c4d1d1e029804f00aa07543c4875d0e8e03fc00380989f17014c0278009001a3e2a7efc6010c453f7607881109f1702647c581008e9b1d3404e4fdb89163f6628383fa9faf119c7eac08301453f4e24584ba9fa304043aa8fcf8ec220f27e6c077015e026c3a6cec10e993f2e16880ff0eb61d143c3809b001207627e4c07701613f1e27081108edf03ac0ad811b0eca1dba7e2c4f907f53f0e0428fc181ba028a16ac2c7061a0b524acc55d0ac225627dfc12f1f7603ac3a7876502353aae01c8eaa9f7b17a41f54fbb80fe02ba7dcc737102e18727dbc4c709862dd27dacfb515061af45c44fb58d5e1ac45334e538836394a7d9c1c303a93ec63bb87fa9f5f1c4c4cc4fad829604527d5c24706793ea65c38b3115022f7c72889f89f4f025c0ca4fa58a1603f426184d89f4703640544fa18d0219227cfc0d101513e7633e86fe9f370da437b8641067d3e6635e8f97861a0b1c7cac0fd05ad2c3e24d8b0e9f271c4c3928bee9f231c4c5dd4f8f8cf61bfa7c1c3951f053e361b28f0b8d6a3c2a7aec6571eb93e2e3a2875a9f130b241a2832c9f0f01a41614f85871a3e0e12583409f0310d422c4f7f81fa13727bec67d14753dee29887709ef329c45e081d313d13dde4cc871313053dd6334836b0ded3dc67b88bf09eb31c247ac4f73862e0b9a7b8c7090e262f427b7cac709362afa7b6c6690ded3dae2dc84549ed301a40884f6781fa26622f0c1d30d7617827a6cf4d0ded3d9612182a49ec7090c3244f6183a60b527afc4c50a793d761e985e29eb707941754f598e3e2f4a7a8c35302ae3d42791c6330a750d8635b865d06c1291633e8a449e1b055c40947178d6e3c8a383c65b1e190d861b086e68e071c1c38b870317a51c1e5f78707179d396633f8e589eaf1ce43a74f55898e13145b34f5385960cb27a8c62906593d3e3d586a89e9b190419c4f4b9e960d8c1af89f69e9729fc1b289ac9e9305341924f4780d213027a2c1e50cca17c27a1c2c906613d061a38f3f84720cba79ec6870c913cee12383389e7302140504f3783ba09fa79ac77503213cce35e88469e63204475c85de9e5f1b9c3fc885a9e5b0f141fd4f2b8fbe1fda3ffc7ff10753ca635684c70a1a3c62793c5811e093c961f284e69e470d8c3734f2187aa1f0c02b4f1f8cc21bd278ec24b05513c6e33085ea9e330f4c7404f17854a0a9c12482049e2b13d43fe880e9e27092c19c4e6d8cae39b2740c5571d0220ba788c1e505c93c3e4308ea3105d3c3673f86e69e1719743734f09823a3c1e3b087289e0b199c37a4f038aa210d44194ec98aa23b22780c66307c217aa77fc6670af61bd277ec6611d053bee3f588109df3199c37b4eed8cce160c37a4ee189f214d276ec4c70aba3b2621a853a9d6f08bc3104ea9898a3a6621b853a9d03135c73ec7d1101d39ee21a853e9ce318242ef4e6d87a6177a730c6550dcd396e11e83328fd31fa43fe84f49cb308d43fa4e53878a0ffa417c435105d390e0208ef89c6300ac764485f8dda3ada42ac6eb1d01214e21a8e5290271bb44094851806e39b2427c0331cc121360198e58909719f473e472d8cbe1cb2424c17f1dd9210e0be8edc90831bb4718483d807a39c241ac6e91dc120ce3758ea8905f1bac74c481981b6396a197c6ed065d177e2ea85de81ff00b407f45f78bae17da0ebc02f03ad076601781d883ab00bc0ea43d780620f5a1eac03107a90f6601883d8813b00ac04e40998056026204dc02b0135027e015809e823b00f408e411b807a046a08fc03d023d046601e8118820700b408140ad807602b2058c03b016102be01d80ae816b00ec05a40b3807602ca0fbc03f03ed07e601f81f883eb00fc0fa4105805a04121edc03107b5076e01781da83f700fc0fd4101805a04021f9c04107e50fd602083f487e301041f843f780820fda2fcc5d70bf11f5e42f88348f9f20f43e7478f907a1e3a3c3c83d0f0d1d1641e87448ea320f43a847d5907a1f5a3e6c84f0f991e36427878c8ecb213c3b24759909e1d623e3c84f0fa91ece3e387b28f571f1c3d5479b8f8e1e6a3bbc7c70eed1ffe40c87fe8ff320643fc47e190321f823bac8190ee91fd642088328f4b21443d247d190a2) (ReplayFast.packedGroup 6 0x376c26f8dd29cd31ed43b4492b884a01d2293c077017e02ba291c29b1ba111362df81be834f03040d98c9c81cf171c6b885c51bae03342e08ddb215216ac0738c53030611440df877b1d82026c03b8079193a06ac6a240e78b8e35c42e28dd7019a17046ed85230a4e16ac019907b01ce35140b6844d193a010c0688081211201d40d781b30b2e19ac68b8dd120c2420412182fb1cd236c2073d07b0066171c6b885c51bae03342e08ddb215216ac26481a70106345c0738ce301e206b42c890ad02ca028419c80590c8224aa83dc5c70b8a375c85485250a4e13248588c9d089a35140d390b31a2d039e073907aa16735c404180a7019a16ac8598ce301e242b60d685911e760592226c5c71ae217146eb80cd0b82376c85485230a3a16ac264816d037e42b43bd847d08fe1f2c6ea8f2d07f6374c1e0840f089a0f52859cd7101ce39cc0b38d451faa41c6073806b20e2040c166905f1af541c63aa876120e20bbc1928d7aa163020406880a2a15f119c05150ada152171c6b885ab099206fc3bc90ad1d8a11340578dd3000e138c83d8ce2a15b42a42e38d710b56132485680af000e41ec3c08ce3081e138c6e950a98b8e35c428e8527026a04ec0978ce31b8e345c07790a8a15b1d4c76287f10ef212ac02981bea15708c419350a9860604a2853c00b01354296107820b1b8e0b846d050a381e23f1a7f7c0411fdd428600a801900e9005e009801700e9114e229809a878f0f1c1f2509f908a20942fd4fc58852122c7e2509d88da137c1f1509b8d861b041ff4f8b80820f0c79041d780aa09747c581d70f0a1e1c3a1875b0132001c0805099845600e406e8467212a3ef400d80750a4e4032731c2df1cc5021604280870c91425e214814509fa14ba84ac5e907c93f8e2138fe2a1270a44056509188fe02ba837c02d20dd423e0168139082a41ba846c3c30bea0fca845c57f0df1422606880a0892700cc06c807489131224249864896170d141bd884092ab0db47f6456d9616255484485710ada255a844c95512d215cc58249558ac215642ae8954a10f03a40b984d51fed4216202806d0f92401c22580a2a10713cc08d43f981d20b4407f426d804e0fe4101426584ca18ac1364789884e1e22402c5b102fe133c0df88050a25420609780eb1d8604627e3c14b1f8d41fe24a83fa9c8f01b4723507d8416070c0ec507b82fe39ce0df8e73020141e620d84951e5939360718e4ca0ef00c42088ea6a0eb108c23184e507c541ce03f80ac9087210c609816b183509fe13f828501b6028a838c0e702310bfe17f8204a0df3a9c3ad8100a0db00dc0198284a0d7031c834c0790131419e0a584e10a6d41960d182a883c701bc0f18114a0c711a40515061810202ea82fc06b00d20c9a82ec07100e60c9a82dc1470229416607881128e831d040df50578e561e8a82ac01d0145414e097811aa0a31f3c3b3504f9c6a2102436c3310c721502435c86b10da01d27c9c7271f25413633486f4a097052408a50498846037423384c0a08f1c444c1504581ba12e2821c71115bd4106038806f0c4140fe40a8eb3065940f62d08baaa0771c445eb5039885640de07184be906f108441b473b8e76144a81ac63d0c820a92819c40b078613441fa85170faa201a818c6650bd540be0a28501083e14ca41bc225106d40b63038204a053088c1024ff581b6028276dcedb051e3cc61488db09db73b6c1458edd8356327276dc1ab19313abe2f8822b0bd5285625384a3142924be0a58e64925b036c071847492570cec19c815d02be191c127802907ba11c2493c0df16e507b611481ec924b13ac23684e892430da437b42f985f224a2383cedd0aba1c1a48ec1d3123d246e2eb8eae92331a4424049159fea01b45b942f98e4e1c7417c49138b061bea17cc92305f224b2484c531105d20e615a826690630c4c76d42f985f224a234dc7330f2517e63fa883885f30be4391892a85f33c9c48c8831123a24242a6857512421bac26284351226246c1e683d3124a17ac29d89290c12187c408880f0e5e249c41488670cda175c34d86bf0d8a211c2fc892f122a0be437f491b9e4e246448d86511251246e4948f27123224242ba8921086a20c448e84c50a9a14ec40887df08aa127448d87110b2a24ba48fc2d5058e3d3a48bc5310a75244e7938919121215d4490843510622474262854d0d36192c330892512520f4c36089270c163cc429d48219d7220423f0c7e110412426418891d1e4e246434d86f50df2192c33486611212249449483d312260da448b86c5122a3b5c3de8eb90bbe182c36089269227247448c892507a61754484869b1226074c2f1881b0d361afc36186c5125e247c48a86e9098639c616387d6906315fc2928e830df2192c33486610686242449288311226074c27389250d360f342f184e9104603dc3d582d9058e1b1448a4831924a1be434d86c506d2139c48a8917079a3b5c27487bd05be3ae473886e48d371a6c49286ad125624a435f8830a04f109c1f2469ba04e248c34d8919205224b435586b512562474815c5250afa0f8427350298d3624648138f2712451a6e4949029125a198481389230ca23a0c72786f5123a15342ba86bd1242244c21a836906da245c48482390d3620c6388892e8d37409c491869b0ce2165448d469b8d3a1a6c34f8830a053))) (q (ReplayFast.packedGroup 6 0x2f42788f0883e3338c02a811f1bb1050e08e900907e9047e21686dd05ce0fa48674107885a008c2f481eb05ce1b7430b86cf0c45015609680e5004600947f487630eae01546e98fe30bd213240f582cd020501567f487630eae04b4816847b0bb20b340f54051825a00f4026801d0856109c6eb8dd30bfa4214629404d8286345c0f88dc7043a377402684211baa10b46ec84f3084e374c1e1842b1bae083c6d882090046180c10282ef060a374408f8c9d0346430a026c1f11b8e08746ee82151b42083c6d881431a2e0154028804d041203940118025060203c46a2860316ce081414482ef0d8a1b4431183ff0bb2179c2f48dd51ba60f0c08c87630ece1f2c3a883d720e6112c64e82992162314c141844f03ce375c08380d721410c060f88dc7043a377410a8da10412008c0128ce306023f8c6e9845f03d6176478090330dba189271fce3f023140ce10481f11b8e083c6d88023040a0bbc10e8ddd0286345c02a80251bb240b46ea850521a140b626883c31fd241441ec501f829e124a22fc1f105cd0c8e2a38586860307c41738023003a07c46e3821d1bba08546d0820f1b6208240f381eb0bce17a427584ed01ce117c1418f01040a1b74368830120020c8a780c1f11b8e08746ee820f0c0636c25b3c023040217fe367820288bf180c735432384e6406405143018bfe18920f8c45f1bba085c6d0802304122d9c0f381eb0cca0c041088db10402090c14181f11e020074102832300d2028a191c6c106452d9e10483010046117c6ee82111b62081400e81f10992015402880e5059a042c3668ce30c0e040c6ea87550eb61f3c5b38dd902a2039c7f3806d084a10a46e98dd707860f54225907b21712d9e3b081431a2e0144072908288bf008c0f88301041200945b38ce308be375421090df1b62082c6d086010dbe404c80f862296cf042c878445f88be0b3418086df063d117e07b81f109920c040a18d1700a2082407281030eaa1d8422f8dd30c2e420c6ec4617884e1b8c86790e505d61b342f4862288bf039402881f10992040c3ad87cf0286345c02a82090786117c1ec8dd90bb21b8c867842d07d31b3431141f18602050c68b8209004a40b46ea81f1059a0fa430b8ce305d63f8c6e9845f1bb20544402c6e30649117e1e1805500a2117c23d84d10bb21d6c3e783d88c2f0fa40f883010412008c85290e888bf13cc02a805108f613443aa875b0ebe1edc3e788090a26145c36990da87d307c48168dd50602050c68b8209004600946ee8217042236846d882e1040a338c2f986c10d9a117c0f490dd1bb22014335861707d12016180902d1baa07c416680231bba085c6d08209042236c41008e7705c2338c10286c108be07a486e8dd904860a0c7a48d710286345c279805500a201340728025210620143b18ddb0eae406423d83e987d2374a22fc023060240b41048ddd042236c410286cd0d8217cc0f88143042e36841708ce31baa345c22f8dd30c2e434c6ec461780a213cc81984d10c2e2d9a22fc301004608246ee82111b62081436082171b4207c40f2832500460c0481682091bba08446d882050be607c40a182171b420b8467182cd1baa345c02a8051009a0394012807100d205440a683e31bb235c422584f308be314c0bd80ff0eaa1d6c3db8745214e0fd222fc01d014107c61808209004600940f88ddd042e08446d08db103ce07ac85e8205040239dc33286c104860c8c141864900e2117c1f141f1a05a375418081431a2e01541048023004a43946ec84f321d6176487682051b62082c6d08fe31ba60f0c8788ce309a20f643e487b70ec20fd40f88fe8a1e30524877c6df064543b618086c1063d43ae104802303d6368410590e99b62180c10250e582a21b8c191502da05a0824180802321ca37741088db121cf1b0410250e58dbe40b286fc605040940b618082090046437c6ec90e519c63d2418f8d71059a0bac8738ddd042240b2873c1431a2e014407280251fc6374c23d87550ec2414c01284f10c024342872c3010412008c0a48323214a40b68168db0a1c716ec6eb841d09160fea870c2011b61437e18090dd8412434e0a883248603434c6d0820b060236c286dc05504120f0c1f883f507aa17cc24d86230856375a86cc46d18a6435e0b79080a1ab109c1f350d385de050c68b805101ca009436783010d8a1b446d882111bba433c6ec90d11baa13cc08e87630eae1f2c86982cd05c2338c23d81031ba613247f150d380aa082401181eb0bb217a46e983c307b21324268904b19c5434621083fea19f05442168303219b039c29a50cb8daa145a85ec1e7206207aa185c16f18a60364183c46d01450c0e0a886e3085a14ca0a1c143060e0c0c6e343078286083c1838db0828708241858dc7028642f418e4ebd803200542118ebca1930f5462990c78896214606c80a2861708746ee82090046083c6d88205042a3684100830b01de21442ff81b1035e3d92862c1671ae1430e1d28d70a17b42f43678143217a082485f45238a463272860c0d9014142fe3608324a17b082401190bd1bba084410e8db105fe371a85ec0ef04120b9c0a183030dbe0c9285dc44b089e42e60518c52a16f08146d850b5899213441f18dd2a1670f1420d83e2a15b109429750a98196113c04d508180f2026a761c12f1d86046a83dc451089e) (q (ReplayFast.packedGroup 6 0x13fc20a84111bae374c2318fc089ff04b401e802d009a03940128ea70eb6201c3b3810320a6046416682d109e20bbc6e390e30a3612d6369831e892f02f40668fd508d2375a0ddc03d081613cc84187670ed63a9c40481bb0a25050e6b8812d005a013400e80250dba42746e984971baa12d40518069028512d6203844b08d23e2c0668dd6892f1b7409680e502860c6c0a887631b8e1d5c1688102828704b483890a08127338c08281071a2e04b402a8da1005a01340a18c530312376c04990a1017a03846eb84971bb21b742e685370a6a41ec26f8dd309fe103c7c58dd4892f03846eb80bd025a00f4016804d01ca1054753875b100e040c16682d11b8e16e428d86d320bd024e6718055020a041c68b814318a606246ed812d007a3684016804d01ca008c034814f029a37646e382d102061d6c3ae87870f6a024c0ed8fb30bb236c40f88dd521be20dc17786d30629024e02680931d4e41dc20a8dd31bae0a1e23185cf098109f613e8641050d050e0968da1009a039400e80190046124c06c80a1029e053442682551bb2371c12182d102061d543ad87610f0e3ecc6d882011cd60bbc3028fe91ba9041e00c80f31a8a059c0b78d7118a60504249410580da1014210842b085a109c6ea8dd71bb2374c09c80511a2e03cc08290c51a8901462168dd9027210846ea840501ca047c0284105805a013400e80f31a8a05bc629819d01463274225851e80ab338c016804d003a006402a8d1701e635140a181051ae2050424b84b5020e05bc0b98c531bb6124c06c819d014611a41858421193a112c6eb8dd31baa147e0628f8a896b050401284c91fc6374c26884d51bb2376c36e842d0b9a14da083cce300aa345c24b8127020a35c40a08143009a039400e8019002a041c8378dd3017a01d472e842b1baa375c7fb80cb089642e224bc139026e0c166ec8dc70dba140c867412780460094020803f0a3e37546d88127084218141ff410780aa345c0828d710282050c671804d01ca00641828eab1baa02f4020906e820b050c02a8d1701e63514671804d004600940b384971ba6109c7f185e9212a041c26481eb08960b34082892518a5125e02a8d170032005425a84971bae10ac090c12100e9147e020803f1baa437c6d8449780aa345c0798d4519c6033427e8dd9028a10b424b44fd819a059c09a80e509a216ec73944b599c6015468b80f31a8a059c09a8143009a0394012806d00d202f424b8dd909a241bc020803b1baa3274283907e892f338c02a8d1701e635140b381350286013407286dd092e1324073906f0a6a01042808dd4892f015468b845f8dba0c3e27e85328287015468b8025080a050c6ea83051ba610442078dd91bae051428090a107fe0fec25a8fe680ab009402a8dd5060a374c1878411081e37641f4cfc51bad0f5e0a780e121410c3e02a8dd508420094809830e86370544210811701ca009427c83d707fd0c3e02a8dd5060a374c2108ce300463764268831b0bb20fa40f3845f1b8e125c2f385d909a21084096803d005a0134072801d004a147c1ed87c90f961f0c3b088030e6a1d7c23d852304e6028c7d084f1023a0c3c28b452398a60a0c06580bf0486375c7f28c9c8a3f108400e844b0146314c2278fd31bad125e268812d007a00b402680e5003202f439480571d4e41bc3b088090f861d6c1ed847b0a4635c40bd8c5301ba375c08c85bb061e146a22fc02303ce1764096803d005a013422f872900ae1d843e183db0896125c034851e8a4701a424980e118a614862278dd68a3f04b4072811905de43ba24bc12d009a007400a8e5d01460534629900b1ae1117e2108015004a02f472e814d1ae2031c06680c118a6375c64e8273091a125c1f8c46b09750fa618d85d919c601546ea83051ba61344096803d005a013400e8015059a079423d82e70eb61f3c75383db017a112c72e80a5029a314c0638d70863701546ea83051ba6338c096803d005a013401181eb059a11ec3ad8ea706360b9a1ebc6051de6046218dc015017a397401181eb08420c6c7ef43058842008c2f481eb05ce1b7c7ef405599c604b401e802d009a03940118025028601546ec82991ba6109c7f185e9212a13240f582cd020613a4492875b08c6314c75383018196375a14cc12d01ca008c1e184d103e211ec16681eb0bb20f6408f87c883e303943aa811f8ec2420a02ac14300aa338c011842d020e374c10481f1023e07aa104c2ef022e006400a8023017a01d40a8814f1b8e3bcc6b882f50402030429141f18bb20f0c177812d007a045c016804d00461ca402b87b70f860f5c1ec844b099207c41048205100a3bca104c42d0be6187c1fa84f10a6507c621682ef022e01a40a88dc71de60bd410282011ba217cc14d83f3193a11f423f84bb1bad050e20584071bb2041c6e9405599c604b401e802d009a01546ec842d020e374c1e1820902860c0402b87c303e217641ec84c909aa376c2e082990a5d07c601181f103d50c0600c8015017a01d40a78d71018e03340608c531bae32742e28491208a06ac22584691a8a421c6ed4299829e35ea0a1c3c3085a00f402680e500320054278811d02861d8c3b385f30f961f5475383f1017a11f403a814f0a3e14846b88623018e03342ec8c531bae0f5c2259044841310b401e804d01ca054437190a1219e) (ReplayFast.packedGroup 6 0x74020840d0636375c21483d103f6345c0a290a1017a3fbc837877d09920bfc84b41fb803a338c0578d710636375c1e884290096003c6ee804d01ca006400a8023061e02f40638209018201d46298119193a05443b487631b8e1e443ab80ff059a0b446d0827b03ce09cc244906105120f5c14e81fa87af10a41f8430f815e35c418d8dd7003a338c1e8800f1bba1034020804b005a013407287290ec20c3a1e8c17b02fe314c6ed80dd20c50c3e187811883f736c42fa81fa863701340078ddd0096338c01680af1ae203347f7877d0636345c0798d4502ce113218dc041001e37742068ce3005a012c02680af1ae2033439487611fde1d3c072802302320bbc18781671a8a06ac0d68c9d1ba211fc059828904023b6a187c2ef008201340078ddd081a012c671802d1d4e1d6c07280ff059a0c3466a8dc685ff16ac0578d710096338c08381be815f012c0078ddd19c600b402683031bae04ac0578dd483ef066c6a240af8336068c6a28c9d018a01fc23f8fef0e9e02ba095c025083e053c27c83ff0b8e3f9a02ac0f31a8a00b40268051033a32740628fef0e9e3eea025cce30256014c09a812d027204dc6b88d171bb2371c0798d450096314c0b7807903ee374c17f8dd5078601546eb830388520f5a17fc41f01f107de21280f98dc201f628181f080ab113c85487430f9a0f5426484d51bb6173437085030581012e671812d1a2e04dc6e381391bb204d46b8804b00a604ac0078ddd003a00640118493083e10942148dd51ba6375c02890c700aa1edc3f68691095901561e1908d07e636c42f982fe80a311fc0d78c9c801f338c00c807d001e04d409c8d7106063762007c07d01f20144671802d009a039400c801500aa003c6ec842d060635c40fb807503e202f406880dd09e232746eb81f9107a345c07985011a8a375403f84091eae42420fcc7630ec21d5c3bc8101037e13242d5853683ef006418181511af5003e02a807d01f20144671804d01ca005401282cf02021d543ad878b0f9e0c6c1e8844b061e374c2089077200e0f6c1ea8dd50bb2003c2108e5d106e188c6d885f303ee07e414483e91ae203040668c9d1bae123483043e98282053477943d199c6014407c807d004a0b3c82a831b809a039405e80dd211e375a187c0e5004a0b3c080875f101203e4026801908da119c6ed8dd7211e105406285ad017a033464e85131d5635c427881411a2e0c1627990791ba90b3e264830480ab01f4671802500aa13241678dd9060b13442678dd31bb6109c23683e2859f0064167405580fa006402a8dd9059f0c0c3718d7a80ab01440728ce302021d7c40486d300fa00941828dd3084e015428d8515081610542788dd51bae4344233861f07c901561828dd300fa03e40288ce3009a03942d58055211e41246eb4055860a374c02a80510a1201f400c80bd1d560b3c0a685bd1ae10c16671805500a2039408085090eb601f407c804d20ee1b7c167c0bd19c6368400e8dc705da0b444998925014507c6866853281cf1404866902e80fb338c03e812d027204dc1828d1680fb314c03e80c7017e35c4049c1a3193901f6629807d00a2039467180f9009a009483784050126102c6ea86010a0a0ffa049cce300a2314c03e8093089603e4072804d20de10140128dd903e2374c1f183e501ce41ec26f85e51bae376c37d83d71ae21b742db89870e3226120f8c025080e103c1f48dd4824f112c20285d907a20f946e9409381f20394026906f080a04043ad874500320054012809b00f201dc6a28c9d01e6345c0498dd9202637542048dd707ae035c6b8807502a2371c1d281a91ba1024e072804d20de10140808025211e07c46eb8dd5091a18041fe407d81f2014402a8da119c600b402680e5003200945ff8bfd0992024c6ec813909a2134c26784cb1ba6376c21383e30896118c6eb80cb082a3a9c39a87391c621d6c76087ef04c6096407f809b05a20b3c03b807d1b8e32748078d710b7617e42588671095503e601e81271a2d024e264805100aa36846718025085a024c6ed84d51ba60f9c1f185d90dba112c216805100aa3684671804d01ca03e468b812d061e053c0a88d711b8e031c7e5430f885a13ec29940f9828a0c3a049c42d0126345c0a2845e812710b402680e50046045c09680930da61b8c6e382d101fe1d6c3ae87b5062a0bbc1048ef31af6437c7f583d71baa10246eb4093825a10b401680e5012635c406380f901fe0b341688dc702a242aa07cc03d085a013401287550eb61d8475380f90636375420384091ba6375c0ddc46307c503e62e08536812717340a7853680a301546d08ce30126132407c80fd037613fc629816f031235146ed80f31a2e014428f8dd90b9a053c36e85368a3f014401e84c9005a0134011802509a242d46e9846307ce375c2ec80cb082a3a9c39a87670f0641f46d88603040a0bbc3688fe921a2375227fc01d0032036405183031bb213442678dd308da376a181c42d203d06ee07c84c9005a0134072801d004a35c40b3817b02fe35146298ddb01e6125c68b803d00a204146ec909d1ba6050c6eb840f1d4e1d9c82984f1060635ea0a1c0dd08d23f0c426410589a242d42368dd2812701546d08ce3005a0134072801d020a041c68b812d012635c40b3817b02fe35146298ddb028637640dd8dd5092e)))) (q (q (ReplayFast.packedGroup 6 0x1d143e780d300ea106c6e990a9219101461f8800b01e635140078ddd015e37640258ce31ae204846eb805109fa374a028c0f31a8a059c20c804d01ca014483780410076375464e850720f101462dd802d009a048c20d8dd500a21a447214123899e376c2dd80f31a8a059c20c802d009a009485a81050896314c03c809b0e861d247f787f11baa12ac23e8fd88243338c00580f31a8a35c40b383f1001e37740578dd90832012c016804d01ca00940908c5300f20fa421181230e6a41bc76082872169048e00c8015004a010401d8dd5193a123406b83fb024601d21f4c3f10016003c6ee80af1bb210640258ce3009a03940128dd309a241bc0208dd5083a3f6a090cce3001603cc6a28d7102ce0fc40078ddd015e376420c804b009a039400c801501ba0fa46e984d120de01046ea841d02410fa606e83e887e3002c1f3c1af193a0c0606082f1833e35c214dc19d19390a6626484d1099e374c6ed841b21660414231830118a507de20e848d07f503fe283827a8017003c6ee80af1bb210640258ce3009a03940128d17007a07dc0058dd309a241bc07f84f109e6375413dc27b083a0fc46eb40ff88321b54187400b83ee345c0078ddd015e376420c804b19c6039414d82991ae23f4420c80ff053600f400582f081ff0a6c01e802d009a03942118dd7019a16ec3948ea70ec21d6c403811d01fe146418682cd0da641746e3400b899e376c20c802d009a009485a81050896118c6298dd7018e16ec2fe8fef1d4e1edc3a187ef100e026c25885190016183c1fa42f1899e376c2648419053600f4016804d01ca00946ea841b216604142318c531bae031c17885bb0bfa3a9c6e387610eb6201c08e80ff0a320bbc16684b4853700f4016804d01ca009427884f31baa106c1fd827b08fa122c39c906f1bae1fbc28590b5089612aa14cc1f7001e37740578dd90832012c67180e5003a006414d8dd508360a6462980d9060e124c6ed814d099e371c36d830e85330a6c6ea841b03ee345c01e800f1bba02bc6ec84190096338c016804d01ca00941788dc7029a428405e80d30e6a41bc64e8ec105310bc66ea841b083200b402680e5004a2ffc5fe86db061e132426984cb216a0f9c2ec82f1099e375c18ec4631bb50bc601e80cb0bfa1cdc3b08817023a186430e82f105ee19b484f430f82023b2c28b429b83ee345c01e800f1bba02bc6ec84190096338c02680e5003a0094187829b1fd21d8c3b087570202133c6ed830718a617f46eb842308c642d214dcce3001e377402580af1bb2345c01e81f7061e1064016804d00460bbc18d831d18a60a6c64e83e91bae11fc06283f70fb2015a1f4c01d215d0a6e68b829b1b620bec0d08dd085370bbc68b8023040a080414d8dd10d820bd47a48dc6863b008c0078ddd05de345c0578dd90096338c18e820107d2032c05f8dd7193a3af414d814d085f374417a8dc687d300f420c802d009a09ca18ec2ef03ee345c01e800f1bba02bc6ec84190096338c016804d01ca3bcc1f48ebd063a375c16680cb1ded0c6e2f985f5216d0c3e20c802d009a0394012806d017a03640698fef20de314c64e8743053342d403b82878896026a0fbcd17007a003c6ee80af1bb210640258ce3005a0134072802303ee3754279831b1ae20a646e98287017a036406980e11fde1ca46298c9d1bae1d3c3db876108fe3f241fb811d051217d417790e0853302bc6ec84f3001e377420c804b19c613441e182991b4217741ec87cb1006432a143cce3003a0c3c6eb8423215e314c0c482871bb50c3e0078ddd015e37640258ce3007a1064026801d061e133c6ed830718a63f3c2fe43db8daa146218dcddd1bb2106400e817b02fe0f4418d8c531bb610bc036830683ef345c00e81f700da107420d8dd71ba642ec1ed83f1819a024c6b843db815e376467184d1007a003c6ee8419009600b402680231d4e1cd43ad87cb08f60f5e1ed82cd0bb217740f58da0861f00f4016830f07ae35c2187c0cd061d0f5e01e802d012609ce7e787288127031404941f79a2e00f40078ddd015e376420c804b19c609cc278831b03ee35c218dc02d009a0074012816702f605fc1e88d4518a6376c6eb8497020a0c3e2dd873a83ef09cc2788d17007a003c6ee80af1bb210640258ce3005a0134072801d0032005408d87670ed63a9c40480bd00ea05346e386db0a2e13442678dd31bb60c2c0fb42739a2e09cc012803d001e37740578dd90832012c671802d009a1d9c753827b87f6122c83f8dd7018a3272139c02507f611f468b803d001e37740578dd90832012c671802d009a0394011811905de122c83f8dd7193a03143948ec51f7602cc6a28289040236c417d8145835a3742057c04b001e3774671802d009a03940118025015e35c40a28dd5083e09cc6eb80cd082e09ec0838d17007a1ca476287610236046427882ef07f611f41878201051202cc05c8c9c861f3bcc0a882ff8dc207c213dc00f1bba09cc6eb8417015e35c406681451baa107c284804b19c600b4026802509f20fec23e827b1a2e03cc6a28495053b327401d8f571f7509ee066802d009a03945ff8bfd007a1ca4753906f0ec21d6c07f86bd0236046426184f5058e1ffa139c14503f63752104c3e30896119c7e68c5283f700947e24145815e35c4025800f1bba338c016804d01ca) (q (ReplayFast.packedGroup 6 0x3bc68b812f01e2351401e804d01ca00940058dd50212376c83a8dd30062104483b87290ece3b1404a411f88fa0fea084c0c1025e0394012816d0b6206fc761877909e23b141fd847d1f75002e0028d71001e327406080011bae000c0778d17025e00f402680e52106102c3b38ea720ee00ac6e98c5301ba002a028c0051ae2003c64e80c10002375c00180ef1a2e04bc01e804d01ca107421484231baa37646e9908320ee1d9a007c0011bae000c06b800b1ba600646ec800f18a604243b187cb023e37541e190b10822112c234805107a9047e06b801d004a107424690b107fa418422e86831ff20282084c0030002375c06b80191bb203bc68b80051ae204bc07280250236420c27881f71ba9003e00180011bae00646ec800b1ba603bc68b80051ae204bc0788d45007a01340728025018e05a400781bf20ee1d9c08d908309e2438c6ea4019803200540a5842900e9003e0058dd30062000c0778d17000a35c4097803d009a1df43bf873920ee10146ec814b2141002e0008dd7000603bc68b80051ae204bc0788d45003a009483a84230016376c8508dd902da04242d883e3215e112c62980c700f21d0404d4001800a35c400180ef1a2e03c46a2804d01ca007401280cd0096003c629811f0062374c00080d1001637642dd80af1d8613c418240af82da0c1c6ed400b803200540a5892a8003047c00080af1bba0094001804b000a35c406680ef1a2e04bc0788d4501ca008c64e81211baa034c23f874f0f8e1d941f9800b0231048608f80311ba600146b880cd000603bc68b80f11a8a0394012841b02420f8c2728ddb02da16d4761886f09e2165c1fd4121823e00c46e9841b01ca013400180f11a8a03bc68b80051ae20094025800f18a60334097844b08da376c0b685b50f02024c761411f804a000c02580051ae203340778d17025e03c46a2803d009a039401187291d8a1d8408c811b05de13c408f8dd5024232747dd907308fa0a241fd8403040201c485f8ef28243000c0778d17000a35c4097803d004a012c066804d0e52047c6ea80e501e235140078c530032005406881211bb2052c20f807482430394026800301e235140778d17000a35c4012804b001e314c068812f007a0334394811f1baa1d8408d84f11d4e1dfc00e85bb037e05b424a80a30142376c201906108de090c23086830c91047e00180ef1a2e03940028d71025e03c46a2876102320bbc76280cd210637640a580d3193a06cc6e882f51b8e1b8419240d380fe4242057c0250006012c0028d71019a03bc68b812f007a013407280d30e521d84057811b1baa13c48418dd9029610b436e81f081a7000c0118025006200bc6e98da11fc617a408581ea815f1084072804d000603c46a280ef1a2e00146b880250096003c62980cd025e00640118ec50ec2046408d82ef09e2437c1fd8ef308fa39bc7dd80d11939012e20280ae801f05a403c802b019a04bc01e87291d4e1cd43b0876d0efe3b0408c811b02b605640df906b0136131c76b8eb51d9100160018019004a051c0028dd7001e42842498c53009602be20b8415081237746ec90131ba9012e0788d4501de345c0698c9d00f200ac05e803d009a02bc6ea847f2122012c3a78ddb0e7204cc6ec84e10b9a419c3618e46815f03c46a280ef1a2e00ac01e804d01ca00940958dd902661ca47628761012b3eec08d809388fa13c41fd404b88a24072007c06d0006051c0e0800f0b8e3762007c405000a375c00180ef1a2e00f40788d45009a039401180250266003c6ea841b1ba600c402584f104f61ca4762876102320bbc0d181a5193a37448398289040201fc8498db080a313346ed404b806203bc68b8133007a0134072811b0ece024c753400f800603bc68b8133000a375c072800f0002047c0778d1702661014025400f800600146eb80511ba6109c6ee80ef1a2e13cc099840500da00f4026801d001e20042fe8c53060e376c2d683da80a303bc68b8133080a039408f803101de345c099804b807a01340498728800b000c0a380ef1a2e00f40268019002a0c0c0708ebd1bb201d46e98133080a10ac20e80311bba375427983c3001e1f243948005099a3b646ed400f800603bc68b80e500461edc3b083f5023a002e177831a800b000c00e802307aa0f6422585d90bba36840f5810b05c2371c05186db18a602544b386c312dd000e02680e5003a006400a8ce3005a003c6ee804b015e376420c800b01e635141f880510282000c6eb80e11d7a01d46e9841d09a237540208f8b20de112c0b790b88007002c0288141015e3764671800309a2374c00280410076375464e841b01a64282002c01d19c6002c0798d4500a202bc6ec800309a2374c2678ddb06160fc40078ddd0832012c016804d004a1cd4760800500da036485a8c53020f112c840400599c6007400580f31a8a01440578dd9000613446e984cf1bb6012c0078ddd083201341f8802d0e523b140a08019002a01d4183841b18a6375403c90910535000e02883f1001603cc6a2800f1bba02bc6ec84190096338c016804d01ca00740118003020e05bc0b9806d18a6376c428819d060e112c64e8dd300763a9c39a875b0f960f5c0814003801601440a083f1001e37740578dd90832012c671804d01ca007400c801520de0404020803b000600143ad8dd5193a) (ReplayFast.packedGroup 6 0x3bc671804d01ca01f46ea8041014a0f9c83740a58006345c0778ce301e635140b382f080fb015427880af0006345c0778ce3005a03cc6a2800100e6013401283fb08fa01f414e8025000201cc02a84f120fd01f6012800301fe345a02ac0af0006345c0778ce30002039402a8dd5009602946ee822b046201f46d08dc71bb20b4405d81030ebe202436c8516817700040528ddd044a36c401f80551baa01f46ec804b015e000c68b80ef19c600b40798d4500e601340128299059e42d439a8c5308963b0486b40a580aa375402580af0006345c0778ce3005a03cc6a2800100e601340728025014a376405d8dd301a6039c114821f1b8e36c436d803f061e0a6485a84cf0e6a112c6ed8ec121b1039e05d8dd301a602946ec80551baa012c05780031a2e03bc671802d01e635140008073009a00946d080e7053242d4267844b1bb611b462990d70e861d6439c83f9007e371c1118db081cf02ec6e980d3014a376402a8dd5009602bc0018d1701de338c0168001009a03940128101061e1d6c36d8dc7044636c401f80ff1d4d034e0018d1701de338c0798d45000201ac00e817302de376c1838c52817701546ea80031a2e141c0528dd90006345c0778ce309a20f343048001017613ac5b486db1b8e08a46d085ef0bba2d9205dc025000201cc02a909b1ba9029602a8dd50006345c000806f00e60094052404b8006345c000806f00e600940258ddd08323764052c501213607c2025c0250006345c0258dd7009e02bc0778ce301e63514000806b009a039400e8225045608c46d88da11b8e0b4403e8dd9001e040c3ad87450f0e3ecc83e8255024e435c2088c531ba6119c052407d8006345c000806f00e61b7407340558006345c000806f00e60154205840d1bb2377436e807c80ab02bc0018d1701de338c0798d450002007405d8db1043e08946ee80d302ce05cc0b78d711bb6314c0a180551bad034e0018d1701de338c016804d008202bc00080bb1b62087c6d082231b8e03cc6a283f90eb60f9c75340bb8176327400181af1a2d02ee0018d170602000c68b80f31a8a01fc02080af01de338c016804d0e721d3c84981b11ba102be0018d1701de338c000806f00e604e409b8dd901f2371a001c00100de01cc00184f1015e04c409980bb1b8d02be00080af1bb2034c6bd806f00d6171c0e04109862a39a408c41078b8e35ea069c00309e20004039806f015e02ee17f8dd8815f000c278803d000201cc02680e5004a13cc6ea83fb04f6122c6eb8415015e35140788ce3005a3a9c3b3811901760bbc114909b05d60c7a05dcdc7000613cc6ea8025000201cc27883fb0916375c20a804d007a09ec0578d4501e2338c0168ea70ece039408c82f5028902be00184f31baa0094000807309e20fec2458dd7082a41fc64e847d04f600f408b804d01ca3eec3a787650e7204640178da10452087c77940058cc638e2001c005000635c4000806f00d617240e0400f800201cc01284d1099e42d418e8dd2801701bc03581c0800b375c00281310266371c6ec800100e601bc37084fb03e1001601e800100d60134072801d004a003c671804b000a046c3b3876b0ec2002c75388090bfa374c0178c5301420c1c6d08ddb03c613242718dd90b5a144a007c02d007a000402680e5004a003c3c38005107a002c75387631ba6105c3ab8ddd044a08ac1188db11b42371c0e182d103b2040c2ec84c921a900160628c9d0006068c6b84003807a0134012812f000635140788ce3005a00146eb80cd009609ca007c767107900160018d4501e2338c097800100e6039400e802507a2414c3b18ec10eae04042648005001e374c1f1844b08ce314c063809b00ee3b72007c00109a213546ec8ddb0b963fca002c12f003a0f4407287630eae04042648767005a00f4000806f00e60134012847d0922327406082091d4e374c20884131bb2377436e81f88007039482987690f22000c64e800f1bae0014248800100d6013400e80bb0512069c6e883a51b8e088c1148db11b420bec04ac1c303e9014623580a2800b003c6eb803d025e03948298767000a000c64e87631d8200040268ec30b5601446e980311d4e101c6ea848d1fe501462d5800100d601cc24884b90896119c8408c52801f00f409780e520a61d9c00287631d820004039804d004a033476185bb0b6a37646ed800b1ba6427426f8c53020e0f8a005c031081e3a9a002c00100d6013400e802502d205b46298ddb015e028c6e984690062375c0668004800703948298767025e00f4000806b009a007401280c1000605a40b68c531bb602bc0518dd308d200c46eb800580963a9a001c0c11f7e11f403f80e520a61d9c3a887630f963b04097803d000201ac039804d004a1dbc76185ab000637541fd84f91bb216ec83b85b11bae374c6ed84630971000e2d5807f00d601cc0698dd70972112c04d8c5308ce11a46e98ddb0786101c2a783d4800301340728025000603c40778d451a2e00f40028d71025e00046eb800f193a030403f80510016376400c80dd18a600ac0b480951baa0424829876f1d861d8c3b38ec11d4e026c20385511ba641d46ed410981ba314c015814b09e207c436e85c51bba391c7f784e309c21d0c6e984531bb502560008dd7001607ec6ec400b80a200146b8800f193a03040008dd70006))) (q (q (ReplayFast.packedGroup 6 0x108628684d886671bb44078815108e3acc31a833287d7155c1f54245886e15020e5c2450395104e2f884130bd910761a48347121d104e21383e287630ec41cf8d92881b1a943fa43db8aae0f6a204c0970cbe09a2202cce51a8e05bc62a44038cbe1fd21fec1491fb90fe61238367067d0fde1b38f3a87eb10dc2a143f380d601a419243f199d635340b78c5a85ff024417f41038bae07cc08143db8d720f4c1ed83eb898a0f7a1f4cd551b0205a463143e79d721f7c42c43df886a1502142c085014509fe13f808305090e462ab839087b720842f143d781b602a21e8c22d06490e4635c864d0c2613141e984350bbe20842a0407d80fa0cfa18ac315072205fc1e841e18cc617ac0f085ec871b0e34789430185a20c041f143d587263c4a1e8c39102e634c21e1ceef1b1a05fc0c18c1c872332ec0b68ccc862b35dc67581671a990c1618a830513f1003e1aa800e865b0374026431d8c162faa18dc22f05890c5615a82ad14990c3e2b7855b16390c2e1d18dd8860f3d9c5404305856226a2181c09704110c061688073084e079c2f642ff8ca609a2178c32505d10bae15480d5058907860f083de85a317c475781e6859f20a42fd42a7871e0d0214fc24b1d490a7621a863b0fea3acc408885285371ef43df87970eea09a41de81908533020c053428785fa0a4c3cf87b084f7091479b427584ea0df41bc8a9a84eb2b3c1c08a86839707740e5427386aa0ab411a8ef08463074c11c883884471ba433e823d07121fd43de881106661a9c2a04209855e08d434d826883f7175c84f41f9880e3e2a084c131021107de21a885483e302fc3a641eb8ac23d420f1c4c51d01076635c8f18824f0b2c09340e9826603a20ebc55312b1071e38e8f58820f036c08341c38cee246a0dfc0bf1f9106be2b88f8c834f08b440c4199810242220adc21f20450566068906082a3199c489414388363cb20a0c1c71cf104ae34380b90551049e11c83870655048e1c8833882431ac4418411f8e5e14fa08eceb50661045e25e86fe820f089c13a82c4820b089c0f34103908a1eb417e40cf882a033c394410181ba02a2073c34501cd03a627980eb0239035e01e81330e71027e2f581e880a701cc03682c480931a1c24c401b81b60132001c0031a3e103c69184111a4a171400d80031a3e101c69084111a4a101477080031a3e10446928151029e012468d404f81c2070200dc0031a3e104c69484111a4a1b8c68d801b00930eec688401b8006347c2078d2301c210445b98d248007014c02784050092348420584091a4a348c04f8d0b0006132427184df196e349c074817302021d6c3a281070206006c06b8c8a8037012469084091a46041c00d80e1080a013c04f8d0b0816349400184e3196e014c26480e909be349c0b981010eb61d1408184b908fa1d2c3aa41038896119c86b8c268037014c00184c9013e342c0248d21081634942718cb701d2137c693817302021d5c3bd804f022e3442001c09f1a16012469084091a46102c69280030036172c2e88d2702da3442001c0491a421024691840b1a4a000c68880a58ba2040a001c0a5009234842048d23081a34a40718405013e041c26084631a4e116c23181050a961bec001401982960064088409f813e041e0248d210812348c20585c51a4903e611780f381c60b12052c3bd1a2d027e0248d21081a34a42048d230816349400d84e309be32dc693809f1a2602940358231044a08bc68d8d151a2e0b440e180f31fae309a079c18901f1029600d84c9009234842058d2509c632dc26f8d27013e344c05285d907c2012469084091a46014c02784052092400c6138d170312075a052c0491a42102c692840d1a5202943718d1b074e0eec68e81991a21029620280491a4210343138d28813f0124690840d1a5208ac3c4840b1a4a103436e8d2880370124690840d1a521024691840b1a4a014c0278405020a029484c85e904563f8c7de8c270036009c225846303d2349c12a81071a2203cc04f8ec10ef6045e2db81be8007000c4bd89690ac625fa083c14f01c23aaa082c4650bca0faa052c0491a421024691840b1a4a101408283eb014a1bdc2c540a59a4e02942b684c11c8e166c25b41059a26012469084091a46102c692846708c6309c69381031a2203cc08281510296346c1768cb705a216dc49a4105809234842068d290816349420285370dc60eec68d410381c22dca07fc22f1c990236046808b0c9103e612e874680930f14202804901f2348a024c48b080a3cb4366804881f3105420b8d25202634a2079c16902f6060c6858cb71a4e428c69284110816105468f8d211a460f1483a40d78922035c25c40e785922c2c82b82d681cb10cc22a40d39f7603ac71f40bb80da4002057c2a70c8a0a7a052c6610df501f632086fa8097012c2384055869e0cb2026c0830141000e001854f0aaa154c4b8404b8cd6028423940418336152a007c1d31b41000e00189870ab225aa001c5610ab62dea000c041001e3764000800300d62dcc6bd40418006003c0838dd880070004039806f001e376400180f91a2d003e02a84f1015e000c68b80ef19c600b40798d45000201cc0268025009601f400790b5099e142c6eb844b1bb6041462980cb21ae1d0c3a487390fe20104255811f1ba9012e205804b1ba901f605780031a2e) (ReplayFast.packedGroup 6 0x1ba433d84330fea219437f486d8e3a2f3a41ac60b0385045e08b883490b319c43398a2490ab01c403786210dc921460e9883c84b3096422c484d905e20443ef843507a6195c7b581d8907b20bc41087ce9077107c1ff483981be0b1241bc55f106d206657488190e222baa40cc8190b322b7241bc65f012e07da418c6bd1c8120762b087c290331c9c574478d803e008c0b2476581721262006c7650f1a003240bc0770159202e28f8bd50e122f5a404c277003513be21a865f012e115c20784ee900f051c7324805814e02a414c83d71f460074034810f0629200e06d82c488f71f2c1e9847a9003025c32f8e488fff1c643da47f986ae3e523f6c3690df11f86053829904a20cfa3ecc24b1e791f0e2638e988f6301c40e046338a6214fa277c55f1f010aae00283e109dd03de07b84ec8343068438687250c650686386871903421ed20d4c55f1cf5068639187b106220de438682cb1dda3a0c84587c90f8618f43208669068627e411c8ed7012e1ef43dd87970f5e107420482fd149a0aac1de81ef05460a847cf81a903421f640ab8c2a8fb316445dd47b18e1a0ccc3d847d5886a1fd228fc7250c0510761ac851e86970d2c20e47cf8d723d723e5c6b91cd9178632c85e08f631c8c5c343338f620cca3d6c5990b890cce3d6870d0f8e0ccc3e4c72313311f1e3918bba8f871c8c59847b781fa039a3dac72317e11eb62cc87ac8f6316443d6c7250b891ea64ce855b177d1e76038879c8f3f13142618b908b1719842c544b980d212e23cec06909751e263c489e28f230d241a5899c8f1f244439b893a8f17279439b8a6e8f131cdc53647878c7e1bea3b7c3490edd0f161e283e48f030694832477f8cf6100a252c4a5090101560ab80548efb175432b86ed0cfa08f43fa477b9e1e1bfa30ec61d1f1d1de62e28b768edb1a1c3b647758d0e3d92317ceb310d21efc39784c70dfe18bc2a1460f8c1e070a3b7c1571ea51db605c82a28ed73c7c53b476982ae0f7e2af83de8ec7178c430475f8cf6297227cc55b09f11d7679a87be88d717541e9846a827f04fc094475b86be08d4157840888431abc21040458cde19ec5a74043808a010c0da4759807200cc23c412786a2049a2f3c5e713d90b5e07e87d705ad1c5605782251e2d1c0e36987150e05191611e86448c5b18b437f42d78f460b5a3abc6ed0472100e219840284c71a9412c82630fe91d561b483390c8224823a6c6590e7d1d2e0468164881b0d4411c865308191d26164823903a60cc482b82d88e8f1abc261850d0fae233a3a2c80f0a75136626c8e7d0a751d0632382a48e6702ac15446458cfe10cc39944fd886e13f2258c4b105ad0a0e32282828c6b20543978eb3066218d441d47378cd20db437b4087814e0a64043854a8c2f0e041be8a888beb1c8c30b45f390ba1e4a2f3cb25178e26247288a748b8b1c343918bd30b421c343918bd30bea17142f385ed86d20e5c7a645e98bae19e40f9879c8b8b1c3431985e90be61cdc2f385ed06da1c8c2e2473b8f7e1cbc41747378bce17a437b86691c9e1abc37686cb0e462a944f48ba917820b2c76b84c50baa207236dc5df0d3727a41568a3a8d17058c14f466d9d463c8a199c3490d5e13140ab83328bc71bb43dc85e2843f055c2ad88128407087c10146338e462f4a2f6c7230bd9187625e8e988c333ad42a145ed8bda185e3868bd28c0b0e0c50746038e1a1c645ec460186fa0dec52045fd8d0a202a2f6c5a10bd917ee38c8bd08bdb17b42fac7230d5e29c45d4898306ae1bac262855b0d962a947cb87a30a623c8c73845f38e4629c45d48453130517b638c85ed0e462f4456f8667124117b636587230d5e2ea45528983098a055c1a483338ab60cca2f4c72315bd179e38c872317a117960ab885e8bc70cac422445b887611d2229c3490ab6055c26286af0592116c22945df856a0ac44d145d1a0b20cfa2e7c36b1e7515b61b4856c86671bb41bc82cb066611fa2e6c187185517261e68f448b8b2c7c5d489e915be260c2b7815707d6204440a87970eee3acc24445bb881216d63cd88148b63134416b45ad8cd23d8a2cdc6610be110ae262842a8b1700e401b85f08adb0e5478941d9898a0762210c4c30841154e21f84768a671f7c22a45238bae19dc21b87f48a3f08d415684088a370214053440d881a0cc228cc1570a810cae31a86a50655145e2468dcc8a2b15647af45138ab215c44c04507882e1ce2282c16f1891140e1e980e48a0303f445244ff84960e4c19e44fd8cfe1fd227cc157048907d60fa878f0ecd0916262824489e310d422b44d3846a1022267c1531f0912362468de6876f0e8c1db8d92899b00b401884dc8997175c42344b5874a063a008c791002112c63fc87a88957127407244978dda0b2c40e8ed6892b0f4c35c85d5086a155c3288eb90fbe1fd4736868b08a912460ab848a891b0e946bb448b86f608f419744538626114a244c349047210241a480971e820ea40c8447f86f23d4a23dc7e108bd11c61a4837b047a1192235c4d708cf1fe441d446582ae0fac230ceb5065d117e2ab8f8088bb18e4197445b88a21e8a221c68708861922229c2c91f2904861a2812087d7055c1f544518a621cac436444d803a0442225c3eb1ef6064a08ec11d07d50cce19987bb0a8218cc42343d19c560f42215c33307d5)) (q (ReplayFast.packedGroup 6 0x1c0e38e871903f9180e46a87030e42180a46ac8d502091c863908bf0901717145be47ff8a3e16ac405870d0ffd202e405871d03f9202e5f9871103f9147e40587130a3e235638f8bf284a309440af82a690671714082482b8e4e2e1a3fccbd90e4e2fc23d9c72715011de638e88f68eb30b0c140473f855a0ad444947338c3e2062398c3811da51bf6386838c8c77025c598453f8ef20e3227ec67f05960de40f98969104a20ac3dc87310f663a1c7498e8e88f3191c3208758872b16e470f438d83fa3e4c0f5c1eb0b422eda02ac2c900a90b3e1a88f3e83d707f47c98995059e1b2c556839515da055c165876f03d61efc5f6872f07190e5623c8a49072a18ea23cc1fd09fa14fc57686cb155a0a244ca81fd037a3dd44fa82bd055a11e459686671dda24845c18a7d063e03f41868ce120b635ba23cc99503fa155420e87930a6211e21c6c1fd132a15541c6453f83fa26542aa81570692122c3df86290e5e2fb41c6c53f1ebe10d41c642cf8d8e2f8c16786fd14910b3e1678aed06ee18ee3638be30b4a2e7c125868503fa26542aa85a716b219dc1f7863b10da07bc39946fd932a07f42aa86790b4e2d642d28b9f07de18ec148886c8c7710dc4198ecd12d113f638f8bec88f316942d38b9f0f862d62167c3790d962ab2115c679045507f6082899503fa2bb42c88bb702ae1cfc3848bed059e1efc397845d0ff10e365968eed17050b3e1be8f891e8229f439b89f483fb18ec1c786fd17de07f44fa85cf11a907f60fe8a490c760e3c37e8bef070626542c88bb70b2e2d6421b86eb04aa08d41ac82ad057a37446008593173e131c7c7861d10ca15842af855b123613f45f68b2d17062f6c3258369059e0f8409182d083fb18ec7c2899502ba054c1c6834304960e3c37e8bef0b222edc47788ed0e122fb42e7836913ea29f42cb8b591256203c40a87d10eee0b3c5c184c50ab61af407e84dd03260f340488097165a160433384790356190c0fe8440859f18ec0a98995071e1bf45f78591176e24ac3978867086e173c4fa8f8f075a3bb41678b2c925716445db84370a86131c3fcc593173d18ee39f863b11a918c631884088c7718ec1c98995155a16445db87551eea29f44fa82c706be0c7c1c0830d18060b5c5c18eed0afe2cb42af8e0085af1bac26286bd05ad18ee39f870917da2924556838b0cfa16445db863b0afe16045c1877b165918ee5248f1f17b63c9c596863b11ae27d231dc6570b222edc21a85d50dd608d431d879b083a2652373c6bd0ff10d9632e83650dcd235e334836b0df523563848bec8dfb1bf439f486d886e1f0c77d84848fcf05ec632474d8c621bfa39fc59917dd0fd626383f4820b2f3c81d810520790ce6219877d10c9041608283388cb71314799445d86fa131c1a481570a8618bc22e424f869e055c7a14105820a10dc4b34105820a16945ca41058e7e1cbc0828ae1098e093c2a1455d82ae156c7af44f18cb61574278473f979e40ec49587bf020a2b841bc89850ede40f22fec6570d66157437343d18baa1bb411c874c8527175432b84330e7d093e0ab898484570e1474381f31da20a4a0ffc22b03d1048e1278340820b0f440828f830671041619c810502460da43f3412394e6048c365831e824724ac1cb812313d628f415681ff061a0af46e44105947a0f440828397067504161e8852d154e405c436812313d60ab42fe8a73063e0c346e3880b020a393c6d381d3178517f62fe880a90db048c4f583d106aa0d6c5398f9b17a917f61e88f9a8adb10d416743d192662f5c1cb893317ae1b2c553886d17aa048c4f5898506b207fc5e782b507a237441b48a73063e0c346e443d192662f5c3658aa710da2f544c281ff02460af400d8e2b07a215b47328e7514e60c346308cf102f635f22f4c235055a17a20ffc1ff067324cc5eb42cf8abe14fc7bd8e2c83ff1b2c553838117ae24d451e85a5172a16845d584c70d0a092c1bb898503fe29cc2b68f8317aa054c2b086c70b4e06ac5e5853d16a20aa4408867707de07bc16741ff954e0b3418f88d511ae0e045eb8935147a261419c8123059a0dd47c1815f02ba054c18685a5172a16845d584c70d0a092c1bb89eb0b4e066c0d58b51054a0aa421b8ff503de150c408882912b2025c59086670bfa11040ff8bcb12d319dc7464959875a30fa19cc935147a092c1bb8338926b0e0c5eb837f1255211e26388468247048c5e1886d17aa0dac72749198d7a03f416c412382460dac5ea8655123229cc4c289351756158438b88570a6225642d28b950f86259e2d38b5092b3048c1b5880a926b048c1b585a1101524ce3888bce8247048c7b6880a8247091c0918aa712662c8448c8a73063e0c344c283570b4e2d4425b8bcf093a37da499c93302a21f9a499c91914e626145bc80fd048e0cfc82c8985123229cc12383571d122a9c18f830d19dd0ff61b383f91eb63c4471d83fc92331cdc3f3c86d17a91f0633e83830dfd1cf635383890f82396a190c67707de175c39e83211d221f9c48c81c292571b2c55347918f22254c1ae8af485e3019401b803500c60bc248dc5d5123519163768644924b0fe40d683f6879301b41e4892c84cf09ac06482668dab20bc0ec88110daa3ae43e5491b8cb2396212cc63904b1244e11e84fc921f13141e9855709b9233e7068da890df) (ReplayFast.packedGroup 6 0x1c9c4714303913a1c9c44f42f1806a00cc01b827d110a004c01a8033006e09f43938880806b07f435f8034845705ec0b38c2c806b00d40fe86cb05e100d61158034857f1bd4334836e84571b2c0fe41eb847a08aa01ac035057e07f41818327115a07ac454833311790c9e00983138e4623540824303857e07f40098534806b07f4365801300c601840e0841b06d63b3c03282bf064e162c3778033006e00e403383030c461eb418980351ade35b461f8d7f04ba17743bc403580ca018c15f832708360dac767801300c20704033858b0606188c3d68313077a00d40198037007233846288dcb1b3e05ec2ee88708627360c1de8dce86071b1c0fe42bf8d7e07f212bc6bb1ec107f6073801311b900560f989688027004c54380e7002a1afc4614015802a3c9c073841b00c201940fe8899116e23dc43c825711160afc157830284af039c0fe82570aea232c47b87371eea1404457425781ce106c0fe889911ee005479388b700c2019437a866911160afc157830310f107f635f8012802b162c073806500c60184033859911d1004e009858b11ca162c39188e28027162c20d806300c201940338013112a21ac31380151e4e223200ac41b1126184c07388990b1e2244019855f002a223c741857f0cd2320404b887e802b184c326803500720e4423d83d302de340a009c01301ce24042c788c710ee17542d5858b006a00e4032806703fa189c3268015117e1ae42ad82570e6e228407e831311660f4c21a890f1a061fdc3488532862719a420d8061006600dc032858108f21d6212bc01310ee039c480858f118e17542d581fd0c9a005445f855b00ca019c2c586270836018401b8039057e221c15783031166160412b8deb0bba3692181c03300722a9a00ac67301ce24042c788c70dd621dc7768e83211622cc3348343086a0c0c44340138836018403282c30d5a004c15882ad00290a76375829c802b00dc43988850cd21cdc7508e83113e22b445e83130f6d004e306857f0b02004c39188bd07a622c2009c60d0aea162c01a8033002a004c01c8c5719ce1c8c4758ee506d205946a4816f10e523ae01c806300ca019c19388eb0c4e37b2306c58b0c1923ae01b80390dae372c2ee8d9e8c1b039c03280670c4e1c8c47b887304ae183436388ea84af00d40198c5d19da06246f840e794ee22ac5708a490b161c4420d8061006a00e4032889311c621cc56e82c304ae1aec5438885117a3dd41e980fd115a339c1dc80e691571c344554ae18e1a1c441c68ae114921c444428737113d2b8612b8a7794921c444588f2715b9095e20d82551d9e2924388887315ba095c54388bc94931c4438488f08bcb08f42f248c58ab63aa2444cce518aa05ec6b94883858e239a3bcc8890b16220a396c85d0f45106e20d87090e2223c420d87110e261cb479388d08e5b162c20d87110ef200d400a801300722b7447188b107a61cb44428a7714921cdc3348873113e1bd407e8575118a05940ab8cc28e5b1de420d871111622b74030806504aa0b1443982578b16238c1e98033007239442b78359012e1cb444f8c6718ee315c1b485750756095c456846511892ab632f8eac8ef3106c3bc871111791de620d87790e122ab23bcc41b0e221de4543841b15bb1c4c4684aad91e21c4420d4a878afe3b9a53bc8ad149222123bcc779083622ae388838c8ef31c3420dc779115629dc3bc88ab0836237646e872711ed239e2ea8ec688371de44558ee70afe106a455c5990d7e14d603180350072019c29a489b99b2311c0b78d3a8a6b1b2429a84ea8f5b1eb4450830d11551eb6188831311351de63d686bf0ef1229681f853c8a0b336c2828d3c8ef3230c556841b0a02229444587790cd223dc1b588af11961bd443c858b11ce018c03085750af623740e081bd150d22be45788790b16239c01a8015002600e429c815702ca330c1e988b70e4e3c9c46e48a59186140443c858b11ce22940318061006a00dc0e98e51116e3c9c46e81c1037a332a1afc35f02ae1d22556c8c300c200cc01c80650836162c39b88e7111621e447b82c50e4e0ad446e8f27116e2a9e1e9809718ad2a1e47b88dd00c200e403388b709820f4c2538d9494fb0da477247ad8f5a29de480872311ed22ee60d8cd102d232fa3d6c7ad0b3222ec39288be8f5b23543d68a738b3204123d6c8d50f5929261b58778947b1c744824a0387a638ba3bcc2430cd241b220dc77912090f1620d83c482bb057414f49f59cee3d94100427184e23ce20fac1f50231268e02d81c092bb130c26e41d783ae268c4ae49eb828e013a226c44d0141268e2aa855f164525760eb89870aa225724bfc4690201255e4bf856712ad15ae2b4856b1635205e05f8816932b0e0450146558c9e19545ef4985844a08124b8c71d15e115c65e3860b17a5158e2b88973133a158c4c4457192e22df42b88bd892e315ac2b28b8a8e0708b407946038e0616ac301493597be24d4540496f838e2f624b5c0df1ffd1fe60e387f88e331c644fd431d863a2f824b3c06d00d61882092c12501e9256611381e8926b074c4fc4933885a1882495c71d1331246e21484be9017202c08248ef8e1a0412476c8d513d114062808878860f0c1c5c347b58f6a16fc2de8e2691ab1c94393838c8f6b36742dc8d988e432a144ce80fd17151c0e38187b517e5))))) (q (q (q (ReplayFast.packedGroup 6 0x34f2447cc450312366205bc0b7011d223661081831a09222e67481711a95221e158837b06923742217cd77085e3332442c1751a71028e02580a287e733dc0b38d5885071b2c1f9412f8c7a0a0a096c12f0259220666e8c4b02de34fa43fc16f18891fbe3358476885f062461e43cb8d0a3c5a175c42f1a2d0a8668d8df305f636da124cdab1c2e1774707422d8fde0412113c3cb0051056611382eb057900c601680310056307a096c12d196604c466741358b4e0562097c135025d06fe1508ec5037d04de32082490486027a096c137026a04b4687413b817e032c65040cd844e08b417640c798ba1a4462c40c18182031c06580c5180d031e62280bf192d030606380cd0182303a097c13b025e32d243ccd750d2235e243bcced0d2233a2439c227045a0ba2438c7270e3a2362435c2b50562268242cc1f50562267a42ac7110ff121164228cf2909b09743124845874633f2421c28b051e3212413c69718f9208634b8d06903f00c47904507988e05d469d421d843a141a3fbc7d50302210a3f7c38d094e128c57f47e9954a0e2c51d47e782e205d460a47d59dbe22ea003c28d000d1f2e7238b728d371a5c34d45358e1a26621eec3dd005106d649e8943128e24fc4a08945094614d2094c12903691a0e2638f150f85156635e8f7e8a2b156428a8e7f1e1516b634185ac829f053c29742538046007412947b7893a20da3d6cb9b1ca22c4a3accfad0eb11d9634387648edf1a1c3b747a9998234dc0bd8c328eff364c2de8e228ef315e4742863f0a951dc66af8d61089e30ca3afc57f0a4a139a39fc4a70e7d1a360b7816919a51036337875e87d7025c3298239086a0fac0ab8811102a1f7c3cb8eb308ae1024346840c808f011c11280748edf02e478b4467896e33da197c4c308ce257208fc157069e047c1974759a096045436088548dcf3be42c2425b84b61b9a3a6c4c7098a274a35cc6b90d7a29e232dc4bd1f1d188e3118c431b0a061c66946238cb605f431147498b52068c1a3473f893a273239ec257103e38ba130c2610bba189201bc0371ede2b7a01bc0371576128c55b47298e521a5c3498d688e53352c3488d4e8dcf36ac12e8c688d6702e481a466586a21992032ca6713b2019456743858d662b94554838514811ace3598a0f07162a22359c389070e2812339c6730b7a16fc70e46739b2216e46c74017802e42840b2406f80e601bc29746658472197c14e435f81fa0d7a19ec641067901f61b4807c8cb71f9c67a464d8a66203a312c62513e21c444f7462b86fe36e2312c9ef0e4e16644f345e18c161782311ccd303023072309c57912a912d60388f4688170b24473420d8cea19bc5224051810a0142074c03d01d2102c78341f5856a0ab450c400d8dce03f425a400990222054759840c800f0834006874f015a001c00481f489c7052c27190ac8c1b0e247ce45c7886a157c29d432f82ae0cba230c61f1d2d0d9e0ab82ce865f219c3df874d065d09162308244812b1c9c5d1403f8e3a2e8a008c03f0022025213fc36704fd035621d892d01aa394c24c458b8cbe1e5c3ef80971c6515ae37587d4899b029c054801d1ed10ff61c886bd0986119a13fc1e507fa091c332827f07f112ee21184ba88a3156c015802d02ae114426681928acf0e0430e454f8f02174a29bc3811f1d04661c58118899b1dcc26287d109991146350869f005600b40ab819308a21dc229ac3ef0cee10dc26387e9090107860eb84ef1759003e00781e081ff003c07f4441801e1102014c00f005101d6007807484bf19f408b411983e6046212dc25f04b631320ffc1ff0dc90abe3598e60823325a474f8f8e8163175435d82c710890276098811880ef01dc05f87430e9e1fbc04e80b1055e12b2104c673041114ce375865a86bf1aec1af45038cae140a12cc62b04b1148637589128a27153c42645018a261ea21c8c5650721039e24e80e689df15542b544ab8cfa1cf2252c6b9121d11162af84ee883f0d3420f43db8cae0f6a01cc445007102561058094892b19bc42c41498292052c372429b86b20a6a235c6b908d51036376840c8413194c104444b8abe112a246c671094911ee374877e88f31af47ca441f8d761d2220dc6eb09290ede1db848c83f300c40fc43e186f21dba117c651095503de007842d045e3afa002c3e1000a073407b82d8880307bc08d43918d7a3e921b7c71311a50d1e31e863f09310c0e41788210f950bc60a584e120ce1b0c29742a1805602fc394424d829e171c370853684631b3c3688e530802107c27341fd80da01ac31241218bee209c240411b81721a1c1c98f1c81cf10cc3388480816f0a3c1468dc4811f328c64d828b1961019e0338bd90ad22672033c5670ae62622032c34d16fe074c32c80650f4e1e5c1188b8680cb2dfc35d812105aa2e243628a9a80c70084012816480c304cc08d4039849a02dc0474037894e1274562403584960a82019c76f1d6a0f7a009ce1f18e6113c70d400f8066003c38e871f0b322342007c00f11e2003c009800f01ce1afc482403381ce23dc0078a3c80271c8c47e400f8836018403282c3006a004c20d8061006600dc01c806705e21cfc031800f03fa0c0c53e86f7115a199c1a384c11162314c2908dd283fb07f400983338e4e0c9e39186bf0209018e009858b00c601840328067119a) (q (ReplayFast.packedGroup 6 0x1ac05d8e4706e616a436286c10ede071c37c84e101ea23321b9cb731c8e019c0cd85a105710dc6520837b15c90ae60e3828d8af21e1a0efc5711799034e63981751ac9023e62f8cef02de3542033c0a5124e068c04780af00ce034c0cd8b7300d602ec72384e103be15e42d480490d8a0a06303876e83bf02bc36286c1053e22741b8408f811e034c493819b03462dcc7f8806b0176233436e80f581ea1b143608bd31476081c14683830809075e5d7815715c9062e1c18a3a81eb1a5444680c6811f019c27087ca80cf034c03389270346066c07a808f0b5103d649381a3206a3a543438f650dea0dca047c6430315019e7f880f509c6034c493819b011e16a42a5863f0862191c37a83410a3e1bd423981d70d8a1b742f58067070a011437f88650efa1c144c18573163d075e23986c50dba1a445e98a3b163e2a941c58012811f3fc407a84e308e6034c0e38b730176068c2cf80d3124e1bd446687490d8a1b0436e8e5f03ae1a440478a3a83af210c38881859752157c58f40f59fe2034c0cd819f030a16a44938b7300da0164723854b0ef218fc3238449088e13b445790210502077c07a8028830b3fc406989270336068c2cf8b7300d602ec72381d7030a071c78f83c709d9061623a84770309075e31e86811ff61bd4362820703ae023c491808f05722ea451d8bd10ac2023a069cb730d7e02ea05fc0bf01a512fe6eb8e0704530e8c6fb41e78452079a1d8c50b076101c60388069097d0ec6581851116210e861d88de7074235da426c5bd11d516be4678da9109a31920e4c1c912b10e562d7839491ef38846d68e0718de098470c4047884e011a478c0e3201923ae2dc8d388a17143c2858b08813b0bd404e48e98b7e359a09dc8611f1d020e041813a870f27b44d8838713751cfe4e3873f13d1239662081771a691df65718b23147e1df45e2406780ce2c92471c70b16e11e1e3c3854a810f15dc04345538cce154a148c70f0521237646e85110a1628ca46eca2d0a1e289a46cc641054523465d48b1f17822ddc7bc883c919b411c4c445e38e2225b21a2c2c9068a178a205c6ed08151ed64b3900c8b6f1be40e345b38e1e2f4a217c5b30f690d6e795895c86970d6c1a5842e897301c425c45b38b6616dc2d78d96838f21540e346f18de23e3a29ac5350719232e4dc8097157106861c68af103422ac2463cae503422aa2461cd011aca05bc6394843964a157c5d7449b964a025c4f643b78aaa15a458b42919662126c5ae428d851a0a44145828f18110a461488c0c851b0edc0b7828d05160a3c647428d99220a346a043b79086337c1468c8687530edc1d48d808cc7198c168451795be0df45e943a9876e0ea428b44d9898a136245fc157048922f656c8a371d0e2a8245dc37d1da922de04b865f053522ce16583791149071e0e38f7091630df41c18a108c1b38d43064475887611d2456c7110e1f1c9c387489f9a9631640b78ce8912b3584637816f19f9223e3938711131122360b787288fdf15bc55645238dd6148a3a0c3571f31048633b81208bd30dfc2f4470f96a6127459242b9857228fc3828a4085731c3c15c471b860a1c3c2ef40e181c212fa15cc71b14a10ade2aa85690aca2c12148c28d189d012634387410091062e3a0854a830b4044457417987060df4505407585720adc03a413f852204fc0bc8cdb02d6331a0bcc18502f232e209fc291031605f409f4291852233440c28cf88523062c6c581671ab906262d48577096d05ce14887ef02e630ac0c48cb882e705dc0b98c1482f705ec4478cd682f722340bd817f18f506360c68179185922466448c1102de324a413c173104d04ee07881648193032409d42bf857e0dc243fce47123513be44f816902ce3062212c425198a13bc69c4425884a13bc0b48c20884b21fc66b41ed85c207b21e3c425078b0f141e3849890ef1b2c102486b90f2031c0bd869490930eec6fe418b831606140b98d3487971b1c36583ca86b70d2c485835b12a114161158ee2816f21e439480b702ce14123f7c849052205b40c18c1288eb19ac3f784df08e921660c38c34904f06240c58c3090431c9c44a42fb85ee0bec6e44697912622446c5469382d205b463d40c7818e1a4c41341d783c2075a34ac8770d262082199c59906651a4634a86970d211f5621484c08c87190c2a546918d2237c234acdef0d2638a22a8c5df10d6154442c450590ee1a5441042918faa141205bc72910f222b40b386931a0d023e05b808f0522379a457c34106e522b66a58ce902ce35d2454c3ad0776372243ccd9b10f106160bf818502da32fa44cc8a91132305c0c08ce2915335c461e8187199911de21d866708ed001e0988006913305ec0be8c529127224c44c8c6d02d23572450c179031a30aa449c16b030a224a44ece5705d110be1ae835913810f7621783dd030605fc60b47f7913a1fdc664422b914208ac0b48c168fef05ec61d44ef82ce05ec61a43dd98b605ec675422788820f7411341d783ae255c4bd4291852236d20f0c4ef03c215cc2b08b14827f05c469e40ef81de04fa003c2f7000d1f9e0a58fdc87530ea470047d59092331c0b48c228b9b1fdc3ea87e70b9a32e2450c22b1975227e617817b197901ce0399004913b059c0b48c249133060c0b68c30912b1c744c34893830230e2448cc4902ea) (ReplayFast.packedGroup 6 0x1afc00c4075898e1792033c37b10bd012e35e8344803323340258067018601d4723806f010e27b405b8bd3058a0ad418a814b0032113406340b78096071c03a81670646030c04389ed00de391c0338bd3058a0ad428281610152028479c846d08d216a4333801f1cce02dc7cd86631265059e061808700ea071c02589ed15ca08e42a6835916fa01bc723806717a60b1415a81610b5216145d781d70cce3d7c6988385102208ac3cb82fe82c32f4c723859f0af621fc24d80a90e1e3162043c1c70cd23dd437a8075038e0cdc061804b00ce021c57283490a9a2df42d48585175e075c80d8f5f14822054759848a810f2f4c2a68b970b3e15ec5a9887f0e1e2c9421984250ca2024422b87db0fca039c1f786c1179901d606181c70096019c295807513da058404381670fda3bb44f68bd3056a210c24d880502e6316c087815d0579059e5cb8baf098e27b45e982b506b22b9411c81d708ed021e5e9859f0aee021c0c4870f093630d43498c4482c32e5c2a685790b062ebc59284c70b8e204440a87970eee3acc20e8a41053e2b940eb848880eb030c0e386690dea14a42958b970af2160c2d48baf164a131c2e388151d663dd45d788e115ca075c1a483e109162aa4520839900e9040e300860481871ba402580670316391c03781670b52030c0e383231eea0b1474a86db062a14142c2846908de11b40508f39003e09447338f9b05a224cc05b8b9316ee29c455287e9147638dc26186bd058e0c3408140c382ce062c0378e470096019c0e3817b058a058478287d50152030c22e80c78dba031a0b0c58502c23be21c2c06f1c8e138c0a58019089a116a19bc7371f59059e0b38eff038d0b0e1c4860d1081059e0c5859f10fe01bc723804b00ce0b0c0e38f7501520b141918505084a1a6c1c983ab02cd0c8e7cd8fac8587062c2cf887f00de391c374804b00ce14240e382c301520b1419184e3029614bc2168f1b0d8a031c5c98b7715be2c7c5e08aa5098615bc165846a8647141421288ad006e1cfc5a78b1f0a2e08e432f8097077a2fd443742c3838e1ba43348f6d0e6e1bd41a18545058616b43888b9316ee2b7c5a7851714e238dc2618f8f05921af4265886285871c4456f8b4f1476145c2188a708317071c0c580c31eea1c441ac89e881871c44061418b838e3bb40c581c700960c8c1c98f7505850c8e0e6829f05871c4458f8a3b02fe27a20e6c36b1f55062e0e38eed031606be3888b9317522b7c0c285171e1901d605c80748317012c1c240a58cde3df2025c04b1306223c025c04b014a1f9c0378e47035a054c033850903162e5c5e98b7d175e3edc2ad8f5f101e205439787d11d66216c1618ae5035e2f642e789ed009a0b1415a889906d220c453a41af835e193c38b81cc85870f840efc6c515510036164800d1f11062e02585a9014a1f9c0378e47035a019c0ef82c30646013416283c31d2a0f742ef818a8647235c0e342c383be02943f38e47035a019c161804d07861b1430b42c3a09a071a0efc04b0b5202943f3806f1c8e06b403383230b0a199c21d81df0fb20b0c7ba804d08921b1419b83a488931c445c943a59132188c2ef87e8866f1b1421d86670a9a054c19b86dd1cce1924106848f10d62ea43f4811683bf077c051834906b226ea0efc32302f73db40b0c34301471c4422e404b814a06ac0d680670a8e167c0b181610a921f9c723850910fe077c5cb8bd316fa2d4c57284c300960f340a180a3069205ec53a86c512aa2aa40268379078505ee16486bd01fa33ec64184db074a12c2051cb7d17b2158c32783530d6a3cbc26b404b8146012c387817a83bf21fc3f38e47038e077c2a9904d0141077e7ea83c302f60df401b417f8f8217cc20e411b8c5e0d9a052c17f038e046c5c98bd3014a0d241ab835903bd02965d484c702a6112456f8f7513d23bb458f8185014a171c1de83ad1022045c3cb863088932ea41be88131dda061208dc1c702fe16a43888b97175e131c08d834906ae0d6457281cd94ea24944f6411b975e06ac0d6815308fe2b947ba89ed0ca60ad42858639046a150c5208811102a3a5408d87df0f2e1ddc224822101e611d44218b250936073471683ad077631d43718c60839b18244f68843164a126c1328459039a17741e685ef178d142e0a984779dda11da23fcbaf11c214a429581531dda210c592853d102220543cb87771d66122c2448a4113da01d634380751ec911de5d788430a7a16ec59244758b0611da0efcadf14e224944f4417f82a6167c0b1817f17a6145c56f80450dfe0d2443087b908fe1b14552417f82c605fc3888ae482ff071c2cf85470a52019c0bf90370892154c388870f02f624bc78f86130d821b7424d81df18f905fe2a381c7035606b4033871108ea290430088870562379c6b988a902fe398c6724475a06a3a12239c37d0c3911765c98bd316ee2ea456f8517043d112640480db02a23f520b3c7a90d1a310c0b38c1c888f333c61f816f1a65031e394887902d2031a218d04f1f1d019e48a86e100cd0e2e32d845c870b1de40e34067834a019a08ccb9317a62a9451d8b4f023238da0dfc03b037d030e1a48ade800f030c00340a593062ea458f856d13d1019e052806686e716bc6e840f59aae33d40b78c6480cf2dcc05d86dd16e602ec35f81a30336019c4938ff116e6))) (q (ReplayFast.packedGroup 6 0xde401941ef83de2efa151c15704bd073e0138597039d08ce5998bbd149e12442638eb50ed102ae1c18994806b0fbc2eb84c71d3221b40638811015608cc4148035055109a608c872f10ce0df47c742118d461a940a1854081470b2405141cf804e16640e782a304d2073e0e782c304222fac5b0890315ea2fc405682d1177d02b61f786770bae131c21b81191022203c3f588290ffa1214240848d038613d427b868f0942184406b85210a461d3c12080ac85a316440134211804e073c161871d0c062bc41a98b5d17ce0fbc33b88f511f21b4c2c88bbb098e158421b881d10da1a0c408880f0e5e1fac41487fd10b612040e1896909ee0abc20b80c5042204cc7dc42c3839e1c243888b5b17ca2bbc01385911772046439788671175087e5a48b3d14460e2410f41cf839e09a4151c03f174d09a638482258e222e820e7c027039e08945b08af50b222efc08c88151d660f843678ab484571cac1bd832b0c8908964b887910b221c745dd856102ae18a41f082078d9e2ac20fec71d16b9073e0138709039d07be3888bb8839f073c3888aee839f1644388837d16b60e2c5dc41af897a04620a5c4c702ae052c08c4161869e0b0a051c0fd0e8d009e00c8045064e260a00cc0450b4e058408285c5008a06bc05185a1072e00643aa8f750d8e07bc342824b0d963e0c0d587a1055238ac72b82211cca21dc162802700da07f474b81cf1dda0f9427541ef8b8a07bc77681ce83df1c8c5c98ba914762d3c5e489e9030a2c7c37586790f86175c11a84031021077e15e8de2814701142d380a2839f1c8c5bb40a3808a028c1938b9281470114051832715bd028e02281cf0146077c26381570d7e04143918aa5169e0f8421b861883bf0c9c5d441cf8d9601120e6c5d5041106be03981618d7e0112051c5a1008901ce08283130bf50116466807302c206bc3338921008a01cc0b081af014607340e78baf13da29d41ab866717a60ad47768b7d01fa16a421d87d9057a077c55482c7061a0b5c5fb904b17f5077e362880a839f10fc2bd854a839b0dac123833e814701140d7816101463bb440540a3808a01cc0b081af014627b45e982b502c629d41ab8667039a2df482c80fd0b5210ec3ec8a41057a338c19a8ce506fe077a0e6c1611dda06ba051c163175e29d41ab836b048e05447448b7d20b22aa407e8bf9058e028a0d7c04512dd05860228b9700e600645e98161175e131c0e38f7513da126c1ac82b5035e29d40e6829f17a627b45928baf086a2e5c263884314821d6c48b8792839b2f4c4f682b506b2126c5928161175e10d4421865111be236c0a9829907be204440a85f50fbe1e5c3bb844508ae10741328e2d032612a452081cf03720eb407e83931d7631c20d7c36907aa06ba0b0cb2517a619440b181c702c227b424d8359056a073453a877910162df4362856f0bce2aa433087410f4e1f7c3cb8e9b083a09a45a98a410466110a0e6c3690d1606be3f082bd18a505860b1836b048e0fe414685d114ea2df42cf835701fa16cc23340c7886e3a2c3e1404580e6071c02280b79f3602960d68754808b071c0398711172629c405b8ba9098e031c5bb8f750ab605843338045035e2a941638381014a1bfa0d7c6c50a7d05862c28f1f11a1031e5d48a711dda3dd40c28b1f13d2171c2fa8811101e04143cb87af083a28ec3628aa50ace1cc42008b4e816f1ba40b187790a7e2ddc36284c30d7a2a941c08741058e1e8c42e862d0fad029643188610cda14ca022c045014a10ec3ec40a3861a0b5a039c161018e028c5be8073175e156c1a4880b03ae2e5c7db86c511662aa2051c073018e0d24051407380e62e5c06381c71dfe2f4c1a4880b164a194405b89ed093608e415a82690f261cac76b81de816f1cdc5be84c3101629d41a486ed0d8a2aa41bc80b680e71124477807306fa1b1438889e9154a3b5c75988691f1e167c5a7407380e6031c0e386c50c2e1cdc33482430886011437f818b10c21c4453881278986012a039c0c700e620cc0c54073838e3bfc0d786c50736030c052823d00e60af436d86ff10ca21842cf87970f7212dc6f1873f06a210240938a8e80e71b1406180c7038e1cdc7b6818b068601cc3dd87a50e2229c43a08aa4835f1c4451d418b8e222dda0c4c3ef0241031e063816082f714ec0b6854282c3410c572411b82ae046a0a5c2c90d62050a063c0c7010d01560ab862f00a9050e37686348233055c1fa4103898e1da2063c349038e1b1477680c7172e2aa459283790232075c0818bae82333bb400c859f0af21de427384e916a616cc25b81430df206ac73181ad0336212464a40c7838e3bb436280c7035e006437c80bb1e3e139c27482df0dca1b042138621044a3adc37a86410c7a167c3bc81ab05461c4408c40c79dda15e40d740bb857e1be205bc2cb0d7a1d0472587a280e73a1c4208a52806b07bc4b44019816e0ccc4c180b7018e05841cb8019066602ec03981050296048c0e682c50d962a9486983110d8e08140bd86850069052e05b8333172616845d484c70a12054c2d3814b169d05ee5528bc91476081c315416789de111a0b0c0b70666169c5a78b930a1216845d484c715be055c0a5c4370a86203c3fe84f507de1b1c5e44103898e00ca063c0b700320ccc2fd81048187040c1b840b78032021e2fa81048033) (q (ReplayFast.packedGroup 6 0x5fc508404b804e073c00480ad0096019c7768e830cd2028c081c72315e5028e38580a280cf16443888ada809702b42bf8e830b22149479380751e3e1be431e86410cd20d0c023804b09d20b7c37286c10c122064033871115a9019e21b83ef03860484412849d1d46019c50540ad8e222b22051cad3158202b44df4067886e1bac26387c30b8e150c0bb89b7039a2af2025cadb141a2ae44658ad713721ba421981cc8013009c2cc81cf004e0434033859100963c9c39b800916ba2e1c1878bbb02ae13e440888150f2e1ddc75989f909122cc2004c3490e6e0b34051867101ca040c0ab84f9086e114440a80091d660f844da816113bd040e1a4878b163a08e415a805481cb2dd45b589d9161a02b626387b681472d3459f8b0113a2156c1f54067809616443888067014602b45c6855b098a11ca056c67b022e19ec39b8f2706920df47c7886510c21ee41958b170eae278a051c7371e4e0df40518b6313a62c0c0ab8f410472157c45b40a39f1e06bc5b740678e6e046a02ac56f048a1022006c8151d661ddc40787a5069e0032025c0670b223c9c05d854d009601545a38b6b172202b4535405580962a040258fb706922e1c08181431775012e051804b14d201545c680ad869e13140a140558d7a0b245a08af902ae0df4215404b80960d241be8f0d14d9012e05184c300aa0df4025813a8147028c59b8b6314c210dc1be811e8147028c10f8a6281470d3c1be8f0d16dd019e03387110b2202b40518b6b174a2e442298a6a81473ed40a5820d01461c8c54140a38dda0d3c0f18157086e156c10880a301c9052e5338b8916ea2cfc1a7814a815b3c9c05d83490a9a02b45a38b6b172229ac3cf8142815b0d247db81a1020605544518a6f015a13e453d88150d9e3acc1f08a5682ab0d247db81030ce20a240a188c9163a194421986c1176a0fbc35e82c90dda132c3dd87730bae03f40fd86a9065e17e43d583cf048208fc00687411232055400841eb87a60d6c28141438d7a0b240ab814309f1040e5a68a5f1602055c16486bd0286040a0d0cfb714ce2dd459f88c10592055c05688a517021b3c13a41278e462e9208cc7231711045e0ab855b06fa045a086c027039e019c2bf810d024e2d745d1807512aa07ac0d089f90d9e2f9c2eb83ef0cee16445dd843702321994408872f166220a41e885f7204a2f7a093c06700ea07ac37e411b96922d0c4e7837d023501565a48b4314ba0df402a410d804e073c2bf80670e2201d44aa81eb0b220434391812683d715fc7418f271e3e1be431e8641008d058605686cf13e5049e3388bbd174a27ec0ab843700120462086c72316bd039608c88151d6623fc05683e117d21b3c55940478a4a139c274810d05be1b9436089670976011c2a740758afe0afc845406780ea03942c88067024e289451c8a2f09f2055c2ad8811101e20543cb87a50eee3acc1a4800d14021cdc79389a90912286a093c1611e4e049c2ad81eb0cf62864458877a843f0d241be8f0c83d70d241be81ea824f28c4510834906fa19ec7c7886510c21ee4093832b13fe3c9c39b8a170eae26820b0ca1d145209a451340678b22039403a81611e4e019a106c21f1699019e106834900ce11c45dd421f96be114c52f420d967e2dac5ba8119102a1cbc759820d1e4e2c32106cb7502ae2cfc33f823d0dda0a4c5bf8e4f0686122a0b0cf270b22039403a81610a9a3c7c106821f0ab615bc58b421f871208f410f8157086e12ac1a4885e843f0e245828b6d06723e3a106c20d16762bdc59c86570692088a106c55b0ade2bea0b0c07501ca16441a48389047a083410f88bf171a0e247c78f0d02c221843dc832b07123e3c432867d162e1d5c3c4421f841a0e2411e821f045508361c4823d041a08cc5818b630866055c255885e84670e247868161160a05fc119422b9682119457c420d87122ce41518b3681cb3c9c07241e38e462ef2072c59100ea08340728711144a28d450d8a4f147228bc24e8fb70d5e143441b84531e52078c4d48a010b92290a072c49504560d24072425f8eb609163cc8e9a84570d24115423394c61cdc4ea422b871208f411586510446238c119870b171e21bc7c784c30d3a1a943b142338e162d2a111c157086a157c16b8222845708ac11981570e16156c1c4823d04be09145a242338e162c62115c70b161108362c8849500ea1c441a480e5144a28d444b8a39015a1b0452340e580ce1944158820d093a08ac41f86990c120394187855f16e9039611587db047a03941e68f1b046611c42818bb284672dd414e8b7e841b2d342388b3e83d7287c7868a2080eb3bb40f583490b2208341c6870d16ba29345d18bbb166210cc1bd8074841b15fc74185251e3e02ec37c86690d8a139c1a182bd09d20b7c37286c1204e018c1068ba3060a0bfa106c8b1041a1bfc43087b9117a0d9c40689a483d73bb42bf81eb0b220c44388872304650a762ea829c80cf08f45808b1d1626055c263843700cd08ce1198ba486230d0c37c41eb8afe3a0c2c885251e3e02ec37c86690d8a0d0c27382bd09d20b7c37286c1204e018c388830505fe2a7c51a81eb17390bfe17f831102ae157c6a64311969a28e455184fd17690bfe5808a93143613f459542d78d3a0842019c15700650b467058c6502ee355a07fcf8701fd0b0e3888a4a8067) (ReplayFast.packedGroup 6 0x19ec3888f550ace3a6440a872f0eee219c0a5815502ba296454880fd1f1e1f041d68a19099e063a0aec15d01fa1b1452a415d9f4e0eb43bd41559eaa3a643978867102a1ddc2b38b0715323e3c04b80ad075a28ac267819082971b144d9414382521c4459e8f5514ba2bf441780ad01fa025c4078a2308961e9412581530e820a9c54a413b82521c4459e8a5d15fa39445aa41298e22273a092c57f0b22007408f871114da04943628aa0824b1d04396853682431c444f140c7818e047c3888bb114da394458b411f8e222dba063c9e31356271431289d513b6127435e80fd03d500763888b488023031c1a18011003a047c072879f0242025c3db8a8117460c1c3e1844b101e02b40a987a5149a1d047c28ab082432c4c52d87c3101e1e943a086c5152503960728b86823f26bc4ef89d90f86203c3d287410d8a26d2076cfa901ca1e7c076811f0f86204440787b71d721e945948a5b0bc21d0459586cf1525047e3d68a6a81db1ae44d789df1396189407e849d03d500761a18b5d14be2c044e88b3f01fa0ad404b844b02a603b47d1801d0a360e4c360868881db03f460b829f057900464f28b4d14de2eec5c888c9163a2dd415a80970d7a03f412f8e9b1f6e01543ee87e30c6e08dc11d86c10fa21e9474887770f362ed42ac8741032609944b484cb079e03b400841138abe074c4418800818f044c012802306021d62058c3e90162060c0b68c2e816334cc0bb8c3e814727945378b1d01462dd2034c1f5139100fe04b8435041100561838420800b009c2cb8004801f07cc1bf82c7061a0a1a002c0270b3200240138121002a01a40ae8393007e001414f815302be2e9c2638b61086e150c40883f713fa2fc43db8b350ffe20a45f886c1120e2fac0e18609001e0c72002cbf1174e2d8454280c7166a0d5c26386eb01622ad4163811f101e1e94441874117c22e2c815857d17e61ac4002411f974e2d8421b84c70a86039e0a9829e816302c43628bf2818f19c421b84c705121bac2af85c7093a1944408880f03ee1f7c3f587a5045e039c241840707da0fbc40b8beb0e9e1b3c3e68ab511061d041ec40b1886e131c7c281530a862044414860f0d9e2faa01fc00900d200540908225053e054c263803f086e150c39788670ffe1b143888537155d01a600a8121001201a40588ba716c210dc52886eb17e224944fe8653046a0c8409d87fe816302c411282c30abe131c01f80c7086e156c2a681250f822184751854302a61c4447989f7170a1ffc08f884b155e07cc3608be4824b1c4459740c7886e0fdc1fc837702a61bc2058c225098e0492034c01502420024013812916c2294433f8ba7086e131c54286eb17e20d5c158806913fa0dd415e8653046a2ff43fa8143018d01a65288bf105622a145d384370a7201a4280855f17162cd43ff8357098e1bac8158be10d8a2ad41bf830d058e02c447387c5101e05ec1df4069848e29445f882b1150a0d5c5d38437098e14e43e18811101e20543f588290fa21e943bb814b166a19ac0aa8b8b00d21c8435e874109b215645f98ab50a120f341c782a702a641640c783ad1a0233947fe85c303560f2467d415597e21ffc8158be1106a04ea0a5cbf101ce1ffc1f7813b8d822faa094c015044a048426380150012009c094813b007e10dc4d38375057a1c445258f4b0f820e0c4308dd11d4606940bd8d708287204410481770a8504ee01f87ff086e091c2af855b098e1bac3888a7f14962e1459787c110c240ac7518bdd0a8602c40a982a7155d04a609084c7002a049601f861d07060b0a01fc71116b500560908009004e00540948709007e07f440e8811101e205439787df0f2e1ebc3bb885b0c060f541a18561055e0a7c0a9839307ee1b4c38e89f917be14541b28b870d421b142928ab1024a23e447a89f902a615845988299012e11142788e2d093e06e41de83bb075a099417e8c7104163aea092c57d0555005609081290e12050c01f81fd0ac22074397885b002a1c64092813a802b005438e8a4c802b07f440e872f10b6204441481250d8a26d400a86c113e5050e00481fd086e158413f83f902a6050c5cd835d055e18cc42b4143903a1cbc42d856106ba0abc38e8bde8277293c3558364824b10dc2b086eb0cba0d94092869f10223a62094c02702421c2401f81290e3a2a02094c56106c61adc0fe881d0e0e2044407872f10521f4442d83610e2e180c327865513f22cc48158307170e25741e690310c12187c0e18be6824b0d9434e8e588243009c090859103dd048e1828a4d1662134c4fc4121804e1c242c8871d177500d637586770069047e1c782510462048c113810b024902b605685c680d32a1435887211716140428684d8803b029c0548199003a094403481288237165c0134009804e165c0044117847210243c985310e56214a086c7231665040e39189f8815b16d420e40a39ca22eca033c71116e9012e62a81771a8d011e3888bbc8013009c2cc800900962bc40138009008e012c37e806715a22b1c56684c70ab6159c3628a8a80cf164456c404b808e00240e7802700961c44081404b9e4e1c445648ac315aa2b3c24e856f0b222b6c75488110fbe1fac117850301ce0f3457383ef0e663c6a023c009039e009c0258af10dfa15fc7418f2700ea3c7c37c863d0c8219a455f8047137a)))) (q (q (ReplayFast.packedGroup 6 0x2044407849d01da1f7c3d28c050b6211520fec1fd12bd082e38889470ace2582103c20702850826328865f13f1031e45580c6840f003405b81ee822f0ad408b420386861bda0fec71112b507ee388897c83ef1c8c4cd41f3932225244a7896309fa25da0f7c1eb0b3206120f5c5ab0b2600120c2c185125626720f1c71d1339072613c83d6826709bc0e440d589660352074c13301d1073e7cd800c839b0da40a141a191e61c7c469419580de0b120c2c7110e12265a0a1c5ab0b26002208bc351022d04360a18185021a02ac504417985ca0c24367820281471384093404f8342028a025c17f023e15440254015802a00da01ac04f0ad200d41d881b8812b04142e2880b06fa2b2a027c89111860fc40278c7f012a35aa09dc2c1085d00d601a856902f1049e09d8ef5032a21342dc812682973bb40a541c38bfe27d20dccd6318e205bc67f4181904e306c0bb8cbe82973c7c792413b8296141c0c0816b186d023e0c3808e821b04ec08641af867a1bda006c00d0d8600342c981a18b4a021e46a808680e723540394185830a0a8468e82f71b7506562df85bd18f205a447441938fee22020c8cd2b195e37fc6e180071bc9063e21285b90b7e226a06ec0db01b9061e0c78175030e32f20c7cc1902e230ba0c2c2a105ea0bcc68a40dd82060a12056c0ad1085014606e8050830737ec6aa817518c504ee145813a828737cc0a18dd081cf31b40738d5c82ff379c6588e011a5a001c6e2417d806e0df4091415f8d2e224c45088e4824304840af41419eca0504057414b9b12052c6ad416d882a05b20bdcd6102ea31ba0aac1551bb105b62088e0e807b00f401d8c8a82c310542078e1082bf0fcc6c340019c0e08a4000415d8252222c422817110b104966fb8d231bae049465441559bf2349465580071b7d052e0b48c6a8287329c68e80071b7504ee1478c988253356467b816f18d1049e0ba8c4481570df40554125800e36f2091c2910b650486090816b02fa3312090cd3902e2335a00eccad003a349a08fc3b70309046e03687b08233382c6fd83a31bb5044e35f88d4821b3cc464e410381b609c480c40e782de33e2027c28f11b900360068599009e028e46a8018809f1afc006401586f20dec50a8a06802312e4027400d8022003400285ab0ff10046006871300090036006801900223a7484580090b22046c7ba8e4f002a003400c80090236004405188ab21163a7437b86f9081a190474481250e2229645328a5507021dea051c8ab06ae003400c801121163a74727811b00123dd437b80a30c821534744812502761c447aa81210ace05545488e511555039602c89a2812b05bc684400f8cf2003a006c7130f661c4c04a800d037a0d5c3938ba3177603945988f0310221e5c7ba89f90246039c2b640e58e261c9c5d188d51dda2e1c1c887fb0f561d040724095812a00340b181bd0e261c9c54083571dfe1de47ba8b31006a2e1c18389f907223ec47d340bb896a013a006c00d012b1c4c04a400d8e261ecc38980bb001a02b41ab88d50e4e2bc45dd82c9098e055c452837901cb1b14558400d8e2602ec77680e50f661c9c5788bbb170e055c006855c81cb3bb42aa856500cf019c5b740bb8e261ecc05d87130e4e2bc45c386ed05920e4407287fb0f561d0410340bb8af202ea07ec0fd15f2129c5a140fd89462c3a076c64d1d5103962d58e37170e175c1fe40ad8ad2155458e40358aca15a4586401d9bb6001c6e04011804e0024002859102363dd41a180111e3e03b47768e830c7a192c00e88ab0296040c0af80e50dd6131c0a185d5021a0e345408b31126a1ac42af80ad123e29345588393006a1b3c5f3401d9dda3c7c2c88f750ebe0f343628119003a0484089811f01fa1c4453440fd8e22049c5cc8a9d0d4e03f208fc4c70e22049c52a811f14b1049e0938a911556157c2e381d30b162042093c567058e0c342af873d164d044e08987111685044e089871114b9044e26386e90e222bf454a811316a9048609481210e222772090c4c70e2227244d9811f8abe159a00ec121003a049c4328eb9023e1c44536411f9c5e047a093c5370e222a8208fc7111761046608c811f024e057435384c714d62e6c07e8a9e82bb050c0ae8a810f6e296a0aec6bb03a638bc40d88230a621eac2e382d51525050e59487b717bd049e3758b5714be2d1c54b85d50d76131c48e411f8dd627444ef89af0c4a272c4da8437098e157c4418744823327945378bb315460b1c07ec30d0e7903b6002801100120d0c013811b014503960938ba2818f04645c340a39e3e16447ba8f27002a028c09d80c70ab6157c3888b06818f3c7c06380e5118a1cbc43388150eee203c3d288110fbe19ec21b86e91f1e1c441d683a7028629643f7876a81cb1c440aa40c78e9a189474c880f0fa2031c38889c9135a03f425240c78e22275a051c01d018e047c2b78711162d0056051801501ca0c3c076401596ae297c58089d11ca22cfa008c011004e00142bf85810a9a00242c88f7502ba058445580e50f3e040c00a8ba30f6e2c4a00ac7c3101e1f4400a810d8f6e043200ac0150719040e08189fa82c3046c00888ab02bf2d7c3918b5c82bb22ac0a5c7c71779004600280270012046c00841438d7a03f423c82db04c60652008c6f30afe16042a683430b223dd400881250286) (q (ReplayFast.packedGroup 6 0x2c5200ec33b1c0e375c094809305c2096c3688386800f0cec00e817b0da20d641c34003801a06940cd833b0286000401385a3002a02ec0d18003003a00f4072800b02360cec00380d909263ffc0a386d105da222c0a080ab00962112003c12f02f63d940614001802a00340d2819b0676050c05d80e50016046c0cf81a30002000c015801d0b3e168c0308775000e0534249827d025e079417083c500fe053c0478585006a1b14055407f83c213b2003c77506760434249827d03ba05e40ad80ab000d018608c800c805702ec015803d92d639d40a382ed020e05ec1ce818680570394005811b0056018401e404b82e2358201ec33b04fa04bc0bd81dd1eca070c03b402b81ca002c08d833b029a124c097817b1eca02ac18b88d48007005400681a503360cec0a180bb01ca002c08d819f034600ac0258003029a124c13e82e10079000e0018f65025e01860868492809702ec19d896b1cea051c1768107007b03d40be81288057005400681a503360cec0a1819f0346167c08c80e50016046c19d877500060534249827d05c206040f080e68007081c06f4001802a06940cd833b028602ec005819f03463e8c41c804b000200f4030807f0192024c0be847d0006371c1758c9d1a8a345c09880be800700ac0018d1b1a16322c10c816f02ee0a3c0df8cb71a4e138409e402b80560e8c6a8402b805605bc0bb83a319de060c65284e109ca149c6fc81611bea1d3c3a9844f01ae1fc40f882b30959024e6fb83a31bad01860d281a303360cec00a8143001620e401e800106960a3403085a90da2024c0554061834a068c0cf819b0676050c00a800b107200f41a5804b00ee02ec0304077861202bc055403d8002012c0d2819b0676050c00588391f4602ec08d819f034600f41a5817b000e0074030c5a300c20cec1a5800b1072046c03b826d012740d437b40778c0e0ffa030c3470ded00f6264803d18ca34746ab8ca701ea374470382d11be600ac06480eb0262138427282191c1205847228e03019e1ce40fc881f0ec201dc70283c101260182000cfa3034a066c19d81430176046c0cf8001011e347407a8e0705a2051c0888585004a167c2ce83fb029e03f470284f31c11023e0a1817b003a167c2c282b701a50006025800d034a066c19d8143001620e47d18015017600041a586f90b0a167c0be815d028e044401182e51c9e07a2000c04b034a066c19d8143001620e47d18015017600040be859f0b0a0adc6ed83a3030500060ae80012029012e00681a503360cec0a1800b10723e8c00a80bb0236067c0d1814d1ffe02f446a86c50096023c055817d051240d404e811f1ab232a46348dd71a4604a412686df20e600ac08880b51c26385c3a7802507ca05b410d80d6813b027408fc203069502761668d59195231a46eb812920e605dc170874f1c2a096c6d5878509ca084c0ed86df0491023e19d808f05c2027436182b90b510276088802507c61b7c2f78373003a23da047c0f5003a2252025c1a511aa1b140cd833b0286002c41c8fa3002a02ec08d81a30b3e11f419d81c70df21bdc72785850c7a40d41e280ab009605ec2dc808f1a8e1dc438d8068811f05c40ba8c1d09c231c2025ce4518ca355c6538dd103ea07c200ac00d034a066c19d8143033e068c2d085a50b4e00640e080150b12161435f804b023e002c41c808e80971afc00588390096027408fc2831ffd027648a800b10723e8c05d811b05da13942cd862706e612fc07e822d0a1e0c2c6fc404b922a02ec02586cb0d8e395c0aa85b90249012e005817e802b002c41c8fa3017605fc00a401d869200da00ac33b0d96027437d90350412012c00e8015023e15440c68dd6813b0d2c04e41c181ca002c08d81c101b2124c7ff810c83830464005827d025e07747b286cb040205fc0e081e18e6e16220e0cfed03c200720bfc6cb029a1afc192401d830605fc1ce801c823325ac73a810d828e0b9a003c223044a05d46a38d0d1922001c6a040df82f2080408640b585c204440128412813b078408c407f80163e8c6328c27181630c462f80eb074601fc04e8c530ece39d406f82bb0ea2051c1449073016a031423e80110251023e7d1808f038205d41ce83af18a907061ce83af1a8d023e7d1808f0446051c0e08227073e350a113c175073e395209ec13d02623492112cc55185230340038c4e844731840ba8d5281572a34055420982b60b92004c57f0df20824004836900190026104851d0b560022104c57f0dea19a437c8efd0a4a1474104858f066625f44ba838d121a262c356820d8baa131c3758343041a25341b486cb126e24744a3420d898e125c365894684131494108407d801a01f400440ab81560822105c6ef030907be2e081ee841328241bc8a12840f077417241ef8b3203b607681ef0aea081c0fdc1fb130103b62cc80ed115603b410381ef0afe1534362820a81db081c10681ef040e0824362899912a616044af857f12e6252c11183430ca21534112825501da1e3a112c953129625cc4af89110e763b5a111ce4f1eda263448882391dae106c3de421f8e2224da104c20704120846455820d8f92266a104c20703de1b142c081fd0a9a15fc104820b8b2e178c262820a841315342bf80b71eea26644b98911129624ec104835501db0c342e182c70d7a10d42cb882f12ca) (ReplayFast.packedGroup 6 0x26646a804a812f1b1404340958d860062046c72701031b0c013403396622bc44cc80331561016e0d6854a8073023401c40518b9603b2021c599005500f613e837280531b0c07740078366016c0cc800d07ee050c00385a500b606644aa81c6800f001c0d1803d00b60664014800d034609dc02182df07560c52021c1a300b60664014827703660ea201ec1b3037a364a014c029012e016c0cc81b31f56068c6c98d8b013600f414b83a0807b0664858866b001a3eac04d809d048602e40d1813f028602040688051109e010c085803d0b4a1b0c27d842f012900f60d18007016216a2014c00d012e016c0cc81b31f5642c43358081036e04fc04c81430136090c2db802b0b4a1a14028803d087a0274014810b01631afc09d409d84f60a540e5409b826a02aa04ccd6502d6382a04bc05b033206cc7d5800d12aa1b140a1807280b7025c02d800d034634f40af82df0776355202dc1b3001a026404b8c7302d2364c0ce8d2d02ea382c16f8e0100b60bbc17b8dc5012e051c04d8e75052a16ac3e986cd000d016e04c809718e605a46c9819d1a5a05d470582df1c020b8c6d78215059a03ac08486d90dae388c712805b01370ee46f34099801a068c0af809705be0e9c0584097834605ca047c6e70b0d01f621181ba802f005c07c88f1203640e203dc59d004d01e62148fe080cf21cc162405780ae06142cc882100af017c01fc03f0e4622ac2cc899a807f00fc37a833300fa017a01fc05f0b32198401f843300ae1c444c686c312f21b044c9860b0311019615e883904421e0202bc49d007f0ccc3888964806b26344c0802f801a00bc4cc809703c500be04e802f006a00344a94035816a155c1e98435098a00d401f86bb048e0194408880f0e5e3ae43e8885b0f9e019c26e82d30bfa015c4ce4065905e02d202bc36b0cd20f9a017c057007e01942ee80790fe600bc586895f00cf13142ad8558805f01e43f987db00ae01942ee803f03a2176c01782c9006a095435d8435013a13142ab845f0ab2129403384d708aa032c169841910f61cd47609069013201ec08e4079813a00fc484872b0a622c344af824f0c72026a032c0650c7201e4298808f161a257c04dc4c50ab61462047c83d013901e601f881b00f21f3c04e4065807e0194262808f12e6055c12787bf0e5e06a2032c065007e206c03c87cf12e61da475a824e80f31e8c1648b0d12be0d3c48c4065807e1cac127895f007e1cac127883d12e500d602b803f0d7617642ea86eb017a019426280bf117222d44e58ac30cb2074c164834d047201e404d8ef104ce086c01a80fb1e9e0b6204dc4c5013500d611c834d03a6196426287390e8600d4135809b88161e5201ac35f006a026a03cc615166100d61a68079087200d205fc5d9017a019401f8851001a244205ec03f0d7600344b9895f1222074c50183db1046054c3cd87ab06aa09cc16a82f91f0a252a02bc057016b00344af40578606027201fca5b00ae00fa033c4c50aae0f4c252813909ad015e2d5865714ce155c1e984351146229c417830303b220f4408880f042e10643ef87d108aa117c25280cb02721cd402b8783105a019c20d84af0a461b5430d4067838a09640ea403f94ea299c2898a5a806b131411c82c9083e0cc43de87bf1d721cbc71784d50a81003e2648003800600fc0e7800f0a5a13fc0a88067072e26644c0895f0dd6194421a8f6d13320be4158894b202e0af448885e913263e6c488894b12760b1c1868355006a371c4c6831f03ce1182033c1af001f0da4006800f12fa266435f8369001a0dac4868937071a1ac403386610b4a262c106897480cf0e341b4800d1d061c94025400f86d200341b58067072e0e4c1c78305127624444a582f9046a003c4c986c103ed019e0338e830c820d02033c369001a017e393804a807f000c01f87111f36017c36286fc80bf0dac006890d126e251c02f829f1251017e18682c7006a1c4c4c58efd009500fe7cd800d00061be42bf801d8e26012a001c01d1f36000c01f801d12da0da41ea8a2b07061cdc15e89d7055a0d640a2403f803a000c2f68b86803b000c006896c80073dd40338711013a0da472780030e222dfa001c05f0baa1c44393801d00ce276404e83691d3a2c34375800312e628bc1ac803e813b00344b940979e4e223a049c7370019023e583808f0e222c32047cb0700cf1c9c047405f80ce017c047c5990039017e3938b6e8087010c7fc405d83de3c7a00bc01701fd016e00b80f680b3005c2494043802e1102014c029002f02f400b87010169005e047809d00b6016402e805f0086005c2d08092811f023c006809d016a0e5c3aa8096817b027407240b5813a024a052c64709310276047809d001a07ac0528142813b023c00681eb1f36050a049c09306de23ea04bc8710341024e393871111c1023e43a8711066621f203fc90d12fa25344c586eb05963b5c36485d50d5a1eec423897480fb17040764061815619ca01cc0850071012e01385a5119900f68588ff9033100de06e8103039100d61aa82731dd2095a00ec01d00571694013401d83162df200ac593002a1b0c08240158e1a16942c983290da2231a003c07d0009000e1b483d4800300340d2819b0676050c00580bb002a0004013859d0b46000c7d18839000e007401b817d0e7e31946ab809702ae))) (q (q (ReplayFast.packedGroup 6 0x747b98068802b005400c802300060074004802b001e0af43428031004a00340038ef920ce00dc80181268047005400c802300620094006801d0002000c02580071df2023c80180a28063003400e800f0b9a033440140198032004e00980238006025400e401980060074027800d000e1afc00c800f0006005415e8289004a38ac00e804b008e13ec2978eed09be1b1480184250b7e008c23e80b90182323401d80b30e9e00c4012800f000638ac15e800d003a1b747f386e103263c6c44e816705d204cc095821d036204b2023c04b001a0074007818f01c6019a00cc0190d7e00ba00cc0150006021c00682df05c600940078003057a0004361801905e21bcc37286c106363adc2cd85a909ca1a1c06a85848033001c0064015802a011c00e800100061c4439380191a6200ac0eb4019802a1c9c388800d000e1534023801d001e000400183ad07760ed401581d713da2b946a282cf1a86194c11c82df053602442824015803a000c0298adf002a0062029c047003a06f438988d51a621afc00e80011f22055c578404780aa016c048804700ae0eac1de83b3001a001c2a6801d00a6055c3ae836680a700040294055801a0074000805506920ef41dc805b008e01740ab805380a6235435f8f9080bb34d46158d3304ba0b746974047801e000c02389e90e261afc4fc405b801e000c15a87110e4e00ac4f6405580aa0ad402bc00315be235438986bf15e101560078003137a1c9c4dd4053801e000400189e1056a2ea2009c0030025011e0078003008e23b201ac00f000600d41824051801e02a405086670109012e00783d701b60c6c7768ef9034e1b943618010805f00bc001872500250036006801c804b003c0294011801e000c008401d803a000c089804a803b0154012400f8006024c0258713012600040288003003a16a40288003111e003a028c6bf00a10156001805e80a3024c0018098803b169439b800d003a2664001888e803b1cdc001800d0039008e00187130245000601187130001008e001807a8003000c03d80010b421c9c4cc40119c8e0652000c5a1037a167c0018051002238f425b81230002361c049805b004631140b188848003004471e800080470d641a489c280233bfc006836d00a206f42cf80030022008c2ce84cd014e02a4080802100da391c1f1812319ae365c6ca84d11055008e008800d0b3e000c091836d037a000c25b8c450e4e18ec4fc401180a200341b6836900ae167c001800b1f46004436281a50336068c02e883900aa02bc03990150046439a039c8950756227a02ec0030b3e048a02bc003009d0146028800c80ab0e6c055830503bd01462bc80068083393c0ff403f877237fa01ac7130db500960018f76801f169c4cc4009810e000e2cc800f11560154039805d000601d429c800880070154039853900ba000c004c00d0069000e01280730a7213242bf80091dd6000a017c0470719009602e802500aa003c0398539005d0096028800909d200240288f27004a165c3ce400f80aa017401f857f001213a400785d3004a015c0a4400f8afe201c007403f808200fc79381fc808307bc03f8073007e015429c805d006a1c4437a8669007e0154039805d0082262c428890c80ff00fc2f18972805f011c37e802e80e7164402a800d03f5011e391804680ab07bc0034047810208440408711010e01fc039800d0e6e001c79389fb0afe15d459982b506b2031c023811700aa2bcc11a836907aa293a03fc07f01031c9c539407f810e165c3888b5e80e701cc2cc87fe80d30e6c055862280cb1c4c182405b9f460a6408084cd024100e63438038807f07bc01f40578d824102017cbbb005e2f7a022c63d11b10106020821f1275010602d89370082015c4988f050089016e49b804100ae24c402f8581008b1c7449c4041926e165402f403f800e0032012c0250846139a007c0070df21de400782be804b001c0878115004a052a003c03f000e073437c403f800e1be41b48f0512aa3c7c01f895b129a262c4868041128e3b5c3de804512c2016c2c6897c80b700fc37a86f906d2001c78f898b12aa243402089470c963c144ad894d1dae1ef402289610b2a266429a82390baa15ac33a86c1131d011611c85d508f616644cc40418df20da437a803f129a255448682391e3e262c2ea8f0512b6192c0208961008a1b2c4cc404586fa21ba020c597000d00fe38880071e0a01044af8597007d01062cc8007800e00ce04080138056021a003c8d50d7e001c37a863f0df20da478286c30d8a1c9c02d8f9100261c4c2638ba280273e443898032800f001c36286cb010d001e04d801309f6011403f801309f60114782800700ca01040de87131b2615a459840658df2004c27d804506d201043898ab106f22bc2020c01309f61c9c022401380260204043401380fe1bd404386f906d23c144aa8013085e3ac425b808d0d66167c1db80ab0efd004e2d58065012e001e4aa86f51e0a0194320863f0c7a1be41b48f1f013a021c361808d0082002c41c80bb1f460edc00382a501560e546f38e230b5201a41e38012800f065c003409d80ca01fe043808d1f5d019637a86410c7a1be41b48f0512aa3c7c36385a10d96169c01585a50d7e12dc027807f085e019400581a307960be439281f280ff142419981b500fe0e3204dc6bf009e) (ReplayFast.packedGroup 5 0x379463881751c120b7c01f401980060044005802f034a1b1435f80010b52009c007883900361b043b78025000e000c008800b001e20e42dc8de280130044001819f005e069436286bf000216a40d1819b000e002c0078839023600647d190c101b23ce400486670042007c01c8fff1f4239dc0558191004600960018027001e00bc35f80648047351c68c8ce51b66327c6f08de31b9200b410782fb018a03a200cc011000600740d2819b004e001c00c801b0b72225200dc011000600bc0d286c50d7e00042d481a3000e002c0078839002d00660088003003a00bc0d286c50d7e00042d481a30336001c005800f107206e400bc0ab002b02bc14080488013036402840078006004408d80e10b4e002400886c50d8200540d2801d00060044007800d000e25fc08d80e10b4e27ac00588390ede02ac01a8404802b066c008c02f0d7e003400880068027007400080030e2602b2008c017002a00440788fc7005e00043c6800d001e004c02082e4802700bc008801501e23f1c0008003002e023c36084e50dee18f43628e4f1df20594044808b0106004c3c6800f0dbe07b481480191d620114055839b00ca377c6d1803d18aa09846f44019835a19cc15480aa802f0054000801101e205940448fc7002600bc3c6800d001e000c3798e6305c61b1437280290d82261400c858509ca17c44b387b50636005a00cc015002203c47e3802f1cc61b9400686c500021e34360898500520b8c0b280890026003c2c18fdd1c5641042cd8463002f06b403b86728023004c0178001002a1e340078003005600440cc8299065a006c026858300d61b143608e47040a06b40578060802300ac00a8011003200dc0d68023002e000400a80b9005e00347b980630f1a0b9c360802480471acc37b4017801a003c06680f2802300ac0178001002a018c3c6800d001e000c37980170d8a008c018803b08521b8436e82e91cae004477684df098201ac04f4011808e000c008807d00de04dc3b64047800612dc038858300f100ee015801700020054031802f0d8a008c018883b0dc200341748e57006e1d940d68647025500de00080030b51008e009801d001e0af401140178056004c0178001002a018c3c6800d001e000c3628017035606b42d48673015600c434380250dca0ba444e871521a202940ac40258d0e003418c90290ede0aa4012864707fe1d9200bc015035a005a018c6c1005d005e01786c50de600ac0008015001e000c36080310e9606ac2d484870c92094c01b86e5002e1c5201bc00d001e0c643818f16806300ac0008003091e16a2015c6c3005d008e055839b00ca222200cc02f001a)) (q (ReplayFast.packedGroup 3 0xccc006800f0001000e001871f0006001c02180050415001e2c980328007001c0058002800f164c00480070017166400587250d7e0e32004c0110b56001400440118e26002a007c593000900060008184800b0004002400d80022152005c00117a100260008996800f00045f84003838e000600680b70056004401786bf003a000c01380070016003c41c811b0002066c0d281a30b521b14004814f1fe211d400980150156009420282f11bcd005600380030022002c007883900290026008802f0d7e000c00085a9034a1b140d1819b000e002c00788390012006400b801d0006051c005811b00b2003c41c800d1ac6) (ReplayFast.packedGroup 0 0x3066600042d5800c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25287 : (runProg 6 (evenMask 217) (s25287,get4 s25287 0) p25287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h111 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25287 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z964,Z5207,Z964,Z964⟩,⟨Z1816,Z6457,Z1816,Z1816⟩,⟨(R u123 Z2647 123),Z7701,(R u123 Z2647 123),(R u123 Z2647 123)⟩⟩,⟨⟨(R u65 Z202 65),Z4162,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,(R Z5414 u120 120),Z1125,Z1125⟩,⟨(R Z1998 u47 47),Z6879,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u117 Z2844 117)⟩,⟨⟨Z462,Z4726,Z462,Z462⟩,⟨(R u123 Z1376 123),Z5662,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2224,Z7141,Z2224,Z2224⟩,(R u123 (R u111 Z3256 111) 123)⟩,⟨⟨Z666,(R Z4882 u78 78),Z666,Z666⟩,⟨(R u32 Z1560 32),Z5782,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2388,Z7440,Z2388,Z2388⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z5260,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z6742,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2715 u120 120),Z7785,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4302,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R Z5484 u120 120),Z1177,Z1177⟩,⟨Z2036,Z6976,Z2036,Z2036⟩,(R u57 Z2918 57)⟩,⟨⟨(R u79 Z520 79),(R Z4776 u78 78),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1443 u96 96),Z5690,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2278,Z7250,Z2278,Z2278⟩,(R u64 Z3281 64)⟩,⟨⟨(R u79 Z739 79),Z5065,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1609 32),(R Z5812 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7502,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z5297,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6783,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z339 4),Z4585,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5529,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z7059,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u68 Z577 68),(R Z4805 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5717,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2320,Z7323,Z2320,Z2320⟩,Z3373⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5113,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1659,(R Z5839 u120 120),Z1659,Z1659⟩,⟨(R u111 Z2481 111),Z7593,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,Z5373,Z1093,Z1093⟩,⟨Z1959,Z6830,Z1959,Z1959⟩,(R u117 Z2784 117)⟩,⟨⟨(R u68 Z378 68),Z4672,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,Z5569,Z1328,Z1328⟩,⟨Z2175,Z7107,Z2175,Z2175⟩,(R u123 Z3088 123)⟩,⟨⟨(R u79 Z640 79),(R (R Z4855 u78 78) u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1518,Z5752,Z1518,Z1518⟩,⟨Z2358,Z7364,Z2358,Z2358⟩,Z3422⟩,⟨⟨Z899,Z5165,Z899,Z899⟩,⟨Z1755,Z5862,Z1755,Z1755⟩,⟨Z2582,Z7653,Z2582,Z2582⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,Z5221,Z970,Z970⟩,⟨(R u4 Z1825 4),Z6718,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z7736,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z4182,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z5424,Z1129,Z1129⟩,⟨Z2007,Z6897,Z2007,Z2007⟩,(R Z2857 u120 120)⟩,⟨⟨Z470,(R Z4751 u78 78),Z470,Z470⟩,⟨(R Z1388 u89 89),Z5669,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2242,Z7163,Z2242,Z2242⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z670,(R Z4888 u78 78),Z670,Z670⟩,⟨Z1568,Z5787,Z1568,Z1568⟩,⟨(R Z2398 u78 78),Z7448,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z5269,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z6755,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z7838,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4354 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,Z5493,Z1181,Z1181⟩,⟨Z2046,Z6995,Z2046,Z2046⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z543,(R (R Z4780 u78 78) u120 120),Z543,Z543⟩,⟨Z1447,Z5697,Z1447,Z1447⟩,⟨Z2282,Z7255,Z2282,Z2282⟩,Z3325⟩,⟨⟨(R u79 Z745 79),Z5072,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1614 32),(R Z5819 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2448 111),Z7522,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5307 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6789,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u4 Z346 4),Z4645,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5541,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z7066,Z2136,Z2136⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u68 Z586 68),(R Z4810 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1503 32),(R Z5728 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2336 111),Z7335,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3380⟩,⟨⟨(R u65 Z843 65),(R Z5134 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5843 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2489 111),Z7634,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R Z5386 u120 120),Z1100,Z1100⟩,⟨Z1965,Z6842,Z1965,Z1965⟩,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z392 1),Z4692,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5577 u120 120),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7112,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z654,(R Z4860 u78 78),Z654,Z654⟩,⟨Z1533,Z5758,Z1533,Z1533⟩,⟨Z2363,Z7386,Z2363,Z2363⟩,Z3428⟩,⟨⟨Z913,(R Z5174 u120 120),Z913,Z913⟩,⟨Z1763,Z5867,Z1763,Z1763⟩,⟨Z2602,Z7658,Z2602,Z2602⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5231 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6727,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z7743,Z2673,Z2673⟩⟩,⟨⟨Z228,Z4222,Z228,Z228⟩,⟨Z1146,(R Z5450 u120 120),Z1146,Z1146⟩,⟨(R u111 Z2012 111),Z6923,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u64 Z2876 64)⟩,⟨⟨(R Z488 u78 78),(R Z4767 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1401 32),Z5677,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2254,Z7192,Z2254,Z2254⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z676,(R Z4895 u78 78),Z676,Z676⟩,⟨Z1592,Z5795,Z1592,Z1592⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7456,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z5277,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6769,Z1871,Z1871⟩,(R u53 Z2729 53)⟩,⟨⟨Z304,(R Z4498 u120 120),Z304,Z304⟩,⟨(R u32 Z1191 32),(R Z5505 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2056,Z7005,Z2056,Z2056⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z554 4),(R Z4787 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R Z5704 u120 120),Z1472,Z1472⟩,⟨Z2291,Z7295,Z2291,Z2291⟩,Z3339⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5095,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1620 32),(R Z5824 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2467,Z7568,Z2467,Z2467⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z5312,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6818,Z1939,Z1939⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z361 68),(R Z4658 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5555 u120 120),Z1302,Z1302⟩,⟨Z2151,Z7072,Z2151,Z2151⟩,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u68 Z592 68),(R Z4824 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1508,Z5735,Z1508,Z1508⟩,⟨Z2350,Z7343,Z2350,Z2350⟩,Z3386⟩,⟨⟨Z879,Z5147,Z879,Z879⟩,⟨Z1724,(R Z5848 u120 120),Z1724,Z1724⟩,⟨Z2498,Z7643,Z2498,Z2498⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4026 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z5399 u120 120),Z1105,Z1105⟩,⟨Z1971,Z6851,Z1971,Z1971⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z418 65),(R Z4714 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1344,(R Z5583 u120 120),Z1344,Z1344⟩,⟨Z2189,Z7119,Z2189,Z2189⟩,Z3183⟩,⟨⟨Z658,(R Z4866 u78 78),Z658,Z658⟩,⟨(R (R Z1549 u78 78) u96 96),Z5765,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2367,Z7424,Z2367,Z2367⟩,Z3451⟩,⟨⟨Z926,Z5182,Z926,Z926⟩,⟨Z1787,(R Z5871 u120 120),Z1787,Z1787⟩,⟨(R (R Z2611 u113 113) u122 122),Z7683,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z5254 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z6737,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2690,Z7770,Z2690,Z2690⟩⟩,⟨⟨Z249,Z4250,Z249,Z249⟩,⟨Z1167,(R Z5469 u120 120),Z1167,Z1167⟩,⟨Z2026,Z6961,Z2026,Z2026⟩,Z2882⟩,⟨⟨(R Z514 u15 15),(R Z4772 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1435,Z5684,Z1435,Z1435⟩,⟨Z2267,Z7229,Z2267,Z2267⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u79 Z734 79),(R (R Z4900 u78 78) u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u79 Z1596 79),(R Z5803 u120 120),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7475,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5291,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z6775,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u79 Z327 79),Z4511,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1211,Z5524,Z1211,Z1211⟩,⟨Z2078,Z7053,Z2078,Z2078⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z561 4),(R Z4797 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z5709,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2295,Z7301,Z2295,Z2295⟩,Z3353⟩,⟨⟨(R u32 Z770 32),Z5107,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5833 u120 120),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2471 64),Z7579,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R Z5359 u120 120),Z1082,Z1082⟩,⟨Z1949,Z6823,Z1949,Z1949⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z371 68),Z4668,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R Z5562 u120 120),Z1313,Z1313⟩,⟨Z2159,Z7077,Z2159,Z2159⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z620 u15 15),(R Z4842 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1514 32),(R Z5747 u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2354,Z7356,Z2354,Z2354⟩,Z3415⟩,⟨⟨Z888,Z5156,Z888,Z888⟩,⟨Z1736,Z5852,Z1736,Z1736⟩,⟨Z2560,Z7647,Z2560,Z2560⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4046 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1118,Z5407,Z1118,Z1118⟩,⟨Z1975,Z6869,Z1975,Z1975⟩,(R u53 Z2819 53)⟩,⟨⟨Z453,(R Z4719 u120 120),Z453,Z453⟩,⟨Z1352,Z5654,Z1352,Z1352⟩,⟨(R u111 Z2220 111),Z7133,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z662,(R Z4875 u78 78),Z662,Z662⟩,⟨(R u32 Z1554 32),Z5771,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2380,Z7432,Z2380,Z2380⟩,Z3469⟩,⟨⟨Z941,(R Z5189 u120 120),Z941,Z941⟩,⟨Z1803,Z6129,Z1803,Z1803⟩,⟨(R Z2635 u59 59),Z7692,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,Z5208,Z966,Z966⟩,⟨Z1817,Z6497,Z1817,Z1817⟩,⟨(R u123 Z2648 123),Z7733,(R u123 Z2648 123),(R u123 Z2648 123)⟩⟩,⟨⟨(R u65 Z206 65),Z4166,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1126,Z5416,Z1126,Z1126⟩,⟨(R Z2001 u47 47),Z6886,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2845 117)⟩,⟨⟨Z464,Z4729,Z464,Z464⟩,⟨(R u123 Z1377 123),Z5663,(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨(R u123 Z2225 123),Z7150,(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R u64 Z3265 64)⟩,⟨⟨Z667,(R (R Z4885 u78 78) u120 120),Z667,Z667⟩,⟨(R u32 Z1562 32),(R Z5783 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2391,Z7442,Z2391,Z2391⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z5264 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z6744,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,Z7787,Z2716,Z2716⟩⟩,⟨⟨(R Z276 u78 78),Z4309,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,Z5487,Z1178,Z1178⟩,⟨Z2038,Z6978,Z2038,Z2038⟩,(R u57 Z2926 57)⟩,⟨⟨Z523,(R Z4777 u78 78),Z523,Z523⟩,⟨Z1444,Z5691,Z1444,Z1444⟩,⟨Z2279,Z7251,Z2279,Z2279⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5066,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u32 Z1611 32),(R Z5813 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7503,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),Z5302,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z6784,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z340 4),Z4586,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5531,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z7060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u68 Z580 68),(R Z4806 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,(R Z5721 u120 120),Z1500,Z1500⟩,⟨(R Z2321 u47 47),Z7332,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3375⟩,⟨⟨(R u1 Z814 1),Z5114,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5840,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2482 111),Z7600,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1095,Z5374,Z1095,Z1095⟩,⟨Z1961,Z6835,Z1961,Z1961⟩,(R u117 Z2785 117)⟩,⟨⟨(R u68 Z379 68),(R Z4678 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1331,Z5570,Z1331,Z1331⟩,⟨Z2177,Z7108,Z2177,Z2177⟩,Z3098⟩,⟨⟨(R u79 Z641 79),(R Z4856 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1519,Z5753,Z1519,Z1519⟩,⟨Z2360,Z7365,Z2360,Z2360⟩,Z3424⟩,⟨⟨Z901,(R Z5168 u120 120),Z901,Z901⟩,⟨Z1760,(R Z5863 u120 120),Z1760,Z1760⟩,⟨Z2585,Z7654,Z2585,Z2585⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z5223,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6721,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z7737,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z218 65),Z4186,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1134,(R Z5427 u120 120),Z1134,Z1134⟩,⟨(R u111 Z2008 111),Z6907,(R u111 Z2008 111),(R u111 Z2008 111)⟩,Z2865⟩,⟨⟨Z476,(R Z4754 u78 78),Z476,Z476⟩,⟨Z1394,Z5670,Z1394,Z1394⟩,⟨Z2243,Z7178,Z2243,Z2243⟩,(R u64 Z3269 64)⟩,⟨⟨Z671,(R (R Z4890 u78 78) u120 120),Z671,Z671⟩,⟨Z1571,Z5788,Z1571,Z1571⟩,⟨(R Z2400 u78 78),Z7449,(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3792,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5273 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z6764,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2725 53)⟩,⟨⟨Z281,Z4358,Z281,Z281⟩,⟨Z1182,(R Z5495 u120 120),Z1182,Z1182⟩,⟨Z2052,Z6996,Z2052,Z2052⟩,(R u57 Z2947 57)⟩,⟨⟨Z546,(R Z4781 u78 78),Z546,Z546⟩,⟨Z1469,Z5701,Z1469,Z1469⟩,⟨Z2284,Z7260,Z2284,Z2284⟩,Z3331⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5080,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5820,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2454,Z7525,Z2454,Z2454⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z5308 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6791,Z1924,Z1924⟩,Z2753⟩,⟨⟨(R u4 Z347 4),Z4646,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5544,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,Z7068,Z2140,Z2140⟩,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u68 Z587 68),(R Z4812 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),Z5729,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7337,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3382⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5137,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5844,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2491,Z7635,Z2491,Z2491⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3982 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z5389,Z1101,Z1101⟩,⟨Z1966,Z6843,Z1966,Z1966⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z398 1),(R Z4694 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u89 89) u122 122),Z5580,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7114,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z655,(R Z4861 u78 78),Z655,Z655⟩,⟨Z1535,Z5760,Z1535,Z1535⟩,⟨Z2364,Z7388,Z2364,Z2364⟩,Z3430⟩,⟨⟨Z914,Z5175,Z914,Z914⟩,⟨Z1764,Z5868,Z1764,Z1764⟩,⟨(R (R Z2607 u113 113) u122 122),Z7663,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z5234,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6732,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,Z7754,Z2677,Z2677⟩⟩,⟨⟨Z242,(R Z4238 u120 120),Z242,Z242⟩,⟨Z1151,Z5453,Z1151,Z1151⟩,⟨Z2013,Z6928,Z2013,Z2013⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z491 u78 78),(R Z4768 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1407 32),Z5679,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2264,Z7205,Z2264,Z2264⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z677,(R Z4897 u78 78),Z677,Z677⟩,⟨(R u79 Z1593 79),(R Z5798 u120 120),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7457,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5282,Z1023,Z1023⟩,⟨(R u53 Z1874 53),Z6770,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2731 53)⟩,⟨⟨(R Z306 u15 15),Z4502,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1195,Z5507,Z1195,Z1195⟩,⟨Z2060,Z7038,Z2060,Z2060⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z555 4),(R Z4789 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z5706,Z1473,Z1473⟩,⟨Z2292,Z7296,Z2292,Z2292⟩,Z3341⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5098 u120 120),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5827,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2468 64),Z7569,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,Z5320,Z1070,Z1070⟩,⟨Z1942,Z6819,Z1942,Z1942⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z365 68),(R Z4660 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,Z5556,Z1305,Z1305⟩,⟨Z2152,Z7073,Z2152,Z2152⟩,Z3052⟩,⟨⟨Z599,(R Z4825 u78 78),Z599,Z599⟩,⟨Z1510,Z5737,Z1510,Z1510⟩,⟨Z2351,Z7344,Z2351,Z2351⟩,Z3390⟩,⟨⟨Z882,Z5148,Z882,Z882⟩,⟨Z1729,(R Z5849 u120 120),Z1729,Z1729⟩,⟨(R Z2506 u128 128),Z7644,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4034 u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,Z5400,Z1108,Z1108⟩,⟨Z1972,Z6852,Z1972,Z1972⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z424 65),(R Z4716 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z5585,Z1346,Z1346⟩,⟨Z2198,Z7122,Z2198,Z2198⟩,Z3204⟩,⟨⟨Z659,(R Z4867 u78 78),Z659,Z659⟩,⟨(R (R Z1550 u78 78) u96 96),Z5766,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2368,Z7425,Z2368,Z2368⟩,Z3454⟩,⟨⟨Z935,Z5186,Z935,Z935⟩,⟨Z1788,Z5872,Z1788,Z1788⟩,⟨Z2613,Z7688,Z2613,Z2613⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5257,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6738,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,Z7772,Z2691,Z2691⟩⟩,⟨⟨Z250,Z4254,Z250,Z250⟩,⟨Z1172,Z5472,Z1172,Z1172⟩,⟨Z2032,Z6967,Z2032,Z2032⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z515 u15 15),(R Z4773 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1436,Z5685,Z1436,Z1436⟩,⟨Z2268,Z7238,Z2268,Z2268⟩,(R u64 Z3278 64)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4902 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R Z1601 u96 96),Z5806,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2438 111),Z7477,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3809,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5294 u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1900 117),Z6777,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2736 53)⟩,⟨⟨Z330,Z4562,Z330,Z330⟩,⟨(R Z1229 u96 96),Z5525,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2079 u120 120),Z7056,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z563 4),(R Z4798 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5711,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2316 u47 47),Z7302,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3355⟩,⟨⟨Z773,Z5108,Z773,Z773⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5834 u120 120),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2472,Z7588,Z2472,Z2472⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,Z5362,Z1087,Z1087⟩,⟨Z1951,Z6825,Z1951,Z1951⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z372 68),Z4669,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1314,Z5565,Z1314,Z1314⟩,⟨Z2160,Z7078,Z2160,Z2160⟩,Z3072⟩,⟨⟨(R Z621 u15 15),(R (R Z4845 u78 78) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1515 32),(R Z5748 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2355,Z7357,Z2355,Z2355⟩,Z3417⟩,⟨⟨Z890,Z5157,Z890,Z890⟩,⟨Z1738,(R Z5857 u120 120),Z1738,Z1738⟩,⟨Z2573,Z7648,Z2573,Z2573⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4047 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1121,Z5411,Z1121,Z1121⟩,⟨Z1976,Z6870,Z1976,Z1976⟩,(R u53 Z2820 53)⟩,⟨⟨Z456,(R Z4720 u120 120),Z456,Z456⟩,⟨Z1358,Z5655,Z1358,Z1358⟩,⟨(R u123 (R u111 Z2221 111) 123),Z7138,(R u123 (R u111 Z2221 111) 123),(R u123 (R u111 Z2221 111) 123)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z663,(R Z4876 u78 78),Z663,Z663⟩,⟨(R u32 Z1555 32),Z5772,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2382,Z7434,Z2382,Z2382⟩,Z3470⟩,⟨⟨Z942,Z5191,Z942,Z942⟩,⟨Z1813,Z6449,Z1813,Z1813⟩,⟨(R Z2639 u59 59),Z7693,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,Z5215,Z967,Z967⟩,⟨Z1818,Z6653,Z1818,Z1818⟩,⟨Z2649,Z7734,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),(R Z4174 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,Z5417,Z1127,Z1127⟩,⟨(R Z2003 u47 47),Z6888,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2847 117)⟩,⟨⟨Z466,Z4730,Z466,Z466⟩,⟨(R u123 Z1385 123),Z5664,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R u123 (R u111 Z2232 111) 123),Z7159,(R u123 (R u111 Z2232 111) 123),(R u123 (R u111 Z2232 111) 123)⟩,(R u64 Z3266 64)⟩,⟨⟨Z668,(R Z4886 u78 78),Z668,Z668⟩,⟨Z1564,(R Z5784 u120 120),Z1564,Z1564⟩,⟨(R Z2396 u78 78),Z7444,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5267,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z6746,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2717 u120 120),Z7792,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z277,Z4310,Z277,Z277⟩,⟨Z1179,(R Z5490 u120 120),Z1179,Z1179⟩,⟨Z2040,Z6982,Z2040,Z2040⟩,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z531 79),(R Z4778 u78 78),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1445 u96 96),Z5692,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2280,Z7252,Z2280,Z2280⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z5069 u120 120),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1612 32),Z5815,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7508,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5303 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z6787,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u4 Z341 4),(R Z4634 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5535,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z7062,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u68 Z581 68),(R Z4808 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),Z5722,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2323 111),Z7333,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3376⟩,⟨⟨(R u1 Z817 1),Z5130,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z5841,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2485 111),Z7601,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1097,(R Z5378 u120 120),Z1097,Z1097⟩,⟨Z1962,Z6839,Z1962,Z1962⟩,(R u117 Z2786 117)⟩,⟨⟨Z387,Z4682,Z387,Z387⟩,⟨(R (R Z1336 u89 89) u122 122),Z5571,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2180,Z7109,Z2180,Z2180⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R Z650 u78 78),(R Z4858 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1520,Z5755,Z1520,Z1520⟩,⟨Z2361,Z7366,Z2361,Z2361⟩,Z3425⟩,⟨⟨Z908,Z5171,Z908,Z908⟩,⟨Z1761,(R Z5864 u120 120),Z1761,Z1761⟩,⟨Z2598,Z7655,Z2598,Z2598⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z5227,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6722,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z7739,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z219 65),Z4206,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,Z5430,Z1135,Z1135⟩,⟨Z2010,Z6917,Z2010,Z2010⟩,Z2869⟩,⟨⟨Z482,(R (R Z4764 u78 78) u120 120),Z482,Z482⟩,⟨(R u32 Z1395 32),Z5671,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2245,Z7179,Z2245,Z2245⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z672,(R Z4893 u78 78),Z672,Z672⟩,⟨Z1590,(R Z5792 u120 120),Z1590,Z1590⟩,⟨(R u111 Z2429 111),Z7454,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5274,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z6767,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2726 53)⟩,⟨⟨(R Z302 u15 15),(R Z4406 u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 Z1184 32),(R Z5503 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2053,Z6997,Z2053,Z2053⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z548 4),(R Z4782 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z5702 u120 120),Z1470,Z1470⟩,⟨Z2289,Z7261,Z2289,Z2289⟩,Z3333⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5084 u120 120),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5821,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2465,Z7533,Z2465,Z2465⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z5309 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z6800,Z1935,Z1935⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z352 4),Z4650,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R Z5547 u120 120),Z1288,Z1288⟩,⟨Z2147,Z7070,Z2147,Z2147⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u68 Z589 68),(R (R Z4822 u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,Z5731,Z1505,Z1505⟩,⟨Z2348,Z7339,Z2348,Z2348⟩,Z3384⟩,⟨⟨Z864,Z5141,Z864,Z864⟩,⟨Z1712,Z5846,Z1712,Z1712⟩,⟨Z2493,Z7639,Z2493,Z2493⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3984 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1102,(R Z5393 u120 120),Z1102,Z1102⟩,⟨Z1968,Z6844,Z1968,Z1968⟩,(R u53 Z2807 53)⟩,⟨⟨(R u1 Z404 1),(R Z4710 u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1340 u122 122),(R Z5581 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7116,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z656,(R (R Z4864 u78 78) u120 120),Z656,Z656⟩,⟨Z1544,Z5762,Z1544,Z1544⟩,⟨Z2365,Z7400,Z2365,Z2365⟩,Z3441⟩,⟨⟨Z916,Z5177,Z916,Z916⟩,⟨Z1776,(R Z5869 u120 120),Z1776,Z1776⟩,⟨(R (R Z2608 u113 113) u122 122),Z7665,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5247,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6733,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,Z7755,Z2678,Z2678⟩⟩,⟨⟨Z243,Z4242,Z243,Z243⟩,⟨Z1161,(R Z5460 u120 120),Z1161,Z1161⟩,⟨(R u111 Z2021 111),Z6937,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z2878⟩,⟨⟨(R Z492 u78 78),(R Z4769 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1418,Z5680,Z1418,Z1418⟩,⟨Z2265,Z7217,Z2265,Z2265⟩,(R u64 Z3275 64)⟩,⟨⟨Z678,(R (R Z4898 u78 78) u120 120),Z678,Z678⟩,⟨Z1594,Z5799,Z1594,Z1594⟩,⟨(R u111 Z2435 111),Z7462,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z5284,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z6773,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2732 53)⟩,⟨⟨(R Z307 u15 15),Z4509,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u32 Z1197 32),Z5508,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2065,Z7042,Z2065,Z2065⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z557 4),(R Z4792 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,Z5707,Z1476,Z1476⟩,⟨Z2293,Z7297,Z2293,Z2293⟩,Z3351⟩,⟨⟨(R u79 Z752 79),Z5101,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5831,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2469,Z7574,Z2469,Z2469⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R Z5323 u120 120),Z1076,Z1076⟩,⟨Z1945,Z6820,Z1945,Z1945⟩,(R u53 Z2758 53)⟩,⟨⟨(R u68 Z366 68),Z4662,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,Z5558,Z1310,Z1310⟩,⟨Z2154,Z7075,Z2154,Z2154⟩,(R u64 Z3069 64)⟩,⟨⟨Z605,(R Z4839 u78 78),Z605,Z605⟩,⟨(R u32 Z1511 32),(R Z5739 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2352,Z7349,Z2352,Z2352⟩,Z3412⟩,⟨⟨Z885,Z5149,Z885,Z885⟩,⟨Z1734,Z5850,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7645,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4036 u78 78) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,Z5402,Z1114,Z1114⟩,⟨Z1973,Z6854,Z1973,Z1973⟩,(R u53 Z2817 53)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4717 u120 120),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1347,Z5586,Z1347,Z1347⟩,⟨(R (R Z2210 u47 47) u59 59),Z7128,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z660,(R (R Z4872 u78 78) u120 120),Z660,Z660⟩,⟨(R (R Z1552 u78 78) u96 96),Z5767,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2377,Z7428,Z2377,Z2377⟩,Z3456⟩,⟨⟨Z938,(R Z5187 u120 120),Z938,Z938⟩,⟨Z1789,Z5969,Z1789,Z1789⟩,⟨Z2623,Z7689,Z2623,Z2623⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z5258,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z6739,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,Z7782,Z2692,Z2692⟩⟩,⟨⟨Z251,Z4286,Z251,Z251⟩,⟨Z1174,(R Z5477 u120 120),Z1174,Z1174⟩,⟨Z2033,Z6972,Z2033,Z2033⟩,(R u57 Z2916 57)⟩,⟨⟨Z517,(R Z4774 u78 78),Z517,Z517⟩,⟨(R Z1441 u96 96),Z5686,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2269,Z7248,Z2269,Z2269⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u79 Z736 79),(R Z4903 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1607 32),Z5810,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7479,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z5295,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z6781,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2737 117)⟩,⟨⟨Z334,(R Z4574 u120 120),Z334,Z334⟩,⟨(R (R Z1230 u96 96) u120 120),Z5526,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2080 u120 120),Z7057,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z566 4),(R Z4802 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1497 u125 125),(R Z5713 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2318 u47 47),Z7303,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3357⟩,⟨⟨(R u32 Z774 32),(R Z5111 u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5836,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u64 Z2473 64),Z7591,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z5369 u120 120),Z1088,Z1088⟩,⟨Z1954,Z6827,Z1954,Z1954⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z373 68),Z4670,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,Z5567,Z1325,Z1325⟩,⟨Z2161,Z7080,Z2161,Z2161⟩,(R u123 Z3086 123)⟩,⟨⟨(R u79 Z637 79),(R Z4847 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1516 32),(R Z5749 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2356,Z7358,Z2356,Z2356⟩,Z3418⟩,⟨⟨Z895,(R Z5161 u120 120),Z895,Z895⟩,⟨Z1743,(R Z5858 u120 120),Z1743,Z1743⟩,⟨Z2576,Z7650,Z2576,Z2576⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4048 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1123,(R Z5412 u120 120),Z1123,Z1123⟩,⟨Z1977,Z6872,Z1977,Z1977⟩,(R u53 Z2821 53)⟩,⟨⟨Z459,Z4722,Z459,Z459⟩,⟨(R Z1363 u59 59),(R Z5659 u120 120),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u111 Z2222 111),Z7139,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3211⟩,⟨⟨Z664,(R (R Z4879 u78 78) u120 120),Z664,Z664⟩,⟨(R u32 Z1557 32),Z5773,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2385,Z7435,Z2385,Z2385⟩,Z3471⟩,⟨⟨Z954,Z5192,Z954,Z954⟩,⟨Z1814,Z6453,Z1814,Z1814⟩,⟨Z2645,Z7699,Z2645,Z2645⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,(R Z5218 u120 120),Z968,Z968⟩,⟨(R u4 Z1822 4),Z6716,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u123 Z2659 123),Z7735,(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R u65 Z208 65),Z4178,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,Z5421,Z1128,Z1128⟩,⟨(R u111 Z2005 111),Z6892,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u117 Z2848 117)⟩,⟨⟨Z469,Z4732,Z469,Z469⟩,⟨(R u123 Z1387 123),(R Z5668 u120 120),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R u111 Z2233 111),Z7161,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 Z3267 64)⟩,⟨⟨Z669,(R Z4887 u78 78),Z669,Z669⟩,⟨Z1566,(R Z5785 u120 120),Z1566,Z1566⟩,⟨(R Z2397 u78 78),Z7447,(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z5268,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z6754,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2718 u120 120),Z7833,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4311,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,Z5491,Z1180,Z1180⟩,⟨Z2044,Z6992,Z2044,Z2044⟩,(R u57 Z2928 57)⟩,⟨⟨Z535,(R Z4779 u78 78),Z535,Z535⟩,⟨(R Z1446 u96 96),(R Z5694 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2281,Z7253,Z2281,Z2281⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5071,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5816,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7512,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z5306,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6788,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z345 4),Z4638,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5538 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z7064,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u68 Z583 68),(R (R Z4809 u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1502 32),Z5724,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2325 111),Z7334,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3378⟩,⟨⟨(R u65 Z840 65),Z5131,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5842,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2487 111),Z7633,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,Z5381,Z1098,Z1098⟩,⟨Z1963,Z6840,Z1963,Z1963⟩,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z389 1),Z4690,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1337 u89 89) u122 122),Z5576,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7110,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z653,(R Z4859 u78 78),Z653,Z653⟩,⟨Z1531,(R Z5757 u120 120),Z1531,Z1531⟩,⟨Z2362,Z7383,Z2362,Z2362⟩,Z3427⟩,⟨⟨Z911,Z5172,Z911,Z911⟩,⟨Z1762,(R Z5865 u120 120),Z1762,Z1762⟩,⟨Z2599,Z7656,Z2599,Z2599⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z5228,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z6725,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,Z7742,Z2671,Z2671⟩⟩,⟨⟨Z225,Z4214,Z225,Z225⟩,⟨Z1137,Z5447,Z1137,Z1137⟩,⟨(R u111 Z2011 111),Z6919,(R u111 Z2011 111),(R u111 Z2011 111)⟩,Z2871⟩,⟨⟨(R Z487 u78 78),(R Z4766 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1398,(R Z5676 u120 120),Z1398,Z1398⟩,⟨Z2248,Z7191,Z2248,Z2248⟩,(R u64 Z3272 64)⟩,⟨⟨Z675,(R (R Z4894 u78 78) u120 120),Z675,Z675⟩,⟨(R u79 Z1591 79),Z5793,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2430 111),Z7455,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z5276,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,Z6768,Z1865,Z1865⟩,(R u53 Z2728 53)⟩,⟨⟨(R Z303 u15 15),Z4418,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1186,(R Z5504 u120 120),Z1186,Z1186⟩,⟨Z2055,Z7004,Z2055,Z2055⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z551 4),(R Z4783 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R Z5703 u120 120),Z1471,Z1471⟩,⟨Z2290,Z7293,Z2290,Z2290⟩,Z3337⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5087,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1617 32),Z5822,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2466 64),Z7535,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5311,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6809,Z1937,Z1937⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z353 4),Z4652,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,Z5550,Z1296,Z1296⟩,⟨Z2149,Z7071,Z2149,Z2149⟩,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u68 Z590 68),(R Z4823 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1506,(R Z5734 u120 120),Z1506,Z1506⟩,⟨Z2349,Z7341,Z2349,Z2349⟩,Z3385⟩,⟨⟨Z875,(R Z5144 u120 120),Z875,Z875⟩,⟨Z1717,(R Z5847 u120 120),Z1717,Z1717⟩,⟨Z2495,Z7641,Z2495,Z2495⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4021 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,Z5396,Z1103,Z1103⟩,⟨Z1970,Z6850,Z1970,Z1970⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z415 65),(R Z4712 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5582 u120 120),Z1341,Z1341⟩,⟨(R Z2188 u122 122),Z7118,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3158⟩,⟨⟨Z657,(R Z4865 u78 78),Z657,Z657⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5764 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2366,Z7423,Z2366,Z2366⟩,Z3445⟩,⟨⟨Z917,(R Z5179 u120 120),Z917,Z917⟩,⟨Z1782,(R Z5870 u120 120),Z1782,Z1782⟩,⟨(R (R Z2610 u113 113) u122 122),Z7674,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5250,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z6736,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,Z7757,Z2684,Z2684⟩⟩,⟨⟨Z248,Z4249,Z248,Z248⟩,⟨Z1165,Z5463,Z1165,Z1165⟩,⟨Z2022,Z6940,Z2022,Z2022⟩,(R u64 Z2879 64)⟩,⟨⟨Z493,(R Z4770 u78 78),Z493,Z493⟩,⟨Z1424,(R Z5683 u120 120),Z1424,Z1424⟩,⟨Z2266,Z7228,Z2266,Z2266⟩,(R u64 Z3276 64)⟩,⟨⟨(R u79 Z733 79),(R (R Z4899 u78 78) u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u79 Z1595 79),Z5801,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7474,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),(R Z5288 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1885 53),Z6774,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2734 53)⟩,⟨⟨Z323,Z4510,Z323,Z323⟩,⟨Z1209,Z5521,Z1209,Z1209⟩,⟨(R Z2077 u120 120),Z7043,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4795 u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,Z5708,Z1481,Z1481⟩,⟨Z2294,Z7298,Z2294,Z2294⟩,Z3352⟩,⟨⟨Z758,Z5103,Z758,Z758⟩,⟨(R u32 Z1623 32),(R Z5832 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2470 64),Z7578,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1077,Z5326,Z1077,Z1077⟩,⟨Z1948,Z6821,Z1948,Z1948⟩,(R u53 Z2759 53)⟩,⟨⟨(R u68 Z367 68),Z4664,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,Z5560,Z1311,Z1311⟩,⟨Z2157,Z7076,Z2157,Z2157⟩,(R u64 Z3070 64)⟩,⟨⟨Z609,(R Z4841 u78 78),Z609,Z609⟩,⟨(R u32 Z1512 32),Z5742,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2353,Z7353,Z2353,Z2353⟩,Z3413⟩,⟨⟨Z887,(R Z5153 u120 120),Z887,Z887⟩,⟨Z1735,Z5851,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7646,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4038 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,(R Z5404 u120 120),Z1116,Z1116⟩,⟨Z1974,Z6859,Z1974,Z1974⟩,(R u53 Z2818 53)⟩,⟨⟨Z440,(R Z4718 u120 120),Z440,Z440⟩,⟨Z1349,Z5653,Z1349,Z1349⟩,⟨(R (R Z2215 u47 47) u59 59),Z7131,(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z661,(R Z4873 u78 78),Z661,Z661⟩,⟨Z1553,(R Z5770 u120 120),Z1553,Z1553⟩,⟨Z2379,Z7430,Z2379,Z2379⟩,Z3458⟩,⟨⟨Z940,(R Z5188 u120 120),Z940,Z940⟩,⟨Z1790,Z6121,Z1790,Z1790⟩,⟨(R Z2634 u59 59),Z7691,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5259,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z6740,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2694,Z7783,Z2694,Z2694⟩⟩,⟨⟨Z254,(R Z4298 u120 120),Z254,Z254⟩,⟨Z1176,Z5480,Z1176,Z1176⟩,⟨Z2034,Z6973,Z2034,Z2034⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z518 u15 15),(R Z4775 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1442 u96 96),(R Z5689 u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2275,Z7249,Z2275,Z2275⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5061,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u32 Z1608 32),(R Z5811 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7501,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3826,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),Z5296,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),Z6782,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z335 4),Z4578,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1231 u120 120),(R Z5528 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2081 u120 120),Z7058,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u68 Z574 68),(R Z4804 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5716,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2319 u47 47),Z7305,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3359⟩,⟨⟨(R Z780 u15 15),Z5112,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u32 Z1627 32),Z5837,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u64 Z2474 64),Z7592,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,Z5372,Z1090,Z1090⟩,⟨Z1957,Z6829,Z1957,Z1957⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z377 68),Z4671,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R Z5568 u120 120),Z1326,Z1326⟩,⟨Z2173,Z7098,Z2173,Z2173⟩,(R u123 Z3087 123)⟩,⟨⟨(R u79 Z639 79),(R Z4848 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1517,Z5751,Z1517,Z1517⟩,⟨Z2357,Z7362,Z2357,Z2357⟩,Z3420⟩,⟨⟨Z897,Z5164,Z897,Z897⟩,⟨Z1744,(R Z5859 u120 120),Z1744,Z1744⟩,⟨Z2581,Z7652,Z2581,Z2581⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4122,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,(R Z5413 u120 120),Z1124,Z1124⟩,⟨Z1984,Z6874,Z1984,Z1984⟩,(R u53 Z2822 53)⟩,⟨⟨Z461,Z4725,Z461,Z461⟩,⟨Z1375,Z5660,Z1375,Z1375⟩,⟨(R u123 Z2223 123),Z7140,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z665,(R Z4881 u78 78),Z665,Z665⟩,⟨(R u32 Z1558 32),Z5778,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2386,Z7436,Z2386,Z2386⟩,Z3472⟩,⟨⟨Z956,Z5200,Z956,Z956⟩,⟨Z1815,Z6455,Z1815,Z1815⟩,⟨Z2646,Z7700,Z2646,Z2646⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25287 ok25287)
