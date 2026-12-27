import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s34266 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13872496543863466164312) (lf 548869) (lf 548869)) (node (lf 88521357615247) (lf 12080701492) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091053) (lf 139654620758136) (lf 16980091053) (lf 16980091053)) (node (lf 122610379350171) (lf 8560289127390813863950) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1812045835) (lf 3293453) (lf 1812045835) (lf 1812045835)) (node (lf 10847144904496058220550) (lf 1035953267681312868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 1022439171136667668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 8560145018799807512602) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 11879669903) (lf 9372080991117006307372) (lf 11879669903) (lf 11879669903)) (node (lf 114912858300615) (lf 1022435873809694758) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 8191327249606954909756) (lf 1859755) (lf 1859755))) (node (node (lf 10404369013426501148690) (lf 3457387) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16443154597) (lf 116562057658446) (lf 16443154597) (lf 16443154597)) (node (lf 119311307415701) (lf 8559928838321111941132) (lf 119311307415701) (lf 119311307415701)) (lf 811091))) (node (node (node (lf 1204363) (lf 2056411) (lf 1204363) (lf 1204363)) (node (lf 122608365592727) (lf 12483354682) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325175) (lf 1022398488668962828) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 7969840197942238478356) (lf 16980353243) (lf 16980353243))) (node (node (lf 1206988890464952324) (lf 3227927) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 7046766631) (lf 100066161770526) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1044959918186889238) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 8191201133424225517600) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14295408787) (lf 3178833) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 882808887701962812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 8560289163674697580624) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805797013) (lf 3473785) (lf 10805797013) (lf 10805797013)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 7231916387398939181068) (lf 52232641372183) (lf 52232641372183)) (lf 1859763))) (node (node (node (lf 122887) (lf 8523735103) (lf 122887) (lf 122887)) (node (lf 1319071) (lf 981901275925528660) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 1044959917515800588) (lf 1564849) (lf 1564849)) (node (lf 12913148743045081579550) (lf 8191075027137100775446) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 10671480971) (lf 3162407) (lf 10671480971) (lf 10671480971)) (node (lf 3959791659) (lf 139648580960286) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 1022408385615937568) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 8117423166527531106340) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 118209782145171) (lf 3277145) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174686377) (lf 117659958689846) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 1022431477373730878) (lf 6107603027) (lf 6107603027)) (lf 1974511)) (node (node (lf 12684796045) (lf 3309953) (lf 12684796045) (lf 12684796045)) (node (lf 1116992775226982552) (lf 9150666041026793046100) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 9076798002144061571222) (lf 5682272792713718054926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712114389))) (node (node (node (lf 598041) (lf 3227907) (lf 598041) (lf 598041)) (node (lf 88255274378863047984037892) (lf 1144034161046044762) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 1022439170734014478) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 8117540252421261557782) (lf 827491) (lf 827491))) (node (node (lf 10805715087) (lf 3473717) (lf 10805715087) (lf 10805715087)) (node (lf 33538124849165) (lf 9371873825534146887724) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472298791108) (lf 846766896543399972) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 909387) (lf 8191291214212866113584) (lf 909387) (lf 909387))) (node (node (lf 1253527) (lf 3457381) (lf 1253527) (lf 1253527)) (node (lf 12550824099) (lf 8412670162993851039802) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076883) (lf 1044959921408114758) (lf 51133264076883) (lf 51133264076883)) (lf 132507057660081)) (node (node (lf 34636831121431) (lf 11543085061) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064504365) (lf 139652607492186) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117012018962530456) (lf 8560009904213916385294) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 7986798679)))) (node (node (node (node (lf 286731) (lf 136905641238745) (lf 286731) (lf 286731)) (node (lf 122606352326807) (lf 981884783251111990) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091053) (lf 9371981942711529554020) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 8560009907512451268628) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 10403029131) (lf 3244303) (lf 10403029131) (lf 10403029131)) (node (lf 11342766243) (lf 1144039658738401380) (lf 11342766243) (lf 11342766243)) (node (lf 118211393151171) (lf 1022405086409916438) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003056068993060733092) (lf 8191327230915257237530) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161207443) (lf 3260741) (lf 14161207443) (lf 14161207443)) (node (lf 16040468623) (lf 7822257255745224917044) (lf 16040468623) (lf 16040468623)) (node (lf 114912858267791) (lf 846773493613166640) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 7969885257028256448574) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550660251) (lf 3482023) (lf 12550660251) (lf 12550660251)) (node (lf 34638307680295) (lf 119860592590926) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 7674512144379207122956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023669))) (node (node (node (lf 1597587) (lf 8389566557) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104918) (lf 1144016568389681157) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 1022407284762116108) (lf 12819325111) (lf 12819325111)) (node (lf 2072797) (lf 8117423157731438084116) (lf 2072797) (lf 2072797))) (node (node (lf 11611021453) (lf 3162395) (lf 11611021453) (lf 11611021453)) (node (lf 11342766245) (lf 9371873817837565493278) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1022413882771505178) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498665) (lf 8560145022098342395936) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14295670933) (lf 3293521) (lf 14295670933) (lf 14295670933)) (node (lf 1369155862660481040) (lf 139650057355316) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1513254010252492816) (lf 936852083230507068) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16980484269)) (node (node (lf 10403094669) (lf 3391869) (lf 10403094669) (lf 10403094669)) (node (lf 1499305) (lf 8412697198885266473044) (lf 1499305) (lf 1499305)) (node (lf 122610110882003) (lf 8560081960708442816524) (lf 122610110882003) (lf 122610110882003)) (lf 8389599349))) (node (node (node (lf 1171591) (lf 1148555360443678910) (lf 1171591) (lf 1171591)) (node (lf 11208532131) (lf 1026937272199315540) (lf 11208532131) (lf 11208532131)) (node (lf 1548449) (lf 1022405085873045518) (lf 1548449) (lf 1548449)) (node (lf 140202699612367) (lf 7674638250666331865110) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 98967589650476) (lf 11611234467) (lf 11611234467)) (node (lf 14027415749) (lf 1022420480244023328) (lf 14027415749) (lf 14027415749)) (node (lf 1117024664621465828) (lf 7674701309857208188966) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7896026202252887867526) (lf 3440987) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1044959920871243838) (lf 6107586627) (lf 6107586627)) (lf 17114718415)) (node (node (lf 846764701211852940) (lf 954849991347306526) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 32439015923739) (lf 125358687682646) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 7010438366023221690382) (lf 1777753) (lf 1777753)) (lf 16980549813))) (node (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910645915652) (lf 1022405086275698708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876195) (lf 7010483408616565243930) (lf 1876195) (lf 1876195))) (node (node (lf 11879456909) (lf 3506487) (lf 11879456909) (lf 11879456909)) (node (lf 103915460059301) (lf 117659287601196) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970471896088716) (lf 1022425978070679588) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 614443) (lf 7969849227131725791292) (lf 614443) (lf 614443))) (node (node (lf 14563877013) (lf 3424615) (lf 14563877013) (lf 14563877013)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076869) (lf 1044959922079203408) (lf 51133264076869) (lf 51133264076869)) (lf 8892402629997261095088)) (node (node (lf 52231030448159) (lf 1026915281966759980) (lf 52231030448159) (lf 52231030448159)) (node (lf 1423205656064065580) (lf 131956697071716) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 52233044189211) (lf 8117360104038119899150) (lf 52233044189211) (lf 52233044189211)) (lf 16712130791)))) (node (node (node (node (lf 1138821) (lf 1121531563521933528) (lf 1138821) (lf 1138821)) (node (lf 87421577519247) (lf 1080963975053443126) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 9298240003512342544486) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 7231916391796985692180) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3178773) (lf 11476787339) (lf 11476787339)) (node (lf 12282290339) (lf 1144040758115811430) (lf 12282290339) (lf 12282290339)) (node (lf 963883583311200390) (lf 846759199962005526) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563847118798886) (lf 8560027928508030550048) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (node (lf 16040386703) (lf 113261777895476) (lf 16040386703) (lf 16040386703)) (node (lf 122609439695047) (lf 1022425978875985968) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194605) (lf 8117540274411494113342) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550627467) (lf 3473779) (lf 12550627467) (lf 12550627467)) (node (lf 11437512784544503578646) (lf 138552290541646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 6493947545257412608012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007219))) (node (node (node (lf 172037) (lf 114852565098911132447113276) (lf 172037) (lf 172037)) (node (lf 1318945) (lf 13825515598) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1022420478901846028) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938719) (lf 8560289130689348747284) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9961376916589078724614) (lf 3211553) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879653541) (lf 117658348077086) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1022425977399590938) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 8560226086891635212320) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 84022336846697872777953286) (lf 3359063) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450153) (lf 9372026952319524274228) (lf 1450153) (lf 1450153)) (node (lf 1513271052884049936) (lf 990895278759051324) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 8523751535)) (node (node (lf 14832328845) (lf 3506557) (lf 14832328845) (lf 14832328845)) (node (lf 16711606425) (lf 136353669906516) (lf 16711606425) (lf 16711606425)) (node (lf 122610110881943) (lf 8191201122429109239820) (lf 122610110881943) (lf 122610110881943)) (lf 8389566565))) (node (node (node (lf 139271) (lf 8523849849) (lf 139271) (lf 139271)) (node (lf 12013854883) (lf 14362386518) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 1130500273023090702) (lf 5570617411) (lf 5570617411)) (node (lf 122609976598687) (lf 8117414151631694954518) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5435957263) (lf 3457325) (lf 5435957263) (lf 5435957263)) (node (lf 1532075) (lf 9371765739143089799212) (lf 1532075) (lf 1532075)) (node (lf 14832771269) (lf 1022431475360464928) (lf 14832771269) (lf 14832771269)) (node (lf 1117024664621449384) (lf 8117414165925346115632) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1677910037) (lf 3195229) (lf 1677910037) (lf 1677910037)) (node (lf 3691405331) (lf 139650191573046) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 1022438074846249028) (lf 14295916691) (lf 14295916691)) (lf 7584211049)) (node (node (lf 990895282450497676) (lf 10604306462) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 94905178115550791936065562) (lf 138552827412566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900403601495359512) (lf 6493947546356924235790) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2023543))) (node (node (node (lf 1253509) (lf 3227913) (lf 1253509) (lf 1253509)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 1130500273425743892) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 7305703371390492999706) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3440955) (lf 14027202705) (lf 14027202705)) (node (lf 130304812884133) (lf 131952938975276) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784583) (lf 1022439172210409508) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056429) (lf 8117450201319434911804) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 3178857) (lf 1269787) (lf 1269787)) (node (lf 12685058227) (lf 131953878499386) (lf 12685058227) (lf 12685058227)) (node (lf 102762974726248130400632900) (lf 1022439175700070488) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974965)) (node (node (lf 34636696870927) (lf 1135001673158066220) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 131956831289446) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 8191201123528620867598) (lf 52232909840411) (lf 52232909840411)) (lf 17114783959)))) (node (node (node (node (lf 1138823) (lf 1007707) (lf 1138823) (lf 1138823)) (node (lf 122606218076303) (lf 954865384510095418) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 9298276037806919712880) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 8191147083631627206676) (lf 14832853205) (lf 14832853205))) (node (node (lf 7453250302387237781643) (lf 3293461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486322021408760414342) (lf 1135043454599921784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 1022431474689376278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 8117360113933724549152) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1071953479747289230) (lf 8412670159695316156468) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 1022439173015715888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 8560289157077627813956) (lf 16175177957) (lf 16175177957))) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292327) (lf 9371981930616901648462) (lf 12819292327) (lf 12819292327)) (node (lf 52232775721031) (lf 8117288045344570212364) (lf 52232775721031) (lf 52232775721031)) (lf 2056419))) (node (node (node (lf 1220741) (lf 1139548160517701820) (lf 1220741) (lf 1220741)) (node (lf 158331889238032) (lf 1135020364855738446) (lf 158331889238032) (lf 158331889238032)) (node (lf 140200551833759) (lf 1022431474018287628) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364418639) (lf 8559982887014198624278) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 9731956875) (lf 3178789) (lf 9731956875) (lf 9731956875)) (node (lf 15637815465) (lf 126454441230366) (lf 15637815465) (lf 15637815465)) (node (lf 1663171) (lf 1022439171539320858) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 7010609514903689986084) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 100615985504407) (lf 3490135) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 9371783759039157452854) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948497) (lf 1130525564877914172) (lf 16174948497) (lf 16174948497)) (lf 8523735119)) (node (node (lf 14832378005) (lf 3441023) (lf 14832378005) (lf 14832378005)) (node (lf 16711590057) (lf 8855464092651374805076) (lf 16711590057) (lf 16711590057)) (node (lf 122609976533143) (lf 8560226075896518934540) (lf 122609976533143) (lf 122609976533143)) (lf 7852564533))) (node (node (node (lf 204817) (lf 211114689265784) (lf 204817) (lf 204817)) (node (lf 29140078338083) (lf 14630821978) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 1022425976594284558) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 8117423158830949711894) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 3288604689) (lf 3309873) (lf 3288604689) (lf 3288604689)) (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 14832771213) (lf 1022439171941974048) (lf 14832771213) (lf 14832771213)) (node (lf 893003) (lf 7305793455477668479024) (lf 893003) (lf 893003))) (node (node (lf 5972893717) (lf 3342687) (lf 5972893717) (lf 5972893717)) (node (lf 12148170899) (lf 8412643141396086767674) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1022431477910601798) (lf 14698569923) (lf 14698569923)) (lf 62129454063665)) (node (node (lf 18144022454287) (lf 810742499852582956) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150619963546) (lf 126458467762266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043033) (lf 6493974567954688507918) (lf 136903762043033) (lf 136903762043033)) (lf 8121147447))) (node (node (node (lf 1384601) (lf 3178765) (lf 1384601) (lf 1384601)) (node (lf 8412526040113556504708) (lf 16912539772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1022425976996937748) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076771388835266596) (lf 8117414153830718210074) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812111379) (lf 3244349) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486540) (lf 9371972904725949218860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1022420480646676518) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 8117504244514963456060) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707987) (lf 3342697) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 8486529196882861523002) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1044959923018727518) (lf 117112149942421) (lf 117112149942421)) (lf 1007735)) (node (node (lf 52228882882575) (lf 954862085975212084) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058221) (lf 136355548954736) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 8560172033800502018062) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16577650871))))) (node (node (node (node (node (lf 90119) (lf 136905775456473) (lf 90119) (lf 90119)) (node (lf 122606352326811) (lf 1135006071070359604) (lf 122606352326811) (lf 122606352326811)) (node (lf 2072765) (lf 139654889193596) (lf 2072765) (lf 2072765)) (node (lf 122610245066907) (lf 6493929535256949604372) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1812062219) (lf 3326221) (lf 1812062219) (lf 1812062219)) (node (lf 88859811120682653817520134) (lf 1080989263820882020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 1044959918052671508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 8560172040397571784730) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161191059) (lf 3178821) (lf 14161191059) (lf 14161191059)) (node (lf 12819243175) (lf 100067638165556) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300559) (lf 1022438072832983078) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 8191345264005464424508) (lf 2056395) (lf 2056395))) (node (node (lf 10404369013426501148682) (lf 3506539) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16443154581) (lf 8855392031758801862734) (lf 16443154581) (lf 16443154581)) (node (lf 134704738771093) (lf 6493920523659648335884) (lf 134704738771093) (lf 134704738771093)) (lf 811059))) (node (node (node (lf 1335435) (lf 2056379) (lf 1335435) (lf 1335435)) (node (lf 122608365592719) (lf 1080966174210916410) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564831) (lf 1022399588180606988) (lf 1564831) (lf 1564831)) (node (lf 16980353237) (lf 8117414150532183326740) (lf 16980353237) (lf 16980353237))) (node (node (lf 11610988683) (lf 3277079) (lf 11610988683) (lf 11610988683)) (node (lf 3288670245) (lf 102265185058846) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1022405086678351898) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 7969849211738563002400) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092016033906830) (lf 1022424880169648188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941733) (lf 8191345279398627213400) (lf 1941733) (lf 1941733))) (node (node (lf 10805797005) (lf 3187075) (lf 10805797005) (lf 10805797005)) (node (lf 9076653868811560468630) (lf 8412679184486756958292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 7305703363693911605260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1728691))) (node (node (node (lf 188423) (lf 8523604031) (lf 188423) (lf 188423)) (node (lf 1319065) (lf 14228168788) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 1022398488803180558) (lf 1564833) (lf 1564833)) (node (lf 122610245099727) (lf 8560009908611962896406) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 113810124955787) (lf 3211559) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959775267) (lf 8486529181489698734110) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 1022413883174158368) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 8560226089090658467876) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782210711) (lf 3342681) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686353) (lf 9298122883533751631926) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 972881979761164350) (lf 6107619411) (lf 6107619411)) (lf 17114718439)) (node (node (lf 14832279693) (lf 126452897726469) (lf 14832279693) (lf 14832279693)) (node (lf 1531963) (lf 9298239993616737894484) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 5903633721598635327502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712114357))) (node (node (node (lf 598057) (lf 3260675) (lf 598057) (lf 598057)) (node (lf 88255274414891845003001860) (lf 15301910628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868501719538221060) (lf 1044959917650018318) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 843875) (lf 8191345243114743496726) (lf 843875) (lf 843875))) (node (node (lf 11879456911) (lf 3522869) (lf 11879456911) (lf 11879456911)) (node (lf 90673421238059478307651620) (lf 116559775957036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990906280788394124) (lf 1022420480512458788) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 909355) (lf 8560280138883256778800) (lf 909355) (lf 909355))) (node (node (lf 14563877015) (lf 3506533) (lf 14563877015) (lf 14563877015)) (node (lf 12550824083) (lf 8855392020763685584954) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 1130531063107223622) (lf 51132995625029) (lf 51132995625029)) (lf 132506789224625)) (node (node (lf 52229017165847) (lf 11543814188) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860085) (lf 8486529214475047567450) (lf 68723570860085) (lf 68723570860085)) (node (lf 136354006220952) (lf 7010510423617259749390) (lf 136354006220952) (lf 136354006220952)) (lf 7986798647)))) (node (node (node (node (lf 548875) (lf 16712114409) (lf 548875) (lf 548875)) (node (lf 105014166282383) (lf 12214902838) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9372026978707803340900) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 6936714443421567451156) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 11476770955) (lf 3260687) (lf 11476770955) (lf 11476770955)) (node (lf 12282306727) (lf 1080990363466727526) (lf 12282306727) (lf 12282306727)) (node (lf 127007486173379) (lf 1022407285433204758) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 8191345245313766752282) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013756563) (lf 3293509) (lf 12013756563) (lf 12013756563)) (node (lf 11476983951) (lf 102266661453876) (lf 11476983951) (lf 11476983951)) (node (lf 131406606508239) (lf 1022420481317765168) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941613) (lf 8560181067388035842110) (lf 1941613) (lf 1941613))) (node (node (lf 14698143899) (lf 3359091) (lf 14698143899) (lf 14698143899)) (node (lf 34638307680279) (lf 125358150811726) (lf 34638307680279) (lf 34638307680279)) (node (lf 8117540287063797563540) (lf 8559955859918876213260) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056437))) (node (node (node (lf 1597603) (lf 8389566525) (lf 1597603) (lf 1597603)) (node (lf 8191210140627843104910) (lf 1144016568389681159) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911309471) (lf 1022408384273760268) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 8560172037099036901396) (lf 1826911) (lf 1826911))) (node (node (lf 1187981) (lf 3244315) (lf 1187981) (lf 1187981)) (node (lf 11879653543) (lf 7896161313535881281566) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 846761398985261082) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 7305793446681575456800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230218758660702340) (lf 3342673) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369155862660448272) (lf 8486529193584326639668) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12396716465226540187664) (lf 1022431477239513148) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1941677)) (node (node (lf 12684845205) (lf 3416479) (lf 12684845205) (lf 12684845205)) (node (lf 1499289) (lf 125358553464916) (lf 1499289) (lf 1499289)) (node (lf 119311441748119) (lf 7010609501709550452748) (lf 119311441748119) (lf 119311441748119)) (lf 8121131109))) (node (node (node (lf 1237127) (lf 1148555360443547838) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 1026937272333533268) (lf 11476967587) (lf 11476967587)) (node (lf 1450145) (lf 1022407284896333838) (lf 1450145) (lf 1450145)) (node (lf 122610245034143) (lf 8191147084731138834454) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1140973581) (lf 3326247) (lf 1140973581) (lf 1140973581)) (node (lf 12550774955) (lf 8855247897879028072492) (lf 12550774955) (lf 12550774955)) (node (lf 14832771275) (lf 1022421579755667488) (lf 14832771275) (lf 14832771275)) (node (lf 1080992019110461608) (lf 7010609521500759752752) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7896026205551489900678) (lf 3473755) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187619) (lf 131953610063926) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 1022425980218163268) (lf 14430150867) (lf 14430150867)) (lf 2089199)) (node (node (lf 990879889287708812) (lf 963857190736281630) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 94905178124558541550665770) (lf 126458199326806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 8191029986742780477454) (lf 66526426882133) (lf 66526426882133)) (lf 16443547861))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 125906229436579) (lf 16107217008) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910847266820) (lf 1022407285298987028) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892579) (lf 8191075029336124031002) (lf 1892579) (lf 1892579))) (node (node (lf 14026940557) (lf 3522871) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298741900) (lf 1022431475628900388) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 109412288176133264657432618) (lf 8117423179721670639676) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1319065) (lf 3457383) (lf 1319065) (lf 1319065)) (node (lf 11363716799950764785700) (lf 9298140900131284402234) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 51133264076821) (lf 990910671921840216) (lf 51133264076821) (lf 51133264076821)) (lf 1085498367919390896)) (node (node (lf 17044242358287) (lf 1080958477495304236) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 136354743648356) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 8191147080333092323342) (lf 51133398278171) (lf 51133398278171)) (lf 16712130775)))) (node (node (node (node (lf 1204357) (lf 2056315) (lf 1204357) (lf 1204357)) (node (lf 105014032031895) (lf 1080963975187660854) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216672799) (lf 9372026979807314968678) (lf 69823216672799) (lf 69823216672799)) (node (lf 68725718605909) (lf 7305703368091958116372) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 13624270987) (lf 3195157) (lf 13624270987) (lf 13624270987)) (node (lf 15503515811) (lf 1135039056419192944) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 1022420479572934678) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563297027211302) (lf 7231916398394055458848) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 46732801122323) (lf 3227975) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583311) (lf 9298086853637220974644) (lf 16040583311) (lf 16040583311)) (node (lf 122609439694991) (lf 1022431476434206768) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501029) (lf 8191327250706466537534) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698111115) (lf 3506547) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730988573316399126) (lf 139651802185806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 8559982881516640485388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023651))) (node (node (node (lf 303109) (lf 1139548161054703836) (lf 303109) (lf 303109)) (node (lf 1297054836638023696) (lf 13825531982) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 140200551866527) (lf 1022421578413490188) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451407) (lf 5903651740395191353366) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81605370651179753903570950) (lf 3244321) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1384613) (lf 8412679154799943008286) (lf 1384613) (lf 1384613)) (node (lf 6107521091) (lf 1022431474957811738) (lf 6107521091) (lf 6107521091)) (node (lf 108807751456828358694338600) (lf 8191345248612301635616) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 84023517438318590189256710) (lf 3408215) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450129) (lf 9372062981116543303732) (lf 1450129) (lf 1450129)) (node (lf 16174948559) (lf 1022438074309378108) (lf 16174948559) (lf 16174948559)) (lf 7584211023)) (node (node (lf 14832607387) (lf 3539325) (lf 14832607387) (lf 14832607387)) (node (lf 1482921) (lf 138552693194836) (lf 1482921) (lf 1482921)) (node (lf 119311441649815) (lf 8117423153333391573004) (lf 119311441649815) (lf 119311441649815)) (lf 8389566549))) (node (node (node (lf 204807) (lf 8523849841) (lf 204807) (lf 204807)) (node (lf 12013887651) (lf 14362402902) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 846754801915494414) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 8191201127926667378710) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2214731789) (lf 3211569) (lf 2214731789) (lf 2214731789)) (node (lf 1400971) (lf 7822257251347178405932) (lf 1400971) (lf 1400971)) (node (lf 15906513093) (lf 1022435873407041568) (lf 15906513093) (lf 15906513093)) (node (lf 909421) (lf 8191201142220318539824) (lf 909421) (lf 909421))) (node (node (lf 2214797335) (lf 3293533) (lf 2214797335) (lf 2214797335)) (node (lf 12282405043) (lf 8486529194683838267446) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1022439174357893188) (lf 14698602707) (lf 14698602707)) (lf 7584194609)) (node (node (lf 990895282853150860) (lf 1035914784774340638) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 94905178124557991190806554) (lf 139652339056726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900403601361141784) (lf 7010456380421731205134) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 8523817079))) (node (node (node (lf 1384581) (lf 3260681) (lf 1384581) (lf 1384581)) (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369674949) (lf 846758100450377748) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 7674638252865355120666) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7674638256168252850316) (lf 3473723) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6936768500368374268044) (lf 136350985551916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1044959919126413348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 8191237177614407335996) (lf 1941707) (lf 1941707))) (node (node (lf 50029859659795) (lf 3228009) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148170917) (lf 136351925076026) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726248130400632852) (lf 1044959922616074328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958563)) (node (node (lf 52228882915343) (lf 819754097153851444) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107381) (lf 136354877866086) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 8117423154432903200782) (lf 50033349713947) (lf 50033349713947)) (lf 17114783927)))) (node (node (node (node (lf 1204359) (lf 1007675) (lf 1204359) (lf 1204359)) (node (lf 122608365592731) (lf 12482723845) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 9372081028500401651824) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 8560081965106489327636) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155085) (lf 3326229) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 1144052852877934716) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 1022435872735952918) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 8191147090228696973344) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182981059645083369476) (lf 3408207) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1071961176731369614) (lf 117659824472116) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 1130525564072607792) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 8560226107782356140102) (lf 16980517101) (lf 16980517101))) (node (node (lf 102815008776331) (lf 3408249) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292311) (lf 9372026966613175435342) (lf 12819292311) (lf 12819292311)) (node (lf 52232775720983) (lf 8560009903114404757516) (lf 52232775720983) (lf 52232775720983)) (lf 2056403))) (node (node (node (lf 1351813) (lf 9335178535360133824700) (lf 1351813) (lf 1351813)) (node (lf 1297054836638023696) (lf 1144027563506122757) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325151) (lf 1022435872064864268) (lf 17114325151) (lf 17114325151)) (node (lf 52232641437727) (lf 6493974572352735019030) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 10671497359) (lf 3195173) (lf 10671497359) (lf 10671497359)) (node (lf 1908905) (lf 131951999451166) (lf 1908905) (lf 1908905)) (node (lf 1794251) (lf 1130525562596212762) (lf 1794251) (lf 1794251)) (node (lf 136905372803303) (lf 7231970443788607258660) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 118208171548823) (lf 3178841) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686289) (lf 113261912113206) (lf 11879686289) (lf 11879686289)) (node (lf 131955422773392) (lf 1044938474623098940) (lf 131955422773392) (lf 131955422773392)) (lf 16175194343)) (node (node (lf 12684894349) (lf 3473791) (lf 12684894349) (lf 12684894349)) (node (lf 16711590041) (lf 9150611997831264501844) (lf 16711590041) (lf 16711590041)) (node (lf 135804116066455) (lf 8560289126291302236172) (lf 135804116066455) (lf 135804116066455)) (lf 7852433461))) (node (node (node (lf 335889) (lf 211114689233008) (lf 335889) (lf 335889)) (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1022431474152505358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088606) (lf 8191210135125922136086) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 5436088337) (lf 3375413) (lf 5436088337) (lf 5436088337)) (node (lf 33538393350181) (lf 113261241024556) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906513037) (lf 1044959918857977888) (lf 15906513037) (lf 15906513037)) (node (lf 892971) (lf 8560172052492199690288) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3514795) (lf 5972959257) (lf 5972959257)) (node (lf 12550856883) (lf 8855364999165921312826) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1022435875957178438) (lf 14698569875) (lf 14698569875)) (lf 7583965233)) (node (node (lf 34636831121435) (lf 837764097616855084) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224218816401005428890) (lf 131956025983066) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762026649) (lf 6936696425724523053070) (lf 136903762026649) (lf 136903762026649)) (lf 8523800679))) (node (node (node (lf 756688309946728580) (lf 3195149) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 8412526040113757855876) (lf 17046741118) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 1022431474555158548) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132933) (lf 8191201130125690634266) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 9371981911925203976236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1022424878693253158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 8191291220809935880252) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707979) (lf 3359083) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058213) (lf 9372026955618059157562) (lf 12685058213) (lf 12685058213)) (node (lf 121510599237829) (lf 5903597691702104670220) (lf 121510599237829) (lf 121510599237829)) (lf 974947)) (node (node (lf 52231030431767) (lf 954862086109429812) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548469) (lf 138554572243056) (lf 1548469) (lf 1548469)) (node (lf 104576584816600607743361050) (lf 8560181040999756775438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2039929))))) (node (node (node (node (node (lf 155655) (lf 16712130793) (lf 155655) (lf 155655)) (node (lf 88521357582479) (lf 1144013270325116980) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058221) (lf 9150621013826612281444) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 8559964871516177481748) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 2885902347) (lf 3162383) (lf 2885902347) (lf 2885902347)) (node (lf 10847144912192706764806) (lf 1135032459349426276) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98531217821735768226848774) (lf 1130531059751780372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229124) (lf 8560181047596826542106) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (node (lf 11879637135) (lf 9371765743541136310324) (lf 11879637135) (lf 11879637135)) (node (lf 122609573945543) (lf 1022439172344627238) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056363) (lf 8560172060188781084734) (lf 2056363) (lf 2056363))) (node (node (lf 10671579283) (lf 3539307) (lf 10671579283) (lf 10671579283)) (node (lf 9002857884217955877012) (lf 117661569302606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 6936642381429482881036) (lf 121510330671253) (lf 121510330671253)) (lf 679987))) (node (node (node (lf 1597579) (lf 2072701) (lf 1597579) (lf 1597579)) (node (lf 7010483411371519295630) (lf 1116994971229945914) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2089151) (lf 1022401787203895308) (lf 2089151) (lf 2089151)) (node (lf 1810645) (lf 8191201126827155750932) (lf 1810645) (lf 1810645))) (node (node (lf 1155211) (lf 3293463) (lf 1155211) (lf 1155211)) (node (lf 7046766629) (lf 113260301500446) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 1022407285701640218) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 8117423164328507850784) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14295441557) (lf 3244369) (lf 14295441557) (lf 14295441557)) (node (lf 62125695672337) (lf 136351522422836) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 891816086956720188) (lf 1712209) (lf 1712209)) (lf 15906676909)) (node (node (lf 12684894363) (lf 3219847) (lf 12684894363) (lf 12684894363)) (node (lf 1499317) (lf 8855401042256591503444) (lf 1499317) (lf 1499317)) (node (lf 103367511432038939215151126) (lf 7674638245168773726220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9224480056518695862450))) (node (node (node (lf 319495) (lf 115457101795695841518534718) (lf 319495) (lf 319495)) (node (lf 1319057) (lf 14227767303) (lf 1319057) (lf 1319057)) (node (lf 12819243169) (lf 1022399588314824718) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612375) (lf 6936714444521079078934) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13892837519) (lf 3227943) (lf 13892837519) (lf 13892837519)) (node (lf 3959775243) (lf 9298185920734395400222) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 1130500274231050272) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899561) (lf 8117414160427787976742) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6715326495144419672198) (lf 3359067) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 1022435875420307518) (lf 5839151171) (lf 5839151171)) (lf 16040911055)) (node (node (lf 14832607381) (lf 774706006386376734) (lf 14832607381) (lf 14832607381)) (node (lf 34638710399003) (lf 9298276022413756923988) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 6493929531958414721038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980549861))) (node (node (node (lf 79791760605869320014184452) (lf 3326211) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 125905424130211) (lf 15301927012) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940559313576148996) (lf 1022399588717477908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811075) (lf 8560289131788860375062) (lf 811075) (lf 811075))) (node (node (lf 14026940559) (lf 3408183) (lf 14026940559) (lf 14026940559)) (node (lf 90673421238059478307651596) (lf 9150539918246993887276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963874826322060) (lf 1022421580024102948) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 811083) (lf 8560289146082511536176) (lf 811083) (lf 811083))) (node (node (lf 10805780629) (lf 3359079) (lf 10805780629) (lf 10805780629)) (node (lf 6863008549520194945170) (lf 117660227125306) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 1022435876628267088) (lf 51132995624981) (lf 51132995624981)) (lf 1085498367919587536)) (node (node (lf 34636831121423) (lf 11543085063) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 9372081016405773746266) (lf 68723570860077) (lf 68723570860077)) (node (lf 136354006204568) (lf 7231916388498450808846) (lf 136354006204568) (lf 136354006204568)) (lf 7986667575)))) (node (node (node (node (lf 286739) (lf 16712114393) (lf 286739) (lf 286739)) (node (lf 122606352326799) (lf 12214919222) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576148511) (lf 9372063007504822370404) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 7010501419716539875348) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13624254603) (lf 3293455) (lf 13624254603) (lf 13624254603)) (node (lf 15503532199) (lf 1135033558861054054) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 1022408384944848918) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 8560289133987883630618) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161240211) (lf 3342661) (lf 14161240211) (lf 14161240211)) (node (lf 12819193999) (lf 8855274923874838855732) (lf 12819193999) (lf 12819193999)) (node (lf 122609573945487) (lf 1022421580829409328) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194661) (lf 7969930293024530235454) (lf 7584194661) (lf 7584194661))) (node (node (lf 12550627475) (lf 3391859) (lf 12550627475) (lf 12550627475)) (node (lf 34638307581975) (lf 131955220676686) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 6493929530858903093260) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007267))) (node (node (node (lf 7158066364012550996100) (lf 8389501021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 963883579015348302) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866551) (lf 1022413881831981068) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938767) (lf 8560181044298291658772) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1417357) (lf 3277083) (lf 1417357) (lf 1417357)) (node (lf 1384615) (lf 8043735266125826129950) (lf 1384615) (lf 1384615)) (node (lf 7047159881) (lf 1022420479841370138) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 8560172043696106668064) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 1450157) (lf 9371972909123995729972) (lf 1450157) (lf 1450157)) (node (lf 1513271052884099088) (lf 972880880249536572) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1957999)) (node (node (lf 14832328853) (lf 3441021) (lf 14832328853) (lf 14832328853)) (node (lf 2039991) (lf 126458065109076) (lf 2039991) (lf 2039991)) (node (lf 122610110881991) (lf 7231970430594467725324) (lf 122610110881991) (lf 122610110881991)) (lf 8121131093))) (node (node (node (lf 1368199) (lf 1148555359906676926) (lf 1368199) (lf 1368199)) (node (lf 12013838499) (lf 1080980467727859796) (lf 12013838499) (lf 12013838499)) (node (lf 104466222547104) (lf 1022408384407977998) (lf 104466222547104) (lf 104466222547104)) (node (lf 140202699612319) (lf 8560081966206000955414) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214731791) (lf 3375405) (lf 2214731791) (lf 2214731791)) (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 14027415693) (lf 1022424878290599968) (lf 14027415693) (lf 14027415693)) (node (lf 1117020816129425576) (lf 7231970450385677025328) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7896026205551422750854) (lf 3490139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 1022431477776384068) (lf 14698586323) (lf 14698586323)) (lf 1958095)) (node (node (lf 990895282853200020) (lf 981871589245796382) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 94905178124558541550665754) (lf 131955757547606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691760790363645214744) (lf 8559964868217642598414) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 16443547829))) (node (node (node (lf 1384583) (lf 3178761) (lf 1384583) (lf 1384583)) (node (lf 99517413531813) (lf 16107233392) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295802051) (lf 1022408384810631188) (lf 14295802051) (lf 14295802051)) (node (lf 1859779) (lf 8560009910810986151962) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3359035) (lf 11879587985) (lf 11879587985)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1022435873675477028) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 8191210156016643063868) (lf 1958125) (lf 1958125))) (node (node (lf 14563942553) (lf 3506535) (lf 14563942553) (lf 14563942553)) (node (lf 11363716799950764785684) (lf 125356808634426) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48933972254741) (lf 1022438076188426328) (lf 48933972254741) (lf 48933972254741)) (lf 1085498367650955440)) (node (node (lf 34636696870935) (lf 1080958477629521964) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 138553766936676) (lf 12685107373) (lf 12685107373)) (node (lf 51133398212635) (lf 8560081961807954444302) (lf 51133398212635) (lf 51133398212635)) (lf 16712130743)))) (node (node (node (node (lf 1335429) (lf 1024123) (lf 1335429) (lf 1335429)) (node (lf 122606218076311) (lf 1135007170581987382) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325111) (lf 9372063008604333998182) (lf 12819325111) (lf 12819325111)) (node (lf 191321265094740) (lf 7674638249566820237332) (lf 191321265094740) (lf 191321265094740))) (node (node (lf 11476885643) (lf 3227925) (lf 11476885643) (lf 11476885643)) (node (lf 127005875298467) (lf 1135039056553410672) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 1022424877619511318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777095) (lf 7305703374689027883040) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801155093) (lf 3260743) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780697633505422) (lf 9371873829932193398836) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131406606491847) (lf 1022435874480783408) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315693613) (lf 8191345265104976052286) (lf 7315693613) (lf 7315693613))) (node (node (lf 14698373275) (lf 3539315) (lf 14698373275) (lf 14698373275)) (node (lf 12282388647) (lf 9298185947122674466894) (lf 12282388647) (lf 12282388647)) (node (lf 1761367) (lf 6493974566855176880140) (lf 1761367) (lf 1761367)) (lf 2023635))) (node (node (node (lf 565253) (lf 1139548161054703804) (lf 565253) (lf 565253)) (node (lf 1297054836638023696) (lf 1080977169327194190) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819292319) (lf 1022424876948422668) (lf 12819292319) (lf 12819292319)) (node (lf 52232909873183) (lf 6493947550754970746902) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 9961593089371192508422) (lf 3277089) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15637749925) (lf 119857371365406) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 1022435873004388378) (lf 6107521035) (lf 6107521035)) (node (lf 108807751488355205353373736) (lf 8560289137286418513952) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 84023517546404981246148614) (lf 3424599) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1974449) (lf 9372080995515052818484) (lf 1974449) (lf 1974449)) (node (lf 14027448465) (lf 999902478013808700) (lf 14027448465) (lf 14027448465)) (lf 8523735143)) (node (node (lf 10805747853) (lf 3383707) (lf 10805747853) (lf 10805747853)) (node (lf 1482905) (lf 139652204838996) (lf 1482905) (lf 1482905)) (node (lf 135804250415255) (lf 8560172032700990390284) (lf 135804250415255) (lf 135804250415255)) (lf 8389566517))) (node (node (node (lf 204805) (lf 8523817073) (lf 204805) (lf 204805)) (node (lf 8338730055520019054755) (lf 1026938371710943318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1022421578547707918) (lf 14161584323) (lf 14161584323)) (node (lf 140202699514015) (lf 7305766419586253045782) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 3288473613) (lf 3244337) (lf 3288473613) (lf 3288473613)) (node (lf 12550758563) (lf 102266124582956) (lf 12550758563) (lf 12550758563)) (node (lf 14027366541) (lf 990879885596262432) (lf 14027366541) (lf 14027366541)) (node (lf 893027) (lf 7674701315354766327856) (lf 893027) (lf 893027))) (node (node (lf 5972893719) (lf 3342685) (lf 5972893719) (lf 5972893719)) (node (lf 12550840499) (lf 9372026953419035902006) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1044959921273897028) (lf 14430134467) (lf 14430134467)) (lf 7584161873)) (node (node (lf 1302559) (lf 1080950781048127518) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029098) (lf 8486529212276024311894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043093) (lf 8191048001141289992206) (lf 136903762043093) (lf 136903762043093)) (lf 8121147495))) (node (node (node (lf 1253521) (lf 3293449) (lf 1253521) (lf 1253521)) (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 1022420479438716948) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076773038304280644) (lf 8191147086930162090010) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1204243) (lf 3506491) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 138550008840236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 1022413883576811558) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941675) (lf 8117459208518689669180) (lf 1941675) (lf 1941675))) (node (node (lf 50029859659787) (lf 3260777) (lf 50029859659787) (lf 50029859659787)) (node (lf 12148170901) (lf 138550948364346) (lf 12148170901) (lf 12148170901)) (node (lf 119311307530437) (lf 1022439175968505948) (lf 119311307530437) (lf 119311307530437)) (lf 958547)) (node (node (lf 52231030431771) (lf 837768495663366196) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 138553901154406) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 8191210130727875624974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16577781975)))) (node (node (node (node (lf 1335431) (lf 2072827) (lf 1335431) (lf 1335431)) (node (lf 105014031999119) (lf 12483338298) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564855) (lf 138001326563388) (lf 1564855) (lf 1564855)) (node (lf 16980353243) (lf 7010609506107596963860) (lf 16980353243) (lf 16980353243))) (node (node (lf 9887652990688889487364) (lf 3162391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2751782949) (lf 94568603549726) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1022438071759241238) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 8560081971703559094304) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182981059645284720644) (lf 3440975) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1071961176731336846) (lf 119858847760436) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781587041621250719886) (lf 1044959919931719728) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974509) (lf 8560289158177139441734) (lf 1974509) (lf 1974509))) (node (node (lf 120407194820747) (lf 3424633) (lf 120407194820747) (lf 120407194820747)) (node (lf 12282290327) (lf 9372081009808703979598) (lf 12282290327) (lf 12282290327)) (node (lf 48934106488855) (lf 7010501415318493364236) (lf 48934106488855) (lf 48934106488855)) (lf 2056371))) (node (node (node (lf 1613957) (lf 2089087) (lf 1613957) (lf 1613957)) (node (lf 158331889188880) (lf 1144027563506122759) (lf 158331889188880) (lf 158331889188880)) (node (lf 1564861) (lf 1022438071088152588) (lf 1564861) (lf 1564861)) (node (lf 69825364418591) (lf 6936696430122569564182) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 113810124972175) (lf 3260709) (lf 113810124972175) (lf 113810124972175)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1044959918455324698) (lf 1663115) (lf 1663115)) (node (lf 132506789404841) (lf 8191201135623248773156) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 100615985488019) (lf 3211609) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686381) (lf 9371873831031705026614) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1044959920737026108) (lf 1728595) (lf 1728595)) (lf 17114734831)) (node (node (lf 14832377997) (lf 3506559) (lf 14832377997) (lf 14832377997)) (node (lf 2039977) (lf 8855473099850629562452) (lf 2039977) (lf 2039977)) (node (lf 9076798002144061571270) (lf 6493920524759159963662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980582645))) (node (node (node (lf 598033) (lf 3162371) (lf 598033) (lf 598033)) (node (lf 55528894341157) (lf 1080983766396960858) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1022435872199081998) (lf 1613893) (lf 1613893)) (node (lf 1144036915530023070) (lf 8560145016600784257046) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5436219409) (lf 3391797) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 8412643133699505373228) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672909) (lf 1022408385884373028) (lf 14832672909) (lf 14832672909)) (node (lf 909411) (lf 8560181059691454447664) (lf 909411) (lf 909411))) (node (node (lf 10268893333) (lf 3375461) (lf 10268893333) (lf 10268893333)) (node (lf 12282388643) (lf 9371873833230728282170) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 1022438074980466758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507191877809)) (node (node (lf 52229017165851) (lf 954857687928700972) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006221012) (lf 7010483402019495477262) (lf 136354006221012) (lf 136354006221012)) (lf 8523800663))) (node (node (node (lf 1138699) (lf 3244301) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 17046757502) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1022435872601735188) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644037) (lf 7969849208440028119066) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10134659219) (lf 3309885) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 9372026947921477763116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 1022425978204897318) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958059) (lf 8560226102284798001212) (lf 1958059) (lf 1958059))) (node (node (lf 10404224882845061103626) (lf 3391851) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685058197) (lf 9372062984415078187066) (lf 12685058197) (lf 12685058197)) (node (lf 121510599237781) (lf 6493893502061884063756) (lf 121510599237781) (lf 121510599237781)) (lf 974931)) (node (node (lf 52231030431759) (lf 981883683739484212) (lf 52231030431759) (lf 52231030431759)) (node (lf 16980091061) (lf 139654083887216) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825607806998102042) (lf 8560226076996030562318) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8121147497))))) (node (node (node (node (node (lf 155659) (lf 16712130777) (lf 155659) (lf 155659)) (node (lf 105014166282391) (lf 954863185486839862) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091061) (lf 9298194966416557129828) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 6493974571253223391252) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 9597722763) (lf 3211535) (lf 9597722763) (lf 9597722763)) (node (lf 10847144912192639614982) (lf 1144039658604183652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 1022401787874983958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041039229092) (lf 8560226083593100328986) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (node (lf 12819243151) (lf 7600896326860307644468) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967751) (lf 1044959919260631078) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 7674737351848366751806) (lf 1663147) (lf 1663147))) (node (node (lf 10671579275) (lf 3285391) (lf 10671579275) (lf 10671579275)) (node (lf 1499191) (lf 8412679181188222074958) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 7231790286609372577804) (lf 134704470204565) (lf 134704470204565)) (lf 111830139851395718072385586))) (node (node (node (lf 1335443) (lf 8389566573) (lf 1335443) (lf 1335443)) (node (lf 8191075032088930599054) (lf 1135009369739460666) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 1022405085738827788) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 7969849205141493235732) (lf 16980353237) (lf 16980353237))) (node (node (lf 11610988683) (lf 3326231) (lf 11610988683) (lf 11610988683)) (node (lf 7046832169) (lf 8486430102297896402974) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1022408385213284378) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 8191210140623480274976) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136316053) (lf 3260753) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369121227708629008) (lf 138550545711156) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1513271052884099144) (lf 1022425979681292348) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2072813)) (node (node (lf 14832378011) (lf 3375485) (lf 14832378011) (lf 14832378011)) (node (lf 16711606453) (lf 119860995244116) (lf 16711606453) (lf 16711606453)) (node (lf 103367511432038389123694614) (lf 8117360102938608271372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2007157))) (node (node (node (lf 581639) (lf 1148555360443678942) (lf 581639) (lf 581639)) (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (node (lf 1548465) (lf 1022401787338113038) (lf 1548465) (lf 1548465)) (node (lf 122610245099679) (lf 7010555464011580047382) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7600770206283894702214) (lf 3260711) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1417387) (lf 7600869300864496861228) (lf 1417387) (lf 1417387)) (node (lf 14698504331) (lf 846764697520144416) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803241) (lf 7305766428382346068006) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7895918115861830975622) (lf 3391835) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 1022439173955239998) (lf 5839151123) (lf 5839151123)) (lf 1958119)) (node (node (lf 14832607373) (lf 927828393717252126) (lf 14832607373) (lf 14832607373)) (node (lf 33539064487963) (lf 119861129461846) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798001593970114710) (lf 6936651389728249266190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549845))) (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 15435874309) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115941660810297348) (lf 1022401787740766228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811043) (lf 6493974574551758274586) (lf 811043) (lf 811043))) (node (node (lf 10805715085) (lf 3424567) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238057828838834188) (lf 9371900847131911159852) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472298791052) (lf 1022424878559035428) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 811051) (lf 7231979464182001549372) (lf 811051) (lf 811051))) (node (node (lf 1253525) (lf 3408231) (lf 1253525) (lf 1253525)) (node (lf 1482805) (lf 9371909862027747311674) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1022439175163199568) (lf 46734814781461) (lf 46734814781461)) (lf 1085498367919587504)) (node (node (lf 52229017165839) (lf 11543830572) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 126459138850916) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794139) (lf 7674638246268285353998) (lf 1794139) (lf 1794139)) (lf 17114800375)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712016089) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122608365609119) (lf 1035927978779656246) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216705591) (lf 9372081021903331885156) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 6936768486617095995412) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 10403045515) (lf 3326223) (lf 10403045515) (lf 10403045515)) (node (lf 127005875314855) (lf 1135033558995271782) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 1022413882503069718) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 6493992592248802672672) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161231) (lf 9371783757939645825076) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967695) (lf 1022424879364341808) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533805) (lf 8560226103384309628990) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698111123) (lf 3424627) (lf 14698111123) (lf 14698111123)) (node (lf 11437512784544503578662) (lf 136353267253326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 8559964867118130970636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007251))) (node (node (node (lf 106501) (lf 8389369917) (lf 106501) (lf 106501)) (node (lf 8191210140077751713934) (lf 981897977524863054) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 846753702403866636) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451415) (lf 8560226080294565445652) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1171471) (lf 3178785) (lf 1171471) (lf 1171471)) (node (lf 15637749927) (lf 116558836432926) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1022424877887946778) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 8560181050895361425440) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 47832447049751) (lf 3424597) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686381) (lf 9371981916323250487348) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226540187664) (lf 1022435875286089788) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7584211047)) (node (node (lf 12684845197) (lf 3473789) (lf 12684845197) (lf 12684845197)) (node (lf 16711606441) (lf 131955623329876) (lf 16711606441) (lf 16711606441)) (node (lf 135804653084887) (lf 8117414146134136815628) (lf 135804653084887) (lf 135804653084887)) (lf 8121131061))) (node (node (node (lf 1630343) (lf 9408965512754617893054) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 1117009264746889300) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1022413881966198798) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 7010609507207108591638) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288473615) (lf 3440941) (lf 3288473615) (lf 3288473615)) (node (lf 1400995) (lf 100067101294636) (lf 1400995) (lf 1400995)) (node (lf 13624713357) (lf 1022425977802244128) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465768) (lf 7674692308155511570480) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1253401) (lf 3539291) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 138550679928886) (lf 3691405347) (lf 3691405347)) (node (lf 14295916739) (lf 1022435875822960708) (lf 14295916739) (lf 14295916739)) (lf 1974385)) (node (node (lf 990895282853200012) (lf 10604290078) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 94905178124558541550600218) (lf 136353804124246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 5903651735997144842254) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16443416757))) (node (node (node (lf 1187973) (lf 3211529) (lf 1187973) (lf 1187973)) (node (lf 125905692598437) (lf 16643981317) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369543875) (lf 1022413882368851988) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 7010555466210603302938) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 3391803) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139599) (lf 1022438072698765348) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941731) (lf 7969876248729490063420) (lf 1941731) (lf 1941731))) (node (node (lf 1777817) (lf 3539303) (lf 1777817) (lf 1777817)) (node (lf 93091568025196665124454420) (lf 126456320278586) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 999917871176597592) (lf 51132995510293) (lf 51132995510293)) (lf 1085497268139327664)) (node (node (lf 52228882915351) (lf 1135001673023848492) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548475) (lf 139653278580836) (lf 1548475) (lf 1548475)) (node (lf 52232909905995) (lf 8117414147233648443406) (lf 52232909905995) (lf 52232909905995)) (lf 17114783975)))) (node (node (node (node (lf 1597573) (lf 1040507) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 1144014369836744758) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564859) (lf 9372081023002843512934) (lf 1564859) (lf 1564859)) (node (lf 191323345494100) (lf 7969786154746709934100) (lf 191323345494100) (lf 191323345494100))) (node (node (lf 13624369291) (lf 3277077) (lf 13624369291) (lf 13624369291)) (node (lf 15503646887) (lf 1135043454465704056) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575865442438) (lf 1022425977131155478) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805324288167) (lf 7674638256163890004000) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10182836929063844724740) (lf 3293511) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1071961176731369638) (lf 116560312827956) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439662223) (lf 1022438073504071728) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 8560280146579838173246) (lf 8389500973) (lf 8389500973))) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388631) (lf 9298194954321929224270) (lf 12282388631) (lf 12282388631)) (node (lf 48934106587159) (lf 7674566187574735667212) (lf 48934106587159) (lf 48934106587159)) (lf 2023603))) (node (node (node (lf 1155205) (lf 1139548161054572732) (lf 1155205) (lf 1155205)) (node (lf 158331889238040) (lf 1117005966346223694) (lf 158331889238040) (lf 158331889238040)) (node (lf 17114325175) (lf 1022425976460066828) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451359) (lf 7010456384819777716246) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9961593097067841052678) (lf 3326241) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1450153) (lf 125354929586206) (lf 1450153) (lf 1450153)) (node (lf 1695947) (lf 1022438072027676698) (lf 1695947) (lf 1695947)) (node (lf 132506789404901) (lf 7010555471708161441828) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84023517546408279848181766) (lf 3473751) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686313) (lf 102266795671606) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595473) (lf 1022439173821022268) (lf 132505178595473) (lf 132505178595473)) (lf 7449927759)) (node (node (lf 12684894357) (lf 3408255) (lf 12684894357) (lf 12684894357)) (node (lf 2039989) (lf 8486529211176512684116) (lf 2039989) (lf 2039989)) (node (lf 118211661586583) (lf 8560181039900245147660) (lf 118211661586583) (lf 118211661586583)) (lf 7852564565))) (node (node (node (lf 335877) (lf 8389599345) (lf 335877) (lf 335877)) (node (lf 1351717) (lf 1135024762902249558) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1022424877082640398) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 7969849206241004863510) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5435957261) (lf 3260721) (lf 5435957261) (lf 5435957261)) (node (lf 12550758539) (lf 8855274919476792344620) (lf 12550758539) (lf 12550758539)) (node (lf 15906611409) (lf 1022438072430329888) (lf 15906611409) (lf 15906611409)) (node (lf 1007725) (lf 8117423173124600873008) (lf 1007725) (lf 1007725))) (node (node (lf 2214797333) (lf 3318163) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 113262180548666) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1130531062973005892) (lf 14430134419) (lf 14430134419)) (lf 7584161841)) (node (node (lf 18144022454295) (lf 1134993976442454046) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029082) (lf 125358956118106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441764505) (lf 8559982882616152113166) (lf 119311441764505) (lf 119311441764505)) (lf 8121147479))) (node (node (node (lf 1384593) (lf 3326217) (lf 1384593) (lf 1384593)) (node (lf 8412526037914533249156) (lf 16912523388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1022424877485293588) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 8560081968405024210970) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 139649520484396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104534087) (lf 846767996055027750) (lf 52232104534087) (lf 52232104534087)) (node (lf 1958115) (lf 8191246184813662093372) (lf 1958115) (lf 1958115))) (node (node (lf 50031738740763) (lf 3309929) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995749) (lf 139650460008506) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530389) (lf 1044959922884509788) (lf 119311307530389) (lf 119311307530389)) (lf 958515)) (node (node (lf 34636696838159) (lf 927840488345157684) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091067) (lf 139653412798566) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 8560145012202737745934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577781943)))) (node (node (node (node (lf 1597575) (lf 2089211) (lf 1597575) (lf 1597575)) (node (lf 122606218043535) (lf 12482723847) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 1022395190134030348) (lf 12819292319) (lf 12819292319)) (node (lf 1810651) (lf 7231970434992514236436) (lf 1810651) (lf 1810651))) (node (node (lf 1206973497100812292) (lf 3211543) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288670247) (lf 98966650126366) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1022439171270885398) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 8117414157129253093408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12147925139) (lf 3457359) (lf 12147925139) (lf 12147925139)) (node (lf 1071961176328683662) (lf 125356405981236) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 855787289937690684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 8560280156475442823248) (lf 16175177901) (lf 16175177901))) (node (node (lf 8043618172539877081226) (lf 3449251) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16577388695) (lf 8043744303011894837332) (lf 16577388695) (lf 16577388695)) (node (lf 52232641470487) (lf 7010555458514021908492) (lf 52232641470487) (lf 52232641470487)) (lf 1859795))) (node (node (node (lf 1105927) (lf 8523800639) (lf 1105927) (lf 1105927)) (node (lf 10805829777) (lf 963886877416013908) (lf 10805829777) (lf 10805829777)) (node (lf 12819341489) (lf 1022439170599796748) (lf 12819341489) (lf 12819341489)) (node (lf 69825364353055) (lf 7010483406417541988374) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 13892722831) (lf 3309861) (lf 13892722831) (lf 13892722831)) (node (lf 3020251171) (lf 138549069316126) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 1022407286104293408) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915945) (lf 7231979450987862016036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118208171532435) (lf 3227993) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833297) (lf 116560447045686) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 1022424880303865918) (lf 5839167571) (lf 5839167571)) (lf 16175194319)) (node (node (lf 14832607393) (lf 3539327) (lf 14832607393) (lf 14832607393)) (node (lf 2039961) (lf 9150621005030519259220) (lf 2039961) (lf 2039961)) (node (lf 8191327264458147414166) (lf 8559955861018387841038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712114405))) (node (node (node (lf 335897) (lf 3195139) (lf 335897) (lf 335897)) (node (lf 88253503491431971867082756) (lf 1135026961791287386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 1022438071222370318) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144036915261587614) (lf 8560226081394077073430) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 9731956877) (lf 3424565) (lf 9731956877) (lf 9731956877)) (node (lf 33538393350157) (lf 8486430109994477797420) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906414733) (lf 1022413883442593828) (lf 15906414733) (lf 15906414733)) (node (lf 1007727) (lf 8117504237917893689392) (lf 1007727) (lf 1007727))) (node (node (lf 10805780631) (lf 3424613) (lf 10805780631) (lf 10805780631)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1022439174492110918) (lf 1744981) (lf 1744981)) (lf 132507057856721)) (node (node (lf 18144022421519) (lf 954857688062918700) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 119311374647448) (lf 8191075022739054264334) (lf 119311374647448) (lf 119311374647448)) (lf 8523800631))) (node (node (node (lf 1006739467) (lf 3260685) (lf 1006739467) (lf 1006739467)) (node (lf 10846928731713944436742) (lf 1035953267547095140) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 98530627489893313900199942) (lf 1022438071625023508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 8191210137324945391642) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 11879669927) (lf 9372062976718496792620) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644899552838074382) (lf 1022431475763118118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 8117540273311982485564) (lf 1859787) (lf 1859787))) (node (node (lf 10404368998033136959498) (lf 3441003) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12148056213) (lf 9372080998813587701818) (lf 12148056213) (lf 12148056213)) (node (lf 134704738771141) (lf 8117206980551277395980) (lf 134704738771141) (lf 134704738771141)) (lf 974899)) (node (node (lf 88521357615255) (lf 12080685108) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548461) (lf 138555109113976) (lf 1548461) (lf 1548461)) (node (lf 122610379350227) (lf 8560280120191559106574) (lf 122610379350227) (lf 122610379350227)) (lf 8121032793))))))
set_option maxRecDepth 524288 in
private def p34266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26343c3508fa0b614e48475063846a418c450508f8ec6423a84ac0d90479424e01a856d210e0464848c93d11272694449508f8e0a1be48408f6aa11b0f8c56a508b959a42261f18ad8a10f12942e95085a0c221ba841c8b304794206024804d063141fe07b8132a0fb41f45c9862d17a541f63178633170941ee5f09079971218e45e3507780ca21c44cb88d5065541d60b181449f2f2f7c3178bd090f73e5c43d50739f3a0c5a838c99f11cd41be3dc906d933e263e4c7878691bb26ac46e493f932e24fa835c8af20d3268c4425067846a419649f9063932e22ca7e1c7db0e6a170c2e0862b08ee21147e1868e9f631f842d18fb10d1d248e4919061934a21ea82fc16d20bb03b403d505b8df2416619a876693b30f941f189d8925b1e6437c878b077e24b436087670eca1a1434382b701e200f403d801d056e0edc19e8272925b1be449682b70d8e1d9a496c335077e1be4496876aa0af03bc03d505581520be2829c6f9066a1daa828c043113e04ca5c3c62f0c662e1a496ca6314ca41222b9c92d0ae5413e072831aa09b23bc472504b8ba621ce03288731281412629c807aa083410443850478952056c2e990458a62410e49f9041932e2492544c049063d2a1e5438a8900f540fe2238766a07b039403d434382de01ea1a0c343068201ea81dc2c107ca0f3a81cc32f206f1d0418d4f33903a189c79945938aa61164248458b8b161e3c2c95035a0261834384855b0ab20b34819c2c9005940c622c84530b1140be1b183611f8d3f4e40f874b1fa540b640c834d02ee3d342fb902b91ee24044a75029903e1fbc3a1884887271f941c95027903a1f1c31388329ff33fe44244935933e24d2812c16f056e408e078807aa043240447b501f865a0c5a4b5c98912d53eb640d840f1f59407640d834d081a0f2a80dc48f0d3940667b089a6a017208c805501787de06547f84fb38cc63eca80ac0e3018d404e37f879f0c190e4e0978392a02311f4347500f8f220d842c4900d88da00b2805c3d50f2220d2804c71b1069401e299851ca00b12dc27050038d461d927e5c4bb0a9a18643064f2f90463cb41ed8f2f06c20d8c7e548a9934622a2800c8b51fff21cc0324f2d90461c1c16a82d71e5910ae1f7842a9ffb0ad43674ffb8e3a1d927fcc79707a93fde3a0876a930326043754ff58e7a211a261c71f0982130a7f9c741062d3f2641187a306c20d8c7e4860e9353208c30487a307b9219e43389a89fe3208c168841707b13fbe16887089fdb031428f4feb88e61382215c18908553fa63c887a30b193f963958fe49fcf0b2c1fa8fe5815a0be24a2c9b512893f8e3e38627106d3f861fb88230e4e18a441c4fdf8e7a21327eec12f1cb53f6e082814c8857208c1ad842b07ad3f662a78551005917163fc8143074516fe2e287950b7d130e39f8708897f130c25f802c8d27198c3494fd78cd61d1424787f50d413f563f888469fa710c44244fd1886e21224bdc2af05521a1a435c86b12f61baa798c335089925364a68f311ed121a6434894c9f9f02b417d4fcd9356251a7e5c4c71f9313140164fc7897a12e40164f5d9eba251a7e2c6a50d213f0e7db89b89f8319b4337802c9f7f154c323860e9f1319a43928f889f7b0fbc1ea4fbb8f46171a7dcc35b07de3eba7dbc99f12d125f64be86ea9f6b10047b64fb388fa1a4a7d8c96b131224da7d7c6fd0df210541ea4fad869a0f2a7d5c5530ff2191c0a185c69f531d6c3aa8ee49f4f25144da89a69f4b1d1c14c4fa381fa04aa7d0c7471ee521ce4c388729f3f114c2494f9d80760aa412482769f37055c07c8117046e3e664498f97934a22c20c1c5530c1106060c1800703013e5608181010f493e4e1aa83d49e531fdc7944f918f2e1e8c2de45af8b5216bc3d24f8f8eb614ba2aec10d0aea180c2ae4f8d8072059c03d4f7b8d323dea7c5c04f08ae12dc2484eab9d563abc24d8eac9d5712842538eaa8a23144422b84909e4f3c9c24b84950a0a114c2704f278a223c9a7c4c82305961c227c3c16f1f013e163a28f83896e1c227bdc04d1ef53e0602682ad00f53dfe163872b1efb12ec3844f7b853200ac24a4f79809e01ea758c7570eb63ac27bbc66b103e1fbc3d24f75836a06ec1c248bb934a22ea00ac04d00293dce154804d04920a6200ac299002a01ea487c9a3121d3dc640f87e71edd1dd640a88ed11ea21ac43489a7129a17dc2fc87750db220c27b7c74b084a21227b6c81d0e421f1441a4f6b877a0efc03d4f69902e1f7c20988449ecf3d9c41889a710d623b44c583cb0dce1e1a7b3c6d50db63d963c383cb1ec7263c4cf88f0833b1d342914199833206740164f61936a23b27afc28b06620c727aec867136d3d6e0a1822e9e573cac3074f418cc21ee438a8f409eb3207439487c7080220d27abc35507093d5633486849ea71fe43d242e586420b927a8c821097618327a7c12903993d360bb83d29e9720842a986430982181a7a4c8210aa6190c260860e9e8f09c47a2c66908e61a2a7a1c9b711df26ac4774f4184ba19e279fc885134624824bec9ab12f93cf61a683d09e770d6c1b082989e7320642a086130be93cde22987bf0f8211d279ac81902ee0f3a799c7c710753cc643489bc9e5f18343d183da9e5b1834795c5590ab600b2794c66b0e8e0a5c3504f2788ae1262792c7f3109d) (ReplayFast.packedGroup 6 0x25d640d8f3c8903011c2404483808e120a23fc04708fd121e0238486890b011c24246918cc61a424b9c9b512fd25964da8964926326d44984863930e218a484c9871211231e4c388c6917b261c45e487f930e21fa4adc98712e9235e4c388d69117261c4454927930e249a48ac987122921864cb88609227265c4b94907932e241a462c997118922864cb88a0912b265c44a4901932e244a475c90111d5238e48088e29273256c49c4979931226024afc99f1339237e4cf88de925f267c4974959933e257a47fc8ff12b1255647f8954921b23fc486497791fe25e24a1c8ff128524ae47f892a923323fc48c495792ae25da47ec95711f923664ab88d89193255c46448bf92ae22fa4c5c9571381217e4d2885e92a326944a84905934a241242ec9a310b923064d188c08f0f26543c3498593261e1a4c1c9910f0d25fe4c587868dd72614375487793061baa43ac97f0dd5019643b806490df21d4032486d90de0192432c86d00c9003e432800e90c7218c007486190c2003a42fc85f001d23de47b8901137e21124d5c72f0cc63f124a3c637082205dc1e68785102e0f3c374877f0dc621144db89ab128e17f21e5c81b07950f4e40d83d2879b206c1e643d190360f42418c81510613d7e20e8f5e908b205c42245f9903217e22fec8190bf917d640c85f48bef20642fb45fb903217ea33bc6610ced115e0278456a163012485849db8e3e276a83ac04b20e942fe40f90bea0b3207c82c5015809240524b4c66b12d128162998a04919b1c744664fe78e563f9a409c81d1025164e0278592a0730b1c81c4fdf903e3f7a804c81d20113fd640f8ff49fab207c7ea4fa5809a3e927d7c35b1f5d3f8e40e8fe292f719a44bd4fa380723e8a7cfc04f1f3d3f6e0258fda9f7f20847df41839042060a7c9c8231f25144602785109ef70abc7bd4f6f903e3dba14cc04d0531125602784948933013c24c4493809e124a248c04f0921125e02784969097207c4254849903e2122426c81f1099211e40f8846909f207c4274f25903e3c9213ac03b04e9182e410860a8c13208430443dd90460f72307c8210c1d181e41086068c1b20843064837903a20da12ac66f04a9116e336845a8d4319ac35041478096051a0a4c04b02910536025814c8297012c0a540c78092031a095c0390255051602581448d0f19a434346898cd21a2234fc66b0d3d1a76335869c84e700ec139427b807609ea13bc03b04ed09e601d827888eb00f423a43d590460f521ebc82307ad0f6641183d887b7208c1ed468b8cd21a2a41dc81d107520e640e8838906b207441a4833903a20ca280c0490a012dae40a8b6a97cb20545f24fcb90423f2a4ecc03b13b11a1638c8684a02720848094f37807a3cda79ac3e502ee1dd479a485d90ba003a049c0930e11433624a866d08b21e92865c7a5021e431a864c5550aae00b2863c701218d424e0ac9092a18f1bfc04c8fc0a18b1cd4348450181ca140c85844578a02115c24950b98f1a1e4c40850b18126031a829c66b052e42e25b5c81910362daa80dc7bf0d8220427dec71504ba0b8a79dcbdf0c6e2afa5f2c819102e2f92548c7eb0e7e19ac35d901a93b70cfc03343b18762276a531cb910c722f42530c2cb07ea068c17c4a178a96163a507cb910c662f7a504c5d90b85281639f84b70a3d27d62ec85be93e71f042a687a493b70ebc03d49d980da007413b48ed809601341d148cd8e7e14cc3b540678e7e14dc3b54015902601cc0338a77125a1aec4ed8015076e276200ac3b7102629dc01e868513ea0eb4531806f00e601c449686bb002a019c19a874113b61a8c7b88fbd062e0af43838a1d140a23344f9840f20a523363d886610e2e205412e83491e7619dc466840f12be26d4507899f11da262c3ed89ad07a21e1c41881710bd614f4308860d141128163d886610e2e205450b8a0515220d1c3f1825d0cee23344af89b5133e23b44c589ad1e7a1e1c41881710bd614f4308860d14c13ef63d887170e8220542058fbca0a71c5c40a87b11f7b28744ff8f3b858209741a49053119927d685889e293b70cd43a082d1082e0c5c79d8fbc93b300dc01d83df218627644fa83e713b5430e19e82fc91b7236c1b546798f621c4c330881512ba236c4d3867906de15bc41850c18cd642e285fc7e720b1239e478899f11ce0e42466c66112ba233433b82e30d460c843b350bd8fce3f4a470c8e111a3262446850bb89623ce285cc6bb0fd225a285bc6bb0e761d9a48fc989123d42d61b287a4a1670dac4b0c96113122382858c03700760cbc16382f6a15f0b8c856c95f133e233a855c6fd0ed5263e4cf853d131d3d8e7b18786a1530a746835085a10a0192847c301060e0f7282dc065210a028282cc73d1091414e4da88ed079525a639d869e925b1d0482c46858cd21a1248ec969133e2472342c7bf0d821a12409d08f006e00ec01e905b0d4624b4382870320a61d8c17b84e90c2229dc4f18713076e1ec4330881313fe0f9c12e8831213a19da853c98912c1221602089a3110a02ca05ac041016902de02080b6a14b22d411d50a38e6a1a3a297d09f0a5d42864938987116921c64cb887100c9427e495823511fe22da820d04100c942764af899f1359426e0b0807aa11f423c82950998b5a16cc1165097927622764d1889ca0bb05ac82e498d9356)) (q (ReplayFast.packedGroup 6 0x41028dfcd5b1a021a346b946b590de255c35a48ff91fe229a864d0c90b81097e123825e85df0bbc13a51bd99060da46794623807a00dc272434b8c46180488c4259869609641b7442986b610a28ddc15f029546e6449889ea36f1d1438451b583d637728d9c8df06d946c61a3915e8c47188c5ed51af88360fbc8d650e78f66439a8d6c3d707b21e5c37e8848a35721fc44b442988520b441ee513f96462fa412e8af0886310c489f51a9852e0e8a8d3c105028d46961a38390a34704bc1c851a18fe610b4424519f86b61e928cec7cf0f49188e3148622a3371ca48ccc4011069465e1ad841507a9450e3a287f5091e1a72892c3f121fb0d6c20a90ec974b09743dc867697071ba41e946238c4607542f390fd17f62d6e1d6915c95cb0fb4892462397060e1c2f3861103aa2b948a0914316b6193c5b881770bee188c5d24b5b8c22189c5ad5143870e07542f38ae5129e40848a1840d069a05dc1e689a307be0b047b78789106a1ca45785143870e07542f38ae516e2450620d83f12282450c41a51958faa41b28c9c7c907fa20d28c8c6db1061463e16382f8a31b0b1c18d518b858e1c228c4c0d30141461e0bb83d097072d2c5b1c7f31edd2d6e5c1817716c640b45ad518584ba0daa8bdc5410bed2e0e2fb85f90a8212c45c150fd97f62f6c55d917b21fa45945a5861108262dc41a6817722920f8c1db8b22a1fb18948bd8b4b22ae20543088b2321fa2eba8c1c66b0fea1e927c9c7451f2546063e68f54a2ff1b942fa51618f6a1c5c8b0517ba2f62ff28bec7e7109545ee57290d4a2f3021c01651778e96211a8bac0ad04e20bf28b9c7e90d4145c639a915f13723da28abc41722ad45be196844ca2db1ce47b4516b825e16962e585a4a2d31bf41f54ae595ca2aea795c15d02892b965728bfa929b05dc79585f70dc6253287ec5410fbe0d1c3dd916721fa17d2572cbdb15ca2f945fe9165169645a43128baea2d31f7c3d98541076e2c8c1a391671e7243f637086e521fa3da28b3c7df129221a483689bd0dba3da28b2c85117f1458e3fa869ea2c30f9c418515f8cc61f8c836515d97f221445fe515b8f9e04a42c7515985ae0f627a3c7cb1e8d455e16883ea9caf04bc72b515585820f9480e5153815a1cac1639151865a0be2800c14d1fb6041c1eb4f3592e6269a572cae515753066800823295cb2b945ed4393869a0e4a608c0790bc92b963128819084a40a43088b4b22a20d340bb8ae5178630447b885410cc61f8c60c85f70f5a43ea572c177069a103440c881f1e6a1d2c7b78f710fa21e4c3f88659174a12dc79585f7057a1b9c4a4870920da1cac3d487b315c945462128b7107de44fa8a7c6630fc643ea8a6c70705f12e962a185411749452e1a683cca2931dd41e6514782c6052a8a2c36b11c61e1a8a1c6ed0dea27028a0c7890f22212437e83d4a27f1d2c16889c0a27b1f3c094858ca277152c2c6513988da1622178c2f10e1144de0af8144a26b01d42f2513388364482898c72308e944be25d911ca25b0654891512b85820d241e851298e9a1c22893c16d0bc5449616583d4a24712ec30f860ca0834104295512185960faa88ac7e922293e4e247851887d70fac7c950c58d72431288fc41721d9447639580ad09cd446e3dd906ca2330fbc7f8511788ee1a7288ac6b92221444e2a68588a2231d1c34e510f849a09ca797c19507de3cba886c4530921442e30c854d21c611cc2f181690b2140360948357201a1642884c5a3220f24e44c25105855e1b42881c54b0b1102e616980b906354406231890d00c943fe40b84110692211487ec98d136d43ee4348984a1f3172440050f7820a05840a250f585761b2a879c86f119209fa878c31b063a0b3c14c50ef8a86172c79c89358b4624d44a450ed85a20f5247bc41111ee251a46dc25d11b5431639190c4a1d7152c23986250b1143a67d38830a1cf1c5c41850e587de0f52871c54d0c3211cc2c450e190be221a7f5c7231fd5437e04780c6a1bb100c41c50db86660cc403d50278e42409a86cc61921af153430350d5884a434e3a5884ca1a3100c7b650cf8e461f2c862c4731ea9430e393861d1065428e3938834a11f1d247ea507f8e4e188c419505d8c52416e3938838a08f1c9c81dc629106540d623b868ea05b150419dc4b10be90cde19d833700f540460828144a01f154c3034ff98e2620c27e8c749108d146e37d851a9f9f114c24a4fc590ba219246dc7b911b53f0e40b8fc29f630d8c8074f8f805e416a7b3c82120693d3640a8f669e6b0b0479a4f3d8cc63ec2795c40d20593c9e4108f2a9413036c82349f38fc240424e0c81f1ff126d60278f26934b12a47c749a390363d324cfc6632189267641089f2932f207c7e849959046423a4c9c04320fd264633190a293131c7c8614987856e41724c0c7eb141125fe40d903a8b531cac7e7455d8b5215721e7c81b079d19d63308674822f00c408b468f8cc61a3a130c03304c1098e019826284bf00cc12f4469806a11a2232c03508c9118e01a846288cf00d4233409d805e027204fc02f013d028601780a0826b010c09a4133808604ca09bc043026d04c602181308163010405840b3808202ca140c04505010a0e022828284ff011413f4287808a0a1a08ec031023911ae01a846a850b0114142411b8062046a08cc0310231) (ReplayFast.packedGroup 6 0xc2618083090e114d9607c856f24854d8e10a91a6a6c31674099535f85ba0272832c23520ca17329aec8c905054d6e0158474a6b3054c07d81d720c604c29abc0f902b215ac848c119212217329aac10520e94d4e14e824704c54d4628b90dea69f054407b81ef23dd000648a8fff000211fa9a6c53b26971c742744f99846a3e6408c53498a2e44329a3c08301614666394878d23314d16636868d18f14d0e2ce8ca0a683023c7e053398e024ce299fc3a725854cf602581051f82061c0a2533b819a316a99cc2fb26460be299bc68d17e14cd6634815919a52ede3558bb6a6670544998c0f702614cbe0878fc0a6334c546aa84a31ad142a698c90a919e5097e1b4825ea65b056c0ab8c7ca657225c08c5329807600dc17d532781a64c96040809ca64719a433791d0a64305a42be85e4a63f03740678c5aa63b083418f531b86d22c6298cc2a50542337298bc0350066339a98ac4ab094e3532989c0d301b630e28ffc89323fd4c461bf92c2a61f01140208c4ca61b4c3468e829f1a0d4c3615382a119e94c2e0b785e4a6131d8c87a530798f2167463252fb81a6020497d530581f2424a981c97911e60f425dfcbbb0d4a2efa980c133212e173297fd06901614bf6069808103ae4bee04e92f990f608d297bc89d02614b0e334866f25854bd697a8be70d5a2fc297ac6a70d562fa2979c67319994bc60a98132a5df242445152ed808e010c64b52eb8f261e7c335866d0b8617042828492a5d315bc58c52e7817a147a972c6e90bf54b8e334866f056a09da970cccd0ada334a96fc50d23a94b7619f876aa5b719a4336907f08e94b66334866d0af611d296bc66b0cda16b424a433986720aec3b352d58a86457a95dc03925754b4e4db88ef07994b46334866b00da1b2a966c03725994b3e83685630ce94b3637f803d09d14b2e6b4875b1a394b260b7807b056e0acc17b52c78c722a92962c63f17094b0e1598276a0f320f483e9078a583357c6b8859d193d4afe1978766a57b2f4c23e8b92a57703fc0448fc0a57319a433580790d954ade3c68832a56b253c81083cca56703c429d52b18326063c01652af8e92195479252ad8c5e2d92439c8730b994aae37686f506354aa61288364a54f058c2d98148a54b058c2d985e0a547114c23a45bb921225022dbc5b70b761e92950c2ad05311a6e34c869b10213e8e0ae8fa2a53f0924139507f8f8e41fa94ec36105aa0f5294dc68b056a3d5294cc72b05f54a1e3f392868ec303bc078844c8ebb1d843ae8708845f012c024822e9f931e8c7e442d78e0e0b5416b8f269f2712dc2998f92a52f12ec3035295804e09da949c73b0d761d92948c21b0cb94a3e33587f523394a362c784dd0b1946762a5919c8edf0fc4804476d8ede1bb43b6528b8cc627ca944c7bd20113cb60af81468bff1e8c2ff86031e5a0f7227dc75509f54a1e20d8848a50b0d1c3f28972a50705840a55281883645f27e4c60f098e3f2293fc48f0fea16f2841c8712105467e3f6919e9f0b19ac7c2527d88ba19d28cfc823233d3d163e58f44a4f70354193809d24f3418446952778fea1a7293ac35b07a949ce35b873b0ec949c64bc898284f70ad413d526f825a0e42936c47d1e7949ae1a987a4a4d30b041e5526788e61a127a3c72b1e8d09c6138872505e9499631284730b161644931c54b0bc5498639184e109d23d5407586c500f5497e2a6861b227949760ca8fcaa4b705c41e9525988e6164292bc55322454956363801500f5494e5718aeb0c262bd28dbc49509223e2c8db52518292493e08481070f49462e25b874d2315493623f924b9232223a924c2cf0526491e3a3831689d7058c2d9814689c713ac37984e2a13f036c84f8528a48b0d8416a83daa487126c2278119243a118a920c68d050148fe3928686a47b0584156839d078112163468281090a24644654f8388ea1c8c7c1523b918209fa91cc02f01ae21928f5d1eb10d948de0b580e1239148d61bf812a8a432464453451b8a361482919c743109d48c603c85e2a45f092c384522d80ea178a915c0eb0a7548a690e8118a44f153430d818b0c11436625d90d8a44b1e243ca858ca4471d2c21d884ca4431bb437d84e6a43f18942c6518b8e56462a90ec90d1135486e03b853aa4331a942325217901e1b3a442c0831109485625088709f771fe40a18fbb0b89484e3fb8747052e1a7a26dc4cd09b61c22908c04d02ba03f403d828b0289483e15d880f0da148360ac80f70b3a04d2905c5e30bbe1f043f487a4a413054407b81f9023202cc44a88888217042c3d2520781ee0462902c24d04ed480e33f8276a4031a0436851ff822e47f6003809ca3f7203c2f251f98b2a177a8fbc39f072e1e9245fc8bf110147d68d58118a3e703e408c51f18a0a16e424851ef932647b644f91eb912604628f4c5e923b1479e003809ea3cb098c45cc283118222e28f1c8bf113147862298fcf0d7211d28ebc07f23ad477e8308886a3bb045c8dc8132a3b701fc05a51d78166475c44351d981f605fc09988a11155475e830809ea3ab021c06f80c6a3a71304325860ea3a30ac413b51cf8f9e04a48e6c38523970acc13a51c9807a01ea707cbad0c262f626c2ce0f1c160b746c251c78c5e2f5a5a1c7d90fae2d0a8e2c34d1e9914b604180b28a4f149c02e852ca38712a46b451c1853a))) (q (q (ReplayFast.packedGroup 6 0x46125dbc6ad176d4e563319394a703055c9c052618f7e4982905c66b24153f0e3318fc29f631e8c7d85429857250a2a05c4a528150c760f2831ca743054c9d05101893644021c1c1670705000602380009f33055c7cc52658f964992877c7d721dd45ae3f2916aa2cf205c8b35171902e45c2866c04f219950b6254942ca76303ec9d853cf85424f3a9ecc0d127b14bbe24f92eea6fb020c9be52ada55a2da2908c0392421442e3e5910a929b18dc4a648f78c6e23da7cdc0311f3540ce1a69032a87b127ca1e50578096415a9bfc0d126fd4d7e06a935ea53f034494f5379894e4de29b0c15526c14dde068937684bf0a7412f52fd82a64bf219cc71f06714b3637792cca85f055c08c51d78196475a91bc2bb246d49061509240a42f0aec90b434b8c560d2a8b2c85322c927ce39b89f2934b03744d252338fde48ca9e2c16328854efe15a93c4a71f0ad4a175203856a480a9b3c2b3271d480615a9200a6a30abc9df533989824d9a957c6ef26714a2e10c9350a46b059c91a52738e6e4a2a8edc71924e545d606591da85df0ac417750c58f7e43128a9c3ff22a545b631f916ca1c71f2c871499f8fb6267a4c9c151132526463ed89908abb11542ae443988724aba409c6f1102542463a680c5063d40ce160840f079510b6216927486af0d641ab4fb59f8e40bc0c683da9383056484846d5815a19a425d8f6709d21c240c7819308de40ca2fcc6330bf110062008bab0daa2b8c38b871117662ebc3e2944a8dab3ed45d9870f175e51245da873d0daa2d7c16583ed0daf106c4e046d5a8a623cc2008bab1f6a2ecc3878baf067a51245da873d274e2ec438587670d6e2eb43ea87a90dae1b5436d9175289e260c1e5840b109250247ef87f317422cfc2a1901d174e193455754539f6a2ecc3878baf08022eac385833d28922ed439e87670d6e2eb44668b810d461b54369896b13e62e84a28c7f11edd513e1a68349167e51361d28b16a2eb0f7c1f19175162d51267da8bb30e1e2ebc2008bab0e162144a244fb588023ed45d544018e161c543898ae3176610043148838a897100c80454499762511e360892ca88b1fdc35052338ca648ca1a1c2b70685510e2da8148a8834f7c23a543f8952037443245878a0a125a2bcc5790b0e1e92a1ec59909e211faa1dc04302aa21c28c0c273230209d2a1cc24704c150de3df868686230b4c1888092a86b1a64249543381ca143410c90dea8631d3428e542f8d0209daa16c4f50a513cfe79f8528a3bf1bf43838522816b4f8c8ef80b4a5f34be49f1542b83ce08caa14c7631e8a1b42a13c87b047950965f0885117bd508e2118228a8430aec7bc541f91264e8aa0ec74f0655506e0ec9346a8331bb437e82f491af235c45a54178fd6171aa0ac2b92045025e04b80950e114f9e3e593e68d2b0b3c01645078d2a141c24953c385764f0a1abc3570059504e4958526a82341a405a52ff846a4bfc457540f8e7e12dca06c71d0e11415e0af9056a81716ec23154098fe24162a03c74b08762122a02c191031a3f023bdc71d096e0c2450247798cda19ac3cf8793092616f218ec0cd111202da18ac31d0dfa0c52375c77b0ef21baaa01c6b924252e16552865317095006551865516ad4ffe305860d0aa6197a9fec85517f510561ad841515c944c689884e6a7f719b43348474a7f3038486f53f78aa6191430353f58e3a0ae43b191c909c14fce23e86a71e794fc6323900ea3db03dc8f653ef8946113c278939ea40f054490353ed82c20e6c0a253eb9ffe25042e853e98a363f3c7c587450a3d4f9e38c8686974719cc5d153e590e222240584485818e13b4242410d89224e1c24a410b821a042a9f1c07f27c53d163918f44a7c7032c04f53e1824217929efc7230d0d4ed627893b4a7bb091c13f53dba5f2027a9bfc08326fd4f660f8937ea5bf087c96f53d78a1212429eac517041a47529e9c91900c94f463ff85d0a79f1a3414253cd858e0bd217ec16d0bc90bce17986f505f94f2e09a93c98a42120a977c56d089e48349778466a78f05b49b853c58d021b322ddc5bb0b994f0e0b7880f07814f06241936d08cd4efe34c8298a77b05bc2f153bb82de203c2f040138036004c82b53b98102027a9dbc15703c64e829dac49d08fd4ece5608abf10a22af29d8c15303ae418c09953af857601ea9d6c61b2663153430651ed82a247b499851a783fe469a9d5c07f2753032c0595209819648229d3c6c10e321d9a9d2c4ed0a514e8e458823ca74303dc7cc539f8b4211fa9cec2b51ef14e6e2a68608a733011c90a53978026006c03d4381849a0d9200cc011003201ea1b9c38106e61e929b9c21526e547fe83091fea72b26344b38692a72714142d68490a7231fac3f48494a203011c2279100a71f0dcc13b538d85761b321c1c12b06ea0e0c3d2538b83c64bc29c4c4531f9e12449c3c7450d3d4e160ab91f2811b022c0468708a6e716c49b9538382c616c42ef5381806208f445888b311260016438800502314a7e27a81e701650aa6154929ea6ff13cc059537d83d602c29bdc1eb0a5947ae01891eaa6f3113c3468480a6ef01fc04e52dd8e3e4b729bac7c7106d4dce0b191a6a6e300dc073807a8a07140c2878708a6df126c227847f08c64db64828910a6d71d244275369896e1d3428c508f8c9e423a9b3c64b0c0d) (ReplayFast.packedGroup 6 0x2514aa5906d0ae253a43308d6b08ba2e4c5f781c70e32542221cc7f320b240a421c954717b53a263fd855f0eea177442888572a3e45745f08ac117a6196c30981770b9618c47448f23034e06cc798551f8fe6212442587490cb11dd642888570ff61fe43ba824102860e94a8c915d17c22ca430983e3069246a457b82c122c2269c4a28f6107a205c4114862b0ca242ec5c951a987fe0cf4226435da3520cd4794835d06be547ca4347758ff2214442b87ad0ff655cc5b1915d17c20cd43098177074a2ca41f18349119a549ca72877510d20f444d89190aae72b0482c8abaaae320c436c9484aadf1fcc82c556d866a0c52ab5c35b29f955a6062822caacf3d2c0d38f48aacb1bf417c55638c3e4a5aab0c71f05ed557e237845a8307154c0c1860728d6064c38386fb29030a44a40555d8e3e0be2911c33d0e3e40e41639222aab73d841a483e30aa60b041e8955982e2448aa62c6632989555e37e8fe4aaab0b04aa9d15315ed53f61f794fcaaa30fbc87e554f8e6a1a4a7afcf5f00f555363178ab088530654214554b8f5a14fc2e587d71a5a41b2aa4c61f28cd551e5c68bcd17e212c431690ef88fa43baa50cb6b0f5a2f7c5ba8b27157e2e445fa8541069252848ca8948aa8b3d848c35543839a074c044819eaa8353fc03d553f812e0722a9ec0e1018d54ee3f9842120b152fe1ae94beaa6f062ca9b4593858e164a911d1d505f123fe32692228c8323fc32055398fe21e92a9bc647030554d66018abf0c7e2e421bbc3770f494b36336866f20264b34958478391de1e0c4be55338c0e06cc30753f7a7ee1bec7ea5531807600e41c2546f82ba51ba7adc4351eb554be31e8bc6a05b18cc816552d9f9a45faa8ac73f258f14cc3b44969903623bca8a47f78fee25a2962d2c50c7a4b1a962d2c5156154ae41087411efd3d767ae833aaa5314e47c05527aa4e54a431f8637171154a65f086351725549e5608ab50c662a927f7c7411fdd54965078c02a8bb1d04a2e55238b8216fc2aa8492aa4302b40e7477b8ef62332a8fc2d30919547640f874b1fdd19163f886451095546e3248fd0aa33194c42550c38f92430aa8bc78d10693f563228fd4aa2b1e0c4c64b858c562f1c85d8b84aa2712ec30f8695a246404c2ac855b0d2a1c22311c03d006e01bc9a68622aa231c7429994a8aa1f2d04a748b3aaa1b2e14552864f15612e160ea86551709395e2e58e56aa1711dc23e8f2917e9542629984b709c9541e1979505858e3f92a81c2bd065e3f929b5c65526d5414642f815120a110ee3f8874b087554062d785dc8877194c21d54ff807a00ec34554fd83120f5aa7dc74b087710ec42754f9858e4634a4091d504920bdaa7bc4bb09cd53d60b3812aa9e71adc90951958cc64652a78c895124953be37f87a4a9db1ecc40a945b8a7e52ca288d45b0a2251a23c1c6e70f060f2aa75c4c10c1553a631690baa9cf19cc23254e58c2645eaa42c6132909538e3c7860ca9c31f948d154df895614a29f5c4a527d52bee21783d895f32be43528afa8917122ca6ec7e90d39536e4628282918f231c45a54d98d46484aa6bc04d009e1a828e2c7d9238953563098635205952b62a094ac9247248c29454d3816653468358234a7b7020406993daa99f1c8c7aa54a182ee5282a3ec7e10cc612c4316847d28fa21daa59c6632965533622e84af013613a212ac35d04a942d6014802b21691a561698694a99710d48d454c98cc61cdc4bc54c78aa61e92a62c73710d5530e0a18228a98300ac2379478a97f0d7c0165463a8d60b3ca3154b18f5a52c2a5ec74d09821c22a5dc47509c552e61cc831aa96f036c9d854b580f21b422fdc8f10bf61b9483654b38fc241b2a58c6630faa51faa57c81b1292253c83690210dce0f4aa56c4b10bf552ae75a8de103f2390a792c03b006e0bca21bc74b086e3c922d2c7d70b4952a625b84e6a94f00a40cf54a58216067a7bec71d1ef938f674d8e6703de38ea6edcddb1c7a07e475054a3820a4fb26e3d4a31ca6079c6e354a383c6077c6f854a18a8218d4a4fc4b10bf952760f38dc49f930b441ec42d785ae3f241ed549b8f2a183aa4cc4cf09be1c22a4bc6b9292b1fa434f54939bde3a7c0ef8e50a92324ac294548f8f7e1ae49ef548d82d204aa246c04f091a00b260bc6a5182d522e18b83150e9a437aa44cded09f23b72a43c297248d46a63fb91a8a8c7518c3034c098d563022a42c5410bf5520e0258049045926a64d487070c15520618b9015063d3e467c890750b8d51fe40c854113194e563f2866308fa4e544c2838d28fb24e42d3547b818a08aaa3cc68b253609caa3bc96b0d253fb63a68feca8eb0b4421783dca8e70cf438f876aa8e305840a3546f81fa051aa36c34d02ee150c7b1914a8b271d04197871f0ece0bd4351825728d90956167829104a9144679485930a221832a36c7130f6219daa35d46925621824305855b098e00b2a34c559098a181aa33c4bb015a519639584e8a8c71e7c384530390364c0a8d0c2bb0da110b68d086fd085951863f38848a8bf1d04163832f0e3e0c5c7ce82f4a4eb0b2c93a545d858e1c7c384545b89223ca28e8c72b2532474417c5459907220dc37687891091513e1f0944ea4d30d241f09268a8af1ee4a2ac8f128a7237c1b5544f86920b041e5944991e2510e46f91858f72)) (q (ReplayFast.packedGroup 6 0x12d440d87ad05820f941e588f1204241b44d990e70ac215947748e270356448a2d1c645205212d40c187ad16922d043ea853f0b962634499885716963f7c31586490b4611f459d4e7d8f5a52ba138c2c704e112ce3fd855f0bba206c574910715390d460c1834d169e0d4432283c790a22d421a8c183069a0d2458183fb0ff6157c2ee8b410b963ba442b83e5105e0f1c5a58acf1cfa3c421a7c34f16d60d442598b7516d2286c6a1c85116ed286e2a08b750f5a40a45b794b1232a24cc4a48a1b143f215c5b84a1b8a8250247ef8b650c5645aca74940089670d443ec834f16d61eb42598bdf1336300ca318855157e2fec12091a915ea286c3158a1f0cc6540c5fa4a1f85821504a3f906d11ca23c41e9817124de08a250dcbdf28c6150455f824123522bd450d8b2724d223c4810906d137e1b744224a1b957e09041fd8f30933715043ec87ad20522fd4a58893313361dfc5fd86ab1ede1fc45e885cb10011dfe8148bf50fb21fec2af94091fbe2f442ee862b0b96441c2d18abf08fa19545c844b38fb21eb442b885109662ff45f08a7b14fa15043098f4d07c60f945948af72352090c12283b300f512ce3ec87ad20520d742a086131e9a0f7c1f284b315e22fc48ca88f112924b940bb8abb048245ba259c5410f5a1f643098f4d07c640a4a048fdf0c5649b425a84b28ae709048d444b58ff6157c2ee86631a86172c5e544b39fbe18ac3fd855f2812177430985410f5a261443490bb29ca54342e585731f363a8c120844b119a2a921aed0290fb21eb43fd855f17b62f64a048fdf0cc617745e3862b0a7e172c8838985156a24e432a85a308fa2e221a8c34f16d6060c3d687fb0abe2d3c5a28b370a82215c4288b4b16a240a4a0490591fbe2d242ee8b410fa218ac8ca85cb12920d74a8781770caa2a821a7c1832a161fec2af950106a20d341a78b751436287c42b885116e22ddc81494091fbe2dbc2ee8b650c56172c3bf89331f9a53a479c8b57096a12cc299800f28263c323bfc5cb0c560d343bf878522d6168c23e9400aa03060ca8583450ff6157c5a78b370c260d2458183fb10ae21445a58b5120b23f7c40f94090f121e4ca808b410b963c4477483e5078e2b3c73ece7d034e46a2972d2e507a5542e5b4834d1689540e601862b2a4a18bc7c98bd0a9ab540c1608af4a95f14fc2e58d4320d952867b48f4307a5518e31b926d881a0d3440d854102ee44242fe922f8dd21b947b189a2909b1d2432a884ca20f0d342e5853f0fb21eb4206916b1a86441a884c40d069a05dca5748778e2a21da856c3351199416e19e88cc9fef42b47de4f6d87fa3db24b0c96106dd3ee620892689ecb0cd47fb4969882225a493486dd1ec525a6208863d12d226dc4224f5f866a1d043b584d109961a2c91794788ae71eb429f85cb12e615ca79ac2c112f13c8e83689490be935be062874d10973fb441cc70706351dd638d91928e5b09748a24183830618a40c1840320b515c638d8838885b3d844ae435d9036350ca57906d0bfa23c45c14183883a0d740c1842d08522dd221cc739108910b61ae8183085a300c42a8bfb0872062c53c8a77125d10e61ae8821030610b4601885517f61f4c40b87ad0ff6157c55f8411074a2c9c1a484390bba2f4429f85cb0c7a35147898d430cbe41b426088f124d2517457a443983060e94593842d18060d7442a8bfb0fa60cd43ba8c03157e10445c8953508721ce44228af5136e23bc934435d883a060c1ae955116e90d760c18bdf0a8210b4601885517f61f4c53c8a770f5a1fec2af83a5164e0d242b8835d0bba2f442e5833507560ea439680c52556019c03d472d97be300c5e8862f102e2e4432b950b1ade44221aec7ad030610b460187d317be150442a8bfb074a2c9c2b88143048246a457a83e105820d2440b8a7914ee0d741d58bf50752465447883d102e2089405d807a8ae30d245ef8abf1e7610440bb94af0bfa1b8437290fe885b060c3f984212a762124425902917f61cb43a4862b17ea1aac5c8842d0c8a2f4429f85cb24d910b60c1857116ea0fbc216457183061fcc21088490e9240a45fa953b17f61aac42583a507862f7c2a0881917ea1f543318b910f5a2c9ca5083490ca626345e8896724e5060e20e818286b71adc3b3418386b6215c42881830ae210a45bb45718fe615c20c1c85106b6215c5b187fb22ba060c6b5c18b1ad53a266a18f649ad729ec53e892f8e82208438e95128307060c5e987d70b961fec2af85dd0f5a0cd41d28b2907c60d2449788cd17a614fc56088151726197c21c863b15ee35bc79a90e6925f1d0453d8a7d1042184425d871d119a197ca314183866a060c3bacf4b1e9206cc0d3844c83070e9459483e3030610e457b90e72ab6269a21cc3ff2445060e19a83ab0e8229ec53e88210c22060c38e95130ed650cc29c8f5e86b71074428885708720d6cab58b772ade2dc21adc85110ae1fec2af835b0fe61fe45f08ac117a6196c5bb85dd0b9618c420a83ef074a3c0457b83e716510d6eab9857122ba2f845bb861310460d6c20a83ef15ee0f5c8cb81710e020e945949161134e2514a6a94e5172618ac3bd4571a0b221247dc8b708873214442b88150f5a1fec2af87750bba3a24120843922ba2f845e991a90a82184c2e587d715ee0e941f290e7165226b44d38349125e) (q (ReplayFast.packedGroup 6 0x5740a441838672100c0c14339a0ba060e19c842508de060c2594cd58982181a531c74724ed11be237841706711eb612e8af48037006c531446f8b4a0ce42378e1d084a1eb22fdc34d103205dc88485fb25c908e63328667047233526b5c8af046d1eb62b089310fb20ce43d68d6b1806518c2118abe9ad7150419c840b0f5a184c42891c514f60f7c1f183e516522bdc19e8fe50dfa35aa237c339084a11ba72bc6490982526ca8d4e278e3e1d9a237ce1d08de5092311c62307952bbe1f291550c474064418446f8672108c237435b8e760d6a237c93106720cd446685610976187c9ff846f15dd158653e885114f111be4988335119a454c1a687d90672102c2a9846f18062bd45c882c10ac111be0c9818f02e2187c25d862310421c7449686a3066a23348a9874110360ce420587ad10a229f4aaa8af717263f041e9871707ca3df447988f120420b3c853896b13664ac44188e2717de0d6c2378bf708b61cdc81a4e278cc24b3a70ec33916ea21442128b769ad71c7c4f94d438df60c621c7c27d071d1b56aab86d497970b249c74aef8976187c57786238e3a188a5c2c61f2a41188e01e80372a12188a577c71d0e822084a898193031e1c7425d874110423f047be830d059e51ac958865f0a661384229943093370fbc218433986720fbc4cd4a6380d604aa4cdc3390862266a50fc2b71f19266e19c8fe11335266631b899894370cf47f349f3876a0ecc1a0807b0a721daa4cdc9310672060c3fd915705a20cd43a0831707de113412182ad078126668b385f69267122422d49319d124ff4601491f8e621ce45c648ff8096012411246d3a36626b227ec40309f9172e196827086730ce42d2c40320b913f631094588717454c57843898cd23d7a1aec61d080615c219cc18306720e241c584fd06ba2d3c4988183168a3f7c81494090c562d245a085cb0caa2cec25890ee86bb0ce41c484fd0716206c1a6835d13362f7a11cc86304710d7619c838906ba103427e838b0b4a40a421d885721aa2f6c32a95468b4b215c55d435d881a0d343ec84fd0716206c3d6874f1fbe0d7481494090c5615044cd86130b4a172c32a877f066a1b4a3bfc9ad134e41b44a2917e8da709048d4844d07be439c4188aef15b61b4c9ca45cba15a19622d2cab11796453c5c244fd830612cc1c587ad0fb210342078ac118062f8427e8e88847322d411bc23700b208e227ec613066a13f42d290e72aa516961ef8241089913f619a87410c2615041a6881b135e26b44d3891f22be41b44a28bf70cc21b9436e8bef0bea521438c86b70c5605c43b48525048208ac05780c5172641f427e87f5222d0e2e0c1838b0b4a1dfc5a78b410a7e172c47f893190ae2d2a47fcfdf205218ac3248b4916761cdc23e93f31e7a2d1c351871912591dfe2d2838b081a1dfc47f8abe8eff1eb440d834d081a1dfc42b88ff15751dfe7ef90290c5619243268ab915622a9429f86458e6e4e522d2c1830966103c6018e89081e10346b58ac0878f1c6435b892c8717060c1c58b4f081a103c55f843b18050e2e3228e8903060f1c3fd840d081e2b0419a87410c8e09040c58229089a3efc1fd8707247a0c5a1c4c33903061eb45ba8b37102a1f6425a838916d215043bf873d1fbe286ca04862b07162d942d285cb126624c47e6899929d220045ab86a3126f14cc7fd477f943e2dd21c4c8150c8a2d941c48a1e8b47493c0a643898a7e060c59b87d90f5a3f7c814862b0c9219345b78b5715461cdc23e939522d60e24a3b8936896b350c5ba44b3878e2d3a1a7c8ef10ce46441e54339869e1fec2af833916ea12cc2ee8b650a7e172c42b885116e22ddc39e8fdf205218ac3248b6f16ae1cdc23e93f31e7a3c245b686a30b0e1c643b244b386722dd41a786451a850d4618a82af21e10ce61a781830ff6157c40d835109660ce45a78c030fb212d42ee8bd11cfa26e43bf863d157e062c2d1477f8b96060c5a787d91036441c4228f13157e1ce43258b908b472f443158a630c7a130455f860f048208a42ad8161029112d619c84b3180621545fd84b513e62bd22b0c7390ac10d6e38c835a8ac3154c30f9563224654dc315817129422afa25ac4b30672300c0c18b4f06a2187c16085531e9654dc5c88abf22da26dc477955907a50ce625983510efe3a2425a873b0ac20ffc19e91a91e4a090c122833900f6214453e45618b4621447138af6896b168c3fd855f0bba060c25a8561235209048dd885117a6395c56045618b4621442b08af68eff12cc1a8877f1c3a3a263fd885722b938764288a7b14fa387439d8e2715ee46a41218245067201ea713c73b07ca15843308d1f17de1c6435b903e9c3b21445fb86630ac22bdc4f9c3ff23520904ab392228ac31f6440d87ad0ff6157c16083e5079623c481088df20da26cc87385610aca27cc1fd836d165127ce7748e1d02d217923bfc4b30b47060c1e344b386a2206c0c187ad2052191425a84b3169e2fd45e88b430a7e263449989670efe2fec35589f31722192486a44b38ff6157c32285dd10361eb42d187d910ae12cc5e6853f0b96389c57883ff1dd220bc30f8f109c4f206c16083e51d1112ce40d85a30fb21fec2af86450bba40a482c873d1fbe1e54315864d1c4e12cc1ff833d23523c941218245067201ec529910713a1389e3fd855f0bba) (ReplayFast.packedGroup 6 0x1f3e710856f1ddd1f2625b92ce8f871f0c0c187c92aae1f3c3c48bc1175d55ee35392728f9355ec3e4557d8a8605dc2fe47c98f921f3c5d9557b90ae1f0a568c46f07ca2b42aaec4bb0e3a5572aabc7cf2aae1f0c9fcc18317692e7e10093f8955b2d7c2288b3e95572e7c556862f15552e7e31b863d173d556617380d505c5066625d81991f7d14be0ad80db0a5d555e3e181830f921f3caab8bb2978721545e1555790a21f0aaaac1b109c1459e1608974a25b12ec766c61f27e11f3616e8ecc8f8755643e187cd180118d631a95748f9b55543e1871d0f9a459c5c747cd8f861f3439c95572a9e1f7c422840f2259555e3e1878f0c5618ccab18bdcaa9f0e945a6512da2ae2dca433c411079d1f363e18a7114ea1f3c4db886711de1f34aab87130f4e1e3c1fd912d10621844abb8bdd1e5e448caa78b7302e2062c5798abd082225fa896c7c30f9e2ec44db8fcd2aae5554417912d17ba40b4abcd0ad171d44b63e183fb14e229d4aab878f225a553c5b983e515e555de3098bb0aaeb42ec30990e8aae708540e4556f8fbe2112ab5c18b2245557630f84e0aab7205c1a68f631f595556aaa87c322ca555aaaad5552ab31e247b755578f921f0c5ff554f815a1e3c3c6878b0f120dcc1da954eaaab1f0c60047cd8f861f345f581830f9e1f345d5554f866e0bcaaa5c7411ef92f062129058977f109c82c4bbd8e3a3fba5dccbb917821a9c5de4bb7976e2efaaa3c73d0fce406aa9ac61f1e95549626086490c0d547e2369548aa37142c3845519867a5572a2fc3ff28bd1086210951ea0371c6436093a7203640943b250558e3e4152a87c09729495436047819eaa1704942c551d3898249da86ec62121b943263de903a9f7715340c591d29eb7062c7e54987884e42fa425c6a31749171638c84b708e614cc31284e086cb094c1b24489859e50b204ac1430ff219443a680c5086a3d6c116884b09120a4414585c5219202544c3831a8b8b05b403d4489886a19447dd85c52122122416994be909703143a680ef01da212aa84c54b0baa1702a81c07f016154060a581450fd6493aa7fc71b29fb1ef441954e9807a01240718342a9cf20342d587a4a9ab12dca60c53309c152f686c8669221616bc871417d90c622b40be4afb85a2062457d502f8e3a51d43d0902f1fdd52c639582cb07ea16a4056847304d23ed42745453a2c20f9c12e9453135944a61689128a367150c316833a85cb1c5425b85332a221cfc8d9809b05c952be22e94a182221642a4dc62b0c893f8e2038fe2a8f7165c400547781ee47aa88bc407222d3fbe4118feea8cf129ca7354638e465302a16c82129793df64108f7ca7b30344a16537d81064f622e5c0cf26f90fe61fc85ca9e7b1f7479e512f8c3e44baa2ac7db2a9d50963f89518a8271064a7e54018e3a54225d2c715174948de0249236a6cf09349b3500d8f224032242c2a109094ffe1208f30a79b0cb49e650b38e2a2e9412e90b2a7fb1e0498153f58e3a1d9a9f9c6b7219d4e563538c0aa71f1fbc7b7516f87fe45ba98ec29b05014c06213864d1fbd3cc62118f30a5cb1d5c684494f89620b0493846e79292253c83690210dce0f42967c5330a312bbe38b8aeea57f0f84580527d884e40a293cc40d07a51c8639094fe8dab3c94410861f0da909c61fd833d04e149de062819ca467109c91945fb881a17ea8eec0f723b93fee3fa8ffa970723bc7e68b82a4df2254903526d841e4c72932c71f0e824afa92dc24108461944a3d523d81a63062911d279064d3dfe410866b0e8e3dfa8e2c12908e649940b7858aa3671da427086a324f946462399466a2ff186c9cd516b82aa4c025c1cb830bf94176120818b0399400e37d84e89f271eac1a6825d24d20f84a2a49a38bfa1ba44d14451a0ba2144228840f107a1f641a689312006090455f917f17be05dca6a916b1f260f4a8bfd05d10a2400c1208abf08de2ecc41e893108a2103c1a6917f29aa496c7e5517f88de2ecc30d87d92321400e428905d08de2ecc41e85611262114420787d9069a400c55f94d50c4a45ac8d98bdf22fe268a8d9c40f069a3f2c92d919191e2408483889bf072245b40978b911e962f428bfc71d0c4a40847c989bf02e23d7c0e681cf17220494055873f0a66233425b93f50ec9400e82e883d12620cd4228842308993d767af86331eb93e4e38e88f32042167c4b589bf17a23d7c4228b910c561cfc29990031f2545ae38e87391722459e2998f64a29f11742c8505d88a2417288bc7c72011441e0628423065a1d348c650f98c3654da81ac2c70e820cbc18b445187f611427c9c533096e1cfc7c9851917ea11dc4c8459fa04226fc47a88690a8618bc42286e10bf91146428885508062fec428840308a20ffc57a445190a243e4201846f07be103c3ec834d103640cc47988f1204225ac46f907112be26fc59387af28920db41b5839117da03dc0a8920704ae1f2c38c868711221a8c35b890f113a20045fa90350e6a457c4c888450b3e114424f847ea1f3100c23790ef90a22eca81acf3d22da04ca80cc6ab24e53fee24785c6926f1cfc49b4f5f8e7218cc4224f3d8e7218e44224f13858e0c62786c6f30df61d9a34fc7f50e8e1a7a784c6a321f13ba60c380c104553a8e0c2813f045139f60528187039d387605284bd09cd12ce382831a8673))))) (q (q (q (ReplayFast.packedGroup 6 0x55ac5ee45938c42437420186f329c620da1fcc42322dd0f662a0911a82f305e41c4c5a517fd0b9605284e884730fe46004179a2a60b2c5b9881b15e60f9417283d9169a0d342f9817917621ecc2a090e715de26b455e915f0b262fca0bcc5f305962dcc1ec8b4d069a2bcc38b83e5058218940bc83d1204226cc41891610f621a3a0bcc5f305962dcc1ec8b4d069a2bcc1c48bf905ca1c5c1f282c114e629bc0bc817702f62af412084270472164c5f98645096217c45c7865521ca3c52322c72f05962dcc40d897911e619122c9c427033221a43f7923326d6164c5e745f387b22d34579838917f20b9438b82cb16e60b042f981770bda17ac55e84270dd63f4a3b8c3fb1e9d1bae1658b73069a206c331872f0fc620a493845f385962dcc1ec8b4d15e60e245fc82e50e2e0f9416085f321a91a3e59291c517d517ce1658b73069a0f444789071033221a431585f3171e19543278abd179e1034a7045f389621ccc9fe85fc87b32bcc5b182e487130b2c5b982c107ca0b94a9d8b4d069a0e241e5902113661c5c1ec883122c2439c3d88b2517622fac31291c487b30b941658b732a762d341a6838905820f941e588f1103620a41ec8f6e8713407c172c2cb16e629d45388c0107122fe438e82e5081e2d344968f6507560aec82442e58be620a4abb861107122fe4600871705962dcc1f282e5071e49a43d38b4c85cb0b2c5b982c111e640844df82e5171e12c439c85f98dd63d7a172c8d1214e1c741658b73058217141728bea8be70e245fc8c01033221a42f985f92af117ce1c48bf918021c5c1658b7307ca0b0440d8177157a090479883fb164a0d243da91610c4626bc41f884310821dfc3c085f312f1164e8d98b8e89ff109c42644f78cd619a436643f9a2ca0b8e1ff950684e330041c48bf905962dcc40d83c707f209c42c984ff0ee21dcc3bb87b3104e0f2c5d888f320423d1c7a290cf11a225ac4bc89bf15e6095c35186b7108a0b8c5f983210d1e233427b8b8e8b270b2c5b9840f2a9d09c61c48bf905962dcc1f2827115e50fe61658b7305820fe457943c78e6a0f1c5f944ff87122fe41658b7304e22bcc38b84ff10ee188a27fc38917f20f1c30891c517620e245fc827115e62fcc60087db0cc61c5c1658b731036164c479897909fe556caa7459398020b2c5b9838f2a9d10c64d790a717490e3e1f290328713214c600419985962dcc0cc85a517fe459460083890b260f94579896311d20b1c7b78b63084a10c43e8838f1699164e2d28bff03324594600859315e60b1c212843104fa26144b1819917f225b447a82cb16e60e247b7902907961e243e88bf31ee61b8c34889ab0d4648fc5f5459391ea258c1658b7305820f2c4c28b4d2066164a4c2c1990b4a2ffc5b191651801258e1658b7310ef0d24592834d2a9d164e1c48c00833321dc47a819917ba164c5f590d117fe0cd41ad8bf305962dcc16083e512c62c941fd898502ee4ffc55e498585962dcc4ba954e92c70b2c5b983e50582198c47a89b110360d248b087b524d20f441c485eb18021f6c4c2459383322f7419a82cb16e623345c784b121da164c43bd15315e5164e330881b058221da0ccc74112c629d4538859315e61c7449686a303322fac5d289f31649066638e892d0d4612ec8568b8f21da0cd43a089bd12da0b2c5b98a7514e219a41ad8f7d17e60b3c9398bcf1faa154c60087db1322246c23b8abd2abe0662876c7390e6e30049c78bf29eff19ac334938c8b27258c38f82c71efe50b4334919917d62ffc1ff85929eff1d0493286a3058e1c7c19a896d14ea29c45c7952b1efe19b4337866917e61b3493982b5055e2f3c17b8319033247522b9c41f0ae54396205884ca03f0b2c1c48b72a0170b1c21842cb859644627f0c2bb07813cd615a82748bdf198c8af85ef12f10b2e1f7841705963f845ff8191031a29d4538929d005a43b43c8835528c62fac94e8f3505962bcc592827907ce097475c4fb38e6e3eca7e9d02917e53cd67778abd1e6a3004209955116993cd679a87971fa53cd620582d121c93ca60c491ae9ddf062488c45f9896217e2530c47128f11b5e39e86d688631d2c80f43d98fe21fbc5e792d517e50b2e1fa841705960f645ff872920150f6616583d9086230048b2871f067a2984226491d811200b23c2c821298d13fe29f8bcf0a822f747a58b8f0f0a14f437484af27e2181c3068abd09fe05c420883d289ff18ac3be9021137e21142078b4d12362af432384ff179e459429f8bff20fe2ec227fc53d09fe18160c5860c89ff14f499c864d1802191c315841f095e1c1c37d8605171e1ce45e783350a220c6c18b8bf3015e09f423e9455123a13fa48dc4110c7e21123d3c3a516491c2e3158411108a1cd419a841d17e63ca414b851706291a4e1a688150f0e556c8108c010c8b0f2c1c4c81f1036102c8148eef259e2fcc3158abd0cc61934a12865517ba2f3c5c784b10a861cdc5b18b4d069a19143d3838917fe209c3d887b510522fac592833b07f2252c79a8af287131cdc23e87e10a8612c4331881b23362bcc160838910ea51f47db838d0d250e268cd8af30e161c54388883323262fac1c48bf889f71cdc23e866310ea25f47db891b09f649ca967c40d16c62d32777c40b21a524be4978f6f180124be53a8a71125e4592710c53525cd) (ReplayFast.packedGroup 6 0x46668cc84ad095635928ccd1c31ae5464e250849f1ae544d6660868d19b5446e25384ad1a9d43be5d88fa2a1db19ac33792a0a1cb352c3398ce8a1c330d461d856d1841066e0cd9474981319a43358c08a1bb4b846344c15982a336a0cdc19703363f025f5cbeb1a293f4e637930519512d366058b4d1661300638087a11fa52bfe3348b3516fe0cb46004ad195a21bdc380866b14e219bc15d8299062e2d443348bef1efe1a8c3d086ef0f1a0edc223832d165220d41ea8af7068e1ee4601904921652b9e334866b26112b467bf86a314e21c0433486ef0f1a0edc220843d25c620d417a8bef16a22ca46018af7068e1ee41f390b2959b2bfc56c8ad115cd29c65388acd0f1a512a868cba5085a49a2845c2b909ed0ac6334866f0561407e0bc86a717ed388e66182db19912b3656682bb075a13da566ce2314e22b3484583a5207e407c69e508b9c4629c4380908b074a40fc69e91972091422e53887010dde0e9419e903f25860bd2844d06123112b365388acd207f1bdc377903e959b388c53887010f4219a469e83a5258633cc56681a907b642245ffd04917fe2cd2824d0492115422638086ef067a0bd2824c3e707ca2c3a566ce23258633cc69e87010dde310417d82e116022b348cb9088a03f4b0c8de8b34a00f309c66182dd197d3f566438c4703be328a7e9d40507b53ece22e858e9f2307142c44f678dee1bbc3b54f538cd619b42d984949e5733743398cfa9caf16049fd4e239c460cd45384e238d4629c437b86ef0ecd305e01e8539076130569798cbe981f06d40d090c6981b08748634c09982e303a600cbff16020f846714a9b8dde545a538ca710dde1e341d28a9b20762cd254dcbfd075a2e3c33586690d920e945388a9b07fe4b0c679866908062ffa54dc66b0cd20eb43648bfd171e0e949618cf314e21c04377878d232e34f48de8a9b106a2ffe607825d16012a6e69e87010dde466417a82fb15362dfc22092bb1a920f1465e4a7197fa1c04334866b075a0e943648b8f14e22ffc8cb8d3d07c6215c5be4bff97fa0eb41d28a710cd619a43648b8f258633cc1ff8bff04ba215c57f4b2f8cd219ac5974bff97fa19a41d68bfe85cb1bfc37782e4978719bc3368bc2965f2cb43528b2e97ff215c6064bf981be01ea5f9c34907c60daa5f5cc6f0ada343a5eec6ef0f1a06ec0de883a979f06f42704bc58cd219ac03b86ca8eef19ac3bb4b8f8cd62e3a5e1d2b120252be6334866b15f12ec60d581210382431a5c7cb8f0d5a1a9460a4b8f8cd219ac6048c0c85db19a433782ed05630ac413a4b7387420c6a5a6c25d15f923861a487b9058209747de88e106d52cce67786731aa12c96003942e95e704149a04abd906a24c253ad1350a7529ce9fc81788dfb1bd437e876694e3215c5994a6f81a627ce0ab8232937b2f0c5e249ab926230024c8c93102f126160c190ee92db060c0bc46d38da620c24b1c5d5102124e6a5f8f528d8f1b1c03d492f8aa64a5a474c73f009e012425b900690ef1d0c3f794d6909b125493b483f8d76537241bc03b2739209e95385b3005212423f0cbcd0c5e2f6a3d3c04b009e171a3c0c7971f211dfe87080b28eef19b4249477380fe534a385c0fd1e551b8e25b846d12651a4e10993548c1f3bc4711856d1dfd169e0b8925a8b3f26e446f834907c246121c9c40d0725164e9b68482899f07646fa43c78c5e150c2cf8b8307a626dc37188448713150ca4f42cb9e8625fa138c3490f6a188a12ac7dd0c7a211211cc7e11f65066641094ef0c1d05e61c4817917ba187c0bc8bdd033205c42c98abd0d260b2c5b9915315e625fc478907104e22c941a4825516c61d2c5a68fd5047109560cc817105962dcc2c98abd0d26454c579897f204209c459287b5069226fc478907111be0f940bc8bdd1802459412a84cf1699095619a82cb16e60d242c98abd0d2605e45ee8a7514e20dac12b825d04aa2faca3583c706b618ac5f985118fb62112138c19902e20b2c5b98593157a1a4c8a98af312fe40844df88f120e209c41d28c010b262af4349817917ba0b2c5b98b4d069a133e8b687df171e3d2c8d18bce84e306640b882cb16e6164c55e869322a62bcc4bf88f120e205e45ee8b630e962d347ea834d047353845e7419982f22f7425d8593157a05e45ee8199127229d4538860b0c1a18ac29e8553179e09c457984cf169a04bc3f285a70472395c5c7847d0e562fcc3a18f66899f09c45798b63047109c60bc8bdd0c1a15345d887b30aa614f43c7860b0b262af434982d904e2133c592851116991a4e1658b7308224b3c6004511979e0b2c5b98349157a05e45ee881b24d223c481094b3137e2fcc2888e5718021f7438591648a2305e42888bdc899f2f3c1658b7304e22c941a48af307ca0b042c98abd081a407409787e511cd09c657982cb16e60f9416087770ee614f45e784cf04e22fac33083a5169a1f94349477782f2495c5ee4271899e2bcc3b9817917ba156c29e8bcf05962dcc1f282c10b262af41388b63169a053409787e50d260fec6484295852a51123b9c17922462f72267c17917ba404c4108a7514e21ed43d98b251762497c2a68129273618342c884c5098e0d5c2d784cf224e072a2f9c24107f63cc22c9c17917ba062c2c98bff0be61e5449746eba4d21a3e7a18f3c8c8b156ca7a45f382f2)) (q (ReplayFast.packedGroup 6 0x9d4177836705b230d48ff932502a232bc5798c9491ab04d445d827f19f6339c5e78c351087210c69188a585c2097a421cc35026a0ca483081a5277232ba194cd4d01ae036c61a8bcf199909fe23c8d4d04fe03740688d0f060a315a13fc27f21da0e7464a8151264600c44388fff11aa228c99c91f11a1d09fe87683991a7e0e7464a827f114a228c46c888b0652343c1828c5703ee02dc27684f30eee352a194c2ad21da19a4335866f05460a9c6738d55267e09d436482d90e9e0ca213fd0ed073234fc1ce8c95070e1bdc38093392666343c18d81fb03c207b41518d53199a32bc67380e1251600ec6a58f87241a353a09ac11100621bdc3cf87010f1a227c13f90ed073a0e6499c83872646325494b8d3f1a1e4ccc18d815101ee07ec0f081ed026a354c6668caf0b2a0384a19928b034e35346a5859101ba48344368d4f054e4eec6aa427f99f6210c64a8151262a00c4022889f252e21b4866827f1a99433606e80db25ba343a13fc27f186a00dc67d8843192a054498a8031008a227c94b886d02221e4c3cf87a10f3219ac3c692ff1a9e4bac8668d4b241a0e3469f84411a1e03640678ccd18ae012404381a3265d4bfe67d8843192a054498a8031008a227c94b886d02221e7c3c6816f25fe16542ef84d90b214bfe07b8151026a0e3469f8441272a343a94bcc950cd619b423c847b154e35542508d4b0926125428285090b2a354c62b81f913252a9e15d88d3901e13da23dc7930f421e64335878d11a6353a13fccfb108632540a89315008a00c43c987a10f3219ac3c6847b04fe05bc0b58d4f199a034c436847911a7127c975929688f7221c064886d08f203940778c57199a077ca8144798cd219ac98c8d4c84ff33ec4218c9502a24c5407b804500621bdc380827f1a1e0c5c9848c5701aa21b444f87930f421e64335878d11a604cc2ca9341219a354c6a58223093a11ec23c8d4d0a1a2a9a469c0d511a64bfc6a981ef03c632bc66681a51a460b7c193530981aa221ca8181f703f234fc97f8d5284ff210c64a888704fe315c065950303ee20de2208d3e84ff09fc1838d3e84ff33ec4218c9502a24c5402288c3113e00c41c6827f2666091c0f681fb19ce32bc6a9803b106e50cc984886c9087210c69f936b0882343a9b5c8431a7e4e5467d829f008a234c018939d199a055c9b5886ca73b210c2218d3ea72b03642218ccca6d719a433592f31aaa507487a531989524c646a7880f271947c606e875b0655210e42186f70e02102c18b484388161e4c37b884310922382421c40b19f6230c45887010f4219ac33688431aa6112c2238ccd07aa055c98a939515ce47c49b58d54a72b35349c7c0db04794dae6a5868d050a103c5b7534581b608d298ac05b053e4c5468752ffa5fe110c62b81df19994bfe2218ccd01b2075c4368caf2866353494592fea6831654335866d0b4212546a55339856e19ac337829906060e7418283871a7e325462b81f726654c8e022804319f60e7464a5315916208f496ec44b199920de3378669056609d437b866b262a355457390f525ba353441b92fea62b4c5425080f11ef2352a984c0d71a9943ce0228ce7262e091c87952ff893a352a979d11b09423d4c6a552e78d1a355293bc1a101fa49da970c1bb1a452f3e37f86ef179d4b560ab8116a59f0ac416c809ca57f01fc335866d275213b427c84931a954a5e8668d4aa4ef012c8635265830e3f0291fc84311c12dce37b870116e62bfa8e2c0cd01b2313a607c039181d43be01c90eea3870eb48764b318cd219ac59886cc9837077c6234b8f971e304e0eb81d91889302e64780fd18dd302637b870117ff0124026831e95131e34377903a855719ac33782ab0531066e0cd804d0dee1c042178a8903371e840cd4b8f991207ac6244b4d8afa177a59ac0390cde19b404780ff00592cc633486ef0cd601cc00a86ca965f0d34580c2c10c452bfe335866f055e0a6257ec0cd25fd2be6a68934695a322bc1194acda0922dfc95f8b34950f3234650868d192d29c6196831891c32b4438087a10cd21bbc3c6923f106a238469e8a8708820f54538932319e60cb45ff4a71a47e2b444708a87088235243d0870107aa1e343778835076e2be4158838519e634f453887a10cd219bc8e78acd05c231040e181a91aee32f441783c516fd2be619e89aa950f48fc568878d0dde20d437b8767150e0edc4d54a8795a2238491f8d3d0f1a1bbc41a87010f4219a49618cf305ea447c5ff48e1950e2b443778af911c20edc4968c1291c31e8491f870108820f54190878d0dde20d4334932315fe470c6058b7b16620cb41f188e115f92be6543878d0dde48fc41a8a7121da2b4437b87010cd219bc3b38c1318360ef41db91c504ee2cc45bd82f507c62d346714a878f1a1bbc91f8835160205bc53890ed0e0219a43378b8f18120ef41db8277238a2a1c17a90490eae342a543cb2f0cde19a413b878d0dde20d4604832d06662be48248ce304ba2a1a91fca7121da48ca60dcc0918352c0653890ed160248ce37b8701088e10f418b51c58dee1c043d0911f082e111c18b4b018f1a1e4c568881123861bbc41a89aa959b2b3458051c395a21bbc49651bda68a320a89ad135199d46be2768f9e98272e3c334866b02f24e5460951a3856e1bfc3cf86ef0f1a139c2c680e91f19) (q (ReplayFast.packedGroup 6 0x353495b811f07624b5c6a5866b252e45e4707529788f211ec2d8929719294afe37f86ef0b0d45e687693c325ce33ea1d8d1790dde11e423d85b1192a2cc409a8c7702d200e437f84e109d203ac1d885e4a52f2cc46734e0f9c1e2fd28bcc47908f616c464a8b31026a31dc01c8d3f82424a5a4e2d20d02f111e68bc813518ee05a409a8c7708f251bc64a8b31007234fc5e19013035606a40d085df1a4630d46668129114a4a2c95789c49a7f11ec96b8d4b1a7e33ec23c86f70dfe1c0433586590bbe4afc024851d14d21a346aa92d10ec6420295fc13518ee048409a8c7708f251bc64a8b31256f00e494bc2e51f8134fe09a8c7708f251bc64a847b009a353469f90eca2f304d463b847928de325459886ff0dde45e42c38ccca2f304d463b847928de32545988d4f08f61bbc335928b156216744da8d4a966304d463b81ad1661353609a8c77007219bc3368bc325622cc60dc8caf199a4a2c5984d3f8f261bdc32d8399109111e623d813518ee00e437f870108f2012c0ae80fd26c6087c7e080a5013111e609a8c77192a210c657816708f1210e23d813518ee00e407f8187043630247e04479826a31dc37f86ef08f206e42c3c1b509d111e60b881d508f604d463b86ff0e021e843778ccd166211e40e08d2307b6210c2c384e09a1f01248bc4587a6b20e1c0a9847b026a31dc33585871a9608d49d888b30b3a353c94b931121da203c98b90a927323552421c13518ee00e433580db01b203346a68d0f18ae161c02482231a96505469f83051aaa0f1467d868d16dd11e60ea8ccd166205c461a81cf256e210c23c52b7a5fa30d2598c15316614a5e0b485e2a51704d463b81d703be32bc59a8c56a41b19a433592f4a23703f47e050f38dfe1bbca6050cd8f261e7c32e86571aa7087c2e14ce78dde4ada23dc6ff0dde11ec2748d5308f635446738caf0bd21bfc3cf8607026a31dc377878d0382348c41d882f17bd339e09a8c7719ce06a461a4ce7826a31dc59a8c571aa6068466681e7257e41a46b5491d82a608d223dcd53026a31dc23d8d4f035a07140dc81c3195e348c6668c3503ba056c48e4b3580922cd25e7c66b0cda125223dc47b026a31dc3c9879f02d215f42ef87a7179e04d463b857d038630d40b485df0b2a06b465785e50072034c9d88c9501fa3e8c86383b9207911ee09a8c7708f62f3e0dc8ccc88f735346a9813518ee036c23d8caf03ba4c4467381c5038608dc6918c3511620b848309324966304d463b81c50386348c61a891da5f6229616c82e105be339c1588d0e914317340c185d088f704d40d68c76865319bc33680371239027604080d5013904d601888a5065204d4687847b199a055c06c8a89212a22bc459889d1142355415d84f716620eb41df91c3267a33ec94b829f21052356276847e914304d468782a708f6333406c8157114a00c4450887125e64a5a41bc2a7273111ee19486ff0dde068c13fc1a709d104d61948135112619a4337827f186a00dc04482ef035e339c6918369034633340ab811701ea03dc7e0804b192909fe194813520c223545e78c5700fe027416c82b119ce0b84691883711aa04d48308bcf18ae01fc04e82d904fe0ac46738ae71aaa0a9423d88a5112600c437b870102ae045c07b8c9525e63ffc451933920ef110418f4bcf91aa11ec13f8ae71aaa0ca409a889300922f3c0478ce7054a112c6668157022e03d407b8fc1192a01c410892f3028a0c141c390f319f5235606992dc906f0694666447b86ce4b0c673836921990ca623d8ccd026a41846578329186a20dc2258d0e906f0354421932488f732bc1948c35026a41840ab932711aa210c23c8d22865332bc07c88a504fe04d44498837199a055c08b83672586339c23d832905460a946878ae71aa911ee13f866b0cda017423d8aa71aaa4bcc2508c95252e352c4518493111613b4284937b18ad11ee07580371a9e446c23d849f1aaa0584a108d4a914b011499190ed19f520de41b8d0f114a4b8446ac0f9026a224c08b836706d24b0c67348a582d609fc0758037026a22ec0a88c951f02415c67d82b319ce06ec69182db04bd20de13f803701f204d444982b7106e045c0a89057192920de337866905de339c1b492e0865332bc07c8135112633340ab811706ce4b0c67383691a460ca423cc4471a1d0ca66668157195e00c406c887111120ca4a0d8c56865300c4666815701b232bc01b827f02221e7c3d0866f0cda0124043802d021e4b7c6a981dd183109fe018827f19f6011419488371a1e0a7c4528ccd02ae35343ad847920ed229641b827f0dee1c042218316908719a433782d905ba472c6734837826a22ec13f8cfb065241844528c5711aa30d403f8837199a027416c82b11086339a41bc8a518ae235461a807f026a09fc67d8329008a11e4830803102ae4b3c673829d10e222cc11a81e5106d23564528c5704fe33ec194804508f200c4334866f05de339c14e88d5035e32bc04181bb199a055c0ec93e491ab19bc33482ef19ce04d44498d2306d21bfc37784e1036206f46578ccd01f24b52452c1350652224c0248bcf19ce23546668157114a00dc0438fc101ea47c469191ff86d2045a8f8c6ff0dde071c27048a584fe33ec09a88bb06522f3c6738c35114a43362238d22979f012415b813520c219a4337803b2586) (ReplayFast.packedGroup 6 0x13442c68165007a1bdc3778767157a083a452c03d0dee1e7c377878d09da229426880ef27f62cc42c6816515ba083c024853b06821d9a56ec8a527f61e7c268878d1662163433584ed1f3e2b7462c866b181e210c534847d14a52b76077803d27f61e7c268878d0b1a0594024807b053619ac276853b0dde4b6c92a93bf166a3f2c57384d51f3e09042768793018e01f45e090cd15ba30fc6788d1905ba49ea598c8a501de13b456fcb070a752af60248340914b13b422288a50a3d23b64e28c628a3f1bbc37b876525b21bfc27380e702da19ac7cf803d1f02147c62d8c5918c631343aa93368a3f05b4073803d1f021bdc38094e90a3d22964078c568a3f47541058316888b1e7c3c693fb21da487a1d8c6ef0dee1d9485c87930f1a05e42248f6f1579083e63190b90762317205ac135016a147c09a93fb026a083c876879f0f1a111490f452b853e0b7c93d44458cd613b47cf88a5166200f437f86ef25b2139c0d1879f0f4213b437f860d0a56043c37784e70cd219bc3368e1d223a06ec01691cf11da111432e48ed809a1bdc380926c888b01b40b684ed0f261e8432c85d5084a23b41e0420f826a083c26880ef09da14ec2228ade9627103c4704445888a3022583c6f70dde2a9c2258766888b1bdc380844521012b7e3cf878d0b1a05b401e83410886355256ec4ed2a4d2b1e27690788b9f30dc27c8c3e8a57082464a420f826a1354057803d24ee04d472b866b09da3e7c10789c30f3e1e4c2e180af14a6303a107ce570cd63e7c3cf87930b86134437b86ff0342183432b8659041e212228fc66b09da3e7c66784f309f2334466c84d5184e4f8c43e889527f6157c268879f0f1a147c634858d0396481c9b98c888a3f24fc26a8c27019600bc9fd855f09a200f4334866f1cae04a4669849f0a3e32242ce943b02aa0a6c2e782770ff632fc27b82a519b5147e0948121024a231461380cb005e02bc334866f00962ec47e090c7255e061c99e827916260e1c65f8cdb15ce2dcc6618cc105464f7205ac0af026a00f4334866b160e02d4667804f1f3e4a8c28f84d109aa14146138cd915ba475c0fc81fd0d523224a518cca8a3f19a4951866b1f9e3e7c02780af0dee1bfc3cf878d19a2147c96b85b919a63224254852b251a4aec4428ca28a57157c37f86ef184e139c9f1858510fa49bc63440b5826a14ac26a8ac7016a30da563c66927f6135426880af007a1e7c335878d1f3e3f3c282853315ba0684563858d0baa1b2256ec04f0f261e7c3d087990f1a431c090858d1ea6432a563c55f0f3e1e340d0858d1ea61754563807f138a3102563c9c51af23104641920919411aa60c292648a5702bc09a86f70dfe1e7c334866b0cda1e3423a852b1f3e43b4845452b826a14ac05786ff0dee147433487010f4219bc3c68c7721da44746668c791e6a068c0dd8bdd19d23dd469383db158d14ae8768d4b015e1bdc37f879f0e021e84334866b22f214746b08c79195e06f40d180ad03762f743068cb11a4e0f6c354852b172e2dbc1f28ade8d532e5456e83e516b114ae01884ab01a2010435286a90a564104490815102b241a464b8d5b0a5a07540f98c951abd45e637b86ff0f3e19a4335878d1f3e4a8c845c51f25ae487a6a5c0af0dee1bfc3cf86690cd61e346ac8f9f1f9e4a8c28f855f25ae16e464c90ed18f64a349038c39112e21fc9f14b07826a2c1c8458d4aa1db06d40dc8ccca1171bdc0578701088605ac6aa80ed063e00f47c04d55815e1bdc6a8c7010635353e0a89476911b23244464d4d8bd216848ec4d4b99a2135461380b580fe032c05a4d3f873a43b2589c4a1118a1e7c3c685c90b1a4c4465f82a5287632243858387073a4f3c6604b07826a2c1c5898c7719ad2c4e5838b130269348e6b6859d193933ee1f2883096271bfc23b86f7015e149428e8b13195f333463bc62527f52c4e37f87010f4219a4337878d034606f45ee81bb036a0f6c6998c7f223a4734334866f04f22b1c6774b078dfe11dc37b80af0a4a147424e81350e021e84334866f0c2231dc6578ccd03462f740dd81b507b632b4633911d27f6473c13c8ca5158f0da45838b1307ca2b1a666c6ff0dde139a607c121181d32be6518caf01a2309c03f8923013d32be30886ff0dee02bc292851d0dde1e340d7883b172206bc4178cc8992b16c432c4c77893a0344041852928222482442c0d1015e1bdc37f866b1f3e3f3c276851f0a5216e44908b8f1109315e37b86690dde19ac364908b0ed530d66ba8d5d0b423272598cd6709e6357a4e1d2c1138616642cd8c969387356c2d08c9a91a7057c8d3432980960414194447999b6334c3c9878d08f1229627a84f91ab111ee2ce93b088f320441d8c7ff02f104d609a8c7708f611e42ca83b11a9e234c2dc8d4b093e270c0d681c50372070c6578d23199a30d40ad88a5264e21f44e9c93f1141270e09a8c7711a603f423c83b110864ada469c47907621bfc3778c9516624bac27048438f261e7c025804f0b850ec623c859508f619ac96b85b11a964bb464a83b10092013462b8cfb1a7e33340a9928b019a234c6aa84a10d1a0a844e189d310ca210c44e8caf01f604ca469c3b100da234a69fc47908f616c464a8b31026a4afc63b43b188f211ec2d88c95166204d463b80391a7e04d463b847908f616c464a8b311aa2)))) (q (q (ReplayFast.packedGroup 6 0x1bbc334866d0dfe139c3cf84750f1a16340908125007a0c9c02580c3075319a433590f5182e3dfa193c135007a02e4334866d0f3e1e3423a858d024a44f497186ef0dfe139c3b28327016a2b9c62b8c0f0abe19ac97589311f9e0ea467682dd244602823b2c6690cd60a6c151829f0d9654a466e43a9a5da0ea416e8c8b074233a21d4d42701410c9e05a80b9026a1bbc334866d0dfe139c5738c570f3e11d489e92e3181e1e342c6855f0cd630ec6168c2902b60a8c19392eb18463f3c0218c370743127c419432795ce30b49718c29054602d40ad8c57181e012c1d090ef18620b6c11e88d7064d0e8605a815b026a2b9c62b866b088a30dc023849f210502e605a8135007a1e7c3c6876509aa4fec2c68125108e012c05c80c901b2034c03d82b7185902e609a803d0eca13543cf878d27f616340928121108e030c1c380b90cda19bc025802d00fa02d433583a100be056c62e8c3b26220e74222809f19da34048df887d048e536a1d0c135007a1d9426a879f0f1a4fec2c681250242211c05c866d0cde012c016807d227a157c1d083a9166a1aa46318c5d183e51bc256809f0b2a2af42e643a9826a00f4025879f0f1a4fec2c684d5016a1bdc380866b218e0394222807b160e0a6c1d49211056e0c5a1d4c66903aa0ea47ce8c0f1832011c65893db186d0ea69888c0f19fa3062061c66d0cde012c016933d028a052486380c3043e1de21d0c04b026a4fec090812509aa00f41cd933d181a051205cc1350eca4fec3cf878d0b1a0484336866f007a211c025802d00fa19a4092913d0abe135405a82310cd602bc87790c7255e39f499e827928de165405c83a1160e3e7c29a83a900f50e8660780cd008221b49f1887d10f221c4834815b294635140f280b08173012c37b829b215201ec1d080f1017121b66078c41187630a40ad8c9a908f04d43b293fb0f3e1e342c68121024a44f433484d5007a1c043378847015e21b413c89d917624742436c0b5019a19ac09a92eb1f9e2c1c49892ed27f6157c26a8c0f10da310461d8c23186e30a42ce8c9b854a21ca436c13509aa303c05a80cd0cda00f437b866b0cde4f8c43e8871053642a40268299005a01ec07883990171211e33581350eca4bac7e793fb0f3e1e342c68121024a44f42af84d5016a19a4337886d166a06ac42392af04f121b605a813509aa4fec2af879f0f1a163433592eb1f9e2c1c64d803d0cd221b442389d9218d21b605a80d3005e19ac09a92eb1f9e4bb433684d5007a19bc02480e5005a01ec03e829b10d9326e60f8c3b184630dc59a859d184a147e0eb851e98af03640698c2c90db24c44364b07a326356c2568d609263056c0a98c9a90db3ffc43688b520c208d404f8c2303ae3092423cc0f25da318c62e8c4b183e311462c84ad02b60a9406988338b3a21ca3b2c0b5108e302409a8c9518ae46643b2883318c635cc6798d1d0082056c01982a3210520ce37b86ef0eca1da43c9878d241a20440bc47658f261bdc377878d088242e441981790eca21244984847826a02d4583884699fb011c0228cfc96e7348c6ae48478f261bdc3cf86ef0f1a42e441981790eca25b49068931108e21241118ccd0b1a048459a93ed16e533365d78caf90ae2eca64ac06d1661315e37f86690cde447413a4c0f806600bc6144c0981b64cea5fccc4318f231ec5cbc4f3213d2e565d686a717552dce65e8d69194252dc5accd7326863582598c03d0f3e1bbc3c693fb0b1a38740908fc0960f012401e87930f3e19a4377866b0f1a3e7c7e792a30a2e17042c68e1d22352b7665084a1192d23b6043808f03a1147e07d916a88f3332c65f83051982091c07a8c690f3e1e84644810f071a06bc91d8cc9112247fa0b2c049007a1bfc37792d902de2fe427340b5816a04d43cf878d02ca3124024851f09a2135407293fb08f223b4988858c957b21fc4a048ed91da00f438086ef259123b6334866f239511e628f84d509a211e447694e9200d23b672b93fb0abe309c01e8abd112e21fc05080d511d92af66348049240e322457981ca88f3147c23c93fb09a20394024879f0f1a2a9c2c688a585763e3228fc8a518ae203c28f48a599a2012401e86f70dfe1bbc337866d19b611e43b287551cae4b649fd8c6909ce157c06f8087005a03d445288eda9d2330a452ccd119b612ac33580dd0a62249444a8119240e053c644807b1ea60ab489a8bf08a3f19a43368c570ff611d42af92db19a2012437b86ef0cd6334c25490f50e9e1dac07191a324aa13740a78c270ba6035c82243b18eaa4b2a0b2c135007a19ac0b293fb02da2a9c1d880ef0a3e17547e78f81160e19ac7b5844b0092313c6318c59189a1d5c99b451f876213540778aa725b2395c01e87930f3e449c583853b11da142428680490b8e2bcc22481d0888b14247cf43b1954e4b6472b803d0dfe1bbc27383b101ce1bbc37b87650dfe1e7c3d0866f0cda449c4768049010e00b422280c70346043c7a985b10a3111163cf87a1040a080408743b18dde4b6437f84e701ce4fec01e86f70cd6175428f8fcf0a3a01247b5420f90a62d3a0b2c135114a1e7c33486ef0cd619b43c6820f08ea4b6c22284d101de16340b290f51efe14cc5199254841f0ec409a80ef2172083c29d88ed0a1a42e40bc87930dee211c09a92db1261083e9fd879f0f1a) (ReplayFast.packedGroup 6 0xea418b40b998ae47140248611006e021c7e0800508ba1e7c3c680b90242164205cc0d918ae471406d8d13016a02e409ac1d503c647542868d188173184405a812d009200dc0438fc101ea1bdc3cf87010f4202e40618d192866088c654810f07ba343418b87010cd21bbc0e0811f1a163e741e28cdf05ea2c245b0825d15a5030e11b88af113a4bc42ca85a1179e344205cc03700921e4c3cf91d51786143428491771a32171c55588e0816b012401b80871f82302c647832925be32a468c81dd016a4e1444988b1046d02d60248037010e3f0460580050ade136468b40af997a318ca198d78800b02d405781570062030c09a93fb0abe001426a8c57056202e419588b1116605946168837186d0cae05a8135000a13540618c57065502e61588005026a02e49fd866b08890ac605a81350172001426a80c318ae02bc0ab93fb0abe2a9c62093a302cb41844498b25013d00163778527056204d405c92d90dfe139c4478165000a2214023849d0ef1059606180b9026a1bdc380866b0cde0a6c986816529720a623bcc0b5015e055c09a93fb0abe1de46a78cbd06523282002c88f10da127402380b902de1bbc0618527056204d496c86ff09ce02d4057815727f6157c01e80ab1f02211c3bc8d4f000a32a41948c8e90db21b437b86ef0186149c3b482b1138a2216057813501724fec2af80b51ac24b5c7a98884800b00c425587590a62249444a8004911f21b437b86ef0186149c3b489c51ad121b629382b1015e030c09a80b927f6157c05a866b0baa3f3c4368d131ad2356415384a1270121b609a80b90dde4b6437b80c30a4e1da437f84e7007a0ec453680ab1ed5149e55380b8865702bc0ab823c8563030c05a80db01b2344a057c0c3026a02e472b93fb016a19a43358c6f01b202bc7cf8fcf25ae3d4c27685d5190231940f1815305621b243a7853318f608ec8508526856304d405c93fb0cd602bc7e785d51cae05e47cf80c30dee1bbc64192c7241902be09a80b91cae02d40618c6f01b231e40578c7b093a0ac4298892b116e24a446c823d00be0caa158c0c3026a02e472b875b18dd02be09a80b91cae02bc5538c82815f04d405c80c3007a1bdc380816f075202bc0728318815f128406181350172395c63782a709aa308405a92d9008e0364118803d02de02bc6218049207a0acc63582dd1f1e072c0a98af318c902be09a80b902de00f47c080c30dee1c040578318818704d405c92d91cae00f437f86ef0186139c0788ae70562320c43682a11f0e31b2436c0b5018604d405c8e5705623084069802f0dde4b6437f84e715ce320c078803d29d20d0c621804b007e013c9f18c6518f221f40a99214856304d405c80c3016a0ac406980cd29d2307a158c2b1016a055ca1342b18dde04d405c92d90dfe030c27393fb0cd6223c43682b1186e11167cf8fcf0a6617544e242b1911e21b415880b502ae04d405c86ef25b21bfc06184e715ce4fec2af803d07424f8c04f807d0006001c8f588d7276e11140258f531f82041465844458cd62b742228c4491af02e409a866b13b2111446b8cb093b3316496b8c6091af19ac22294331abd223e09a80b90dde4b6437f80c309ce2b9c9fd855f016a00f462083a127c632f4631804928662bcc442cd79276e3282436c047016a055c377813501724b6437f80c309ce03c49fd855f007a12841588d4f23d6001c04f88d718450ac6377813501724b6437f80c309ce03c401e82a505420ac47c38c2a856304d405c86ef25b21bfc06184e715ce02d49f1918905b20ac4854830518950e86069938523564ee2061c13509aa02e405a80c329d23022061c86d035e04d426a80b91cae02d411883a118f6319c4ec8c4303b2030c4479069125622bc11a80610a5222142798c78818702d40ec81350172395c33580c30a5a46bc63c49d9826a53a405c43a1826a02e4a74886d035e03a409a84d5017200f41a180b502ae04d49fd855f0096013c4ec83a101ee3e646098c1a874302d464b8c45190e12741d0486d81d219bc33482ef026a135405c8e57016a00f437b86ff0f421e341c2886d29d20d0c604804b009e14744ec8a09192e31146458c9309e60da44fb4a09816a055c09a93fb0abe507c90349d9816a302409a93fb0abe316c64c81df274124c61838d40823b507c08e486d826a02e4074803d10da235e025834290db04d405c8e5718ca02d40a981350172395c26a8c7b01d200f4a7483431886013c0ef8c79093a2fe205cc13518ee02e2423c6690cde4c3417790a8906733f469f92ec8ef303e48f547658a722f12365c2bb23910ea637b87010cd619bc15682991f020e64078904e874307645cb43278096446a17bc4a90a52410c2e640c383b24dfa05cc0b5026a00f43cf86690cd619b43c680b908ea157c2c6913d024a4b8c06184d5035202ac64a8b3109ee1b2c7bc804b009200fc02687fb0e9e24c460482f71aca33b46ad8c5d1a02127401984f323810bde5048cb31ab211ec64c40c381721e7c33681350cd211d489e92e30f1a16340908125016a1bfc37784e7181e2b9c62b83271a2a337c0ad82f715fe030c14e8cf485ef4b8c09a86ef0cd21bfc2738ae719be1c0417b83a914ca280412e89e681872b9c68a866d0cd211d42af803d0cd62bfc0618cf525d6323c0228fcf07423442193c0b9026a)) (q (ReplayFast.packedGroup 6 0x30fc0288c27048e307c106804901921e4c37b87990dde50cc28680c7002214ec5e095130cb9091e0288c27019e112c61641659872037461680510896309a05ac051184e06e4057c00508ba021e37f86ef09d1014602e80c9000a034c06680b5010e4c4c60f8ae7060a310461580c3186e113c34680511846059461280fb03ae02bc12384830a424bc2123c0c3186e001422e86ff0b2a16842ce8c3f187614340b48b4d269902be04380d300a2308c02e9313019a307c05a830518562b9c62080c3186e1a340b28c2503ae02bc002844f0092032461081350b3a0d0c61d4165800a030c61b844f166a50cc6108c3f03c6168409ad3c9132501460698087016a4c4c5738c41019a307c1828c2b018630dc34680af00922bcc02840af800a19a4335803b015e29fa028c08701a602d40668c1f060a30ac9898ae71882030c61b868d0e021e843358c2500a230c41ed8b6f078a0c1c61940af8ce630a2028c05100720c9c04380d3016a033460f830518564c4c5738c41018630dc346800505da30a4339843f184a19a43358c3303b60304561405181a6021c61280b5019a307c1828c2b26262b9c62080c3186e1a3402480050f261bdc38087a10cd219ac05782ed185219cc0288a7f060e3f0461983dd03b62dbc561821f027a213c5898b5280a3021c06980b5019a307c1828c2b1852091c002931315ce31043398c2101f2030c61b868d089e014402e80350cd219ac03e83071866076c007886315862464456821f26f2120c0bf862d187d02be11881c8810f02d406d800508ba19a4337803705de02bc60491f119d6021c6958165196604d4193830718f635041b481db1f350596002845d0dfe1bbcaaa413581b602bc64c8cb303ae04d406d80af016a30240248037010e3f0407a830519fe0164098838d126102be33780b50cd20bbc066800515ce02bc6318c4b0ce60594222846b009a0aac18183871a7e315462e8c59046200143c9879f0cd231142e1859d25de07846218ab325760892235c0cd015e111462e816518b2001405a8ae718c619bc33482ef189619cc3c9866b0f1a3134346846b10223012235cae70ffe318a222c0cd015e059462c8005016a2b9c631866f0cd20bbc6258673006e03243358285189a1a345408342850b01341a140b980b2017405c4165816a03240278bcf0eee14140b280c9019a02d4057800515ce318c337866905de312c3398bcf0eee1414142845d0f3e1e347a984450386163a222cc5d000a11142b681c3188511163348baa850b3184027800508ba1e7c334878d18be3d2c0b283291ea6311c62e85890bd215a45d44165806e1e4c3cf83430b8102be05780c38a121dda057c0b502ca06bc0d8800500924aec3cf9433065205c401b80871f8203d41828ae70cde19a417780cd00b21e4c33585c7050a13b405780c3088a31946408c6b18da31e4339868d0b422f52061cc9d1aea078c061444580b20174002856f0232224444b890f121211ac002845d21ca4de479540af994233cc0578c831a7a35840f185a106570da48ee4285816a012401b80871f82061480a417b8fbe0d341e34165809200dc0438fc1016a0c14573866f0cd20bbc02887930f4205941429015060e2654195877702f64b7c22294fb19e248fc672417b81ea001437f879f0f4219ac643810f1916323464b8a870386091c227924116de18340bd88c2888b00141958673010e0a1405a9015009200dc7e083050f261e7c3d086690cd61e3419392df027e0664a7d8bcf11c211146408c6d0c8231e2222c087202a1e4ca7d88e10f421e343cf8199000a19cc0ea8049006e3f0407a83050cd219ac22283690a4e34dc67c8d270c832e1c3468be28a4f00143398049006e021c7e080f5060a016402e81c70a4e242c48688c9113604642b78d031aba091c9204527800a11ac232856f089e3572222c05900b619a408b8891112e22a445e935304c6329c6828009170e05fa195c0b5010e0a14183901502ca2b9c3c98ca11a924b7ca7d923f1af10a160b28049006e021c7e080f5016a2b9c337866905de1e4c37b84ed0a1a14241958285060e213c91f8d48850b19bc05a866905de2b9c0438049006e3f0407a816509da1434284832b088a07741424445860a00146538ca519624de4123891711924902142c66f016a19a417784ed0a1a14243d08793060a016c002845d0dee1c043358307109e0f7406288e1088a3cac33990e526f23394346891716de23242078284888b19a455b417b800a00d4334866b048e19cc42f817b17c50cae3d0878d0f261e7c0cc80b5060a014400280350e0219a43358d0519e232e464f8d5f1af2091c195844f0ce61a349bc8ac317c6244410e885f07ba05ec5bc432b83b60c1c6a340b9817204ca158c44f08fd05960438049006e3f043cf87a1025a043c05a8049056e059c81e4135913a35aa061c12d00b2017400284ed0a1a142461a8d5d0266113c05cc8a3122a11fa05ac0d901b61e7c3d091c518ae344c0248087006e3f0405a812d0172345c0d881c3021d02e606c91c518ae036c68980b5026a012401b80871f8203d402c8005017215bc63792bb1952030c276850d0a12346468885e90b42190409940c381b2036c6898005017215a468a856f18de05a462b91c5009202d409a8037010e3f0407a86f70e0247540618d190446) (q (ReplayFast.packedGroup 6 0xec01e896d0f7e1c8c3454285845e01ec4e78285045e0d7c03d44078ff21f0c1a9878486bf00dc01e862b086e0d7c155863d14a23d2c3108a7728020f764298a6a878b0cb479243a382f2214453b435f94f618fc518432b8f8a1c82181c40706050bb620482ec850b08bc03d828514b10c0e3e183532a610a16117807b050a0aaa176c2c70e524ca2155c62b086e29ea142c637139d08be3158437045e29f213fc04d00921c1c37d831e845f18ac13f8285055610d411782ed145a18bc0c58a2e85db18e452942ab8556272c31c89c6855718f431f8a2c850b013c026804b0c561fe42e387a30aa60e8c21a82850c6e18fc5174285938e18cc4e6427f809e0134024862b0e9a067426091df063e10d44e8820b8c6e296a0ccd3e309e6248a05ac44f00ca440448c855f23f211fa057c1f1268d016e7d185770b061e92008c35f021d0036028800508ba1e7c3d086690cde1e340068011191206f40da81a3037632746328591021e324c2b78165188a033c02d8c8f19420bbc6458f750ce64c6a02dc01101a2033c64c8ae7191d0046006800508ba1bfc377801103861384028800d002206d4337866900b60bbc0d48ca303823324377878d038620ec66b800508ba2b9c60a80af18922e3c04180b5105e328c5c786690cd62b146038225060644d205ac05100b22f3c3bb85050b2a47a466c40af8cde19a4177800508ba06d45738c150f4206a438081c107b63324377878d038620ec335830502ca030c89a811f16de2cac1f18c0680b7003400881a900a206d40e0879f0dfe070c3068cc3019e31240b2812126221bbc3c6883b19ae1c0417a8cbf1c46494a008c00d006e014402c805d000a11743cf878d0022068c0d781b118d2335c2c880f70ade0464448890f00b6330c06780dd1892334402480c328661aa46678cd923aa113c2d088d480b701446648c69001a001422e87a10cd219bc3c682ef00b632fc1c280b518910046008800d006e014402c80c9000a11743cf87a10cd219bc0878165015e31a462480f701a2033c6688cc305de2b9c1428cbf182a33040cc81c719920da408b91e326a50666064800d006e0144634800508ba1e7c334878d19ae16442b78a4b068502be3cf87a1021e0044006803700b20324002845d0dfe19a4337878d02da06f40dd8bdd0b22183405780cf048e177c2ca819905de2b9c1428f75041631fc65b8d3319de07ac195420b800a11743c6879f0b2219ac70782e51f82013c8de804f000a03dc2b7924313f6349c1b48ce8833300146548d1718de03ec0f5856f23dd02be3cf81bd000a11743c6859102da059402c8c4318be311c07b856f0bbe1654921934f13b100463d0800d0022016c0cc820b03761e7c0de878d0cde19a41778f75000a11742c7824715ce02bc6b98c7d19da34bc6b6867306d24ba2123c6ff000a117437784e0815f19bc006866905de1e7c002845d0f1a163c9758bcf15ce02bc63f8c6b260e320c2b48ba2815f001422e86690ada02bc6b08d2719d2439498d40af81ee02ba105c05100b200146698c691892328c2b680f701a22e3c08c8cd111224bac5e7889d26c2333a0ccc66f0cd20bbc3cf800508ba1e342c780510f42068c0d78cd318d232fc6248cc9070a15b405ac36901a22c646688ae71829016e337800d0cd20bbc028805900b61e7c3d08165021e068c1838478802301440088cc319a631a406780dd01ee312466880c3199e02be2ce80ae802300343cf87a10346043c0b28011033231742ce80b4833316540678d15179e167468840b5989e316405a931e8023017400880cf188603dc0578c5c82cb00dc337866d1a1d02be02e80050ada2702008c00508ba34546378beb01ee2702006c05100b2001422e801101aa05940cc92eb179e00346888cc3191e02bc0dc8c6f17d603dc921400d8022032c028800d070e0aac2258c89189233041c683071995003600880cb00a20034182844b189108064a188a0801b0664573816525d62f3c028805900ba016c00282010896334c6609135199e113c2ce84832796245c006935c840301442258c888333004406a80d700a206620b2c01101aa035c0288165033333442258d1282cb03240b28adf000a066400880d50196313c0618d11191e05940b687930f3e13b428685c71a32177c2d0855f26dd066622581658022035406580510192001422e86690cd63124661804901862b9c1829135068600ec60a8a7e816b4bac5e7401180a2309c002845d002206e495f4011802230dc5e7800508ba004461b80b5187e4b5c8708c211846165407b8051184e0164002845d0dfe1bbc9038891113a04cc0b2827f184905960f681eb1866307c0618c3901ba0c1c61640b59842004461b8c2300a2309c02c80050f261e7c334866b0cde19b43158bcf0b2a17040b684931fa2559c47080b50abe15bc2f28c3d034e06fc6128c31076e07bc95791dd04f20da461440b5984203dc002845d0f3e1e349038891113a04cc0f78637184a2e9c0d385908023308c00287930f3e11dc22780b5184203dc008862b0b42171c0b281990402307c0fc84f9017108062d08005089e014461380c921be13b405c81fb088630ca0ccc1650b4230940f78ab082cb16843158005089e11dc0288c270f261bdc3cf87a10f1a075405c85cf183e082c100884f03322b1c470401182ca) (ReplayFast.packedGroup 6 0x44a2292c7b517e50ec629283b0932b1c5c67d491b8e72246a4b1c4b71c41045e0a881168d0b039434242b189360ac2371c64b23a515562aa86e29287109480549338196540a1c2c7c30709213e2a5884e8f171f0c90145838f161e343c787890b060e0a498c81b28d9008e01194f8890b128424246d58e461b52494d3fb1f0524963dc90b2924700d488049098c3e464215cc0150572417a46cd29f20d650aa08bc0f7022d235e39287cb08e63d1412b826906de5284053c01508e615447ec8fc7014e13a246ac85314f11ef63de883a917b21540bc48ad896e50c2447c54b0baa18e2442c7411eca0cd437a908090db1e243c785c2909f013c02585d5109b1fac2e1483f809e012c2a99416906f07940f08dca8f9b233429984b70e7e19b43358793000a125422e85190a3a43cc18390590c3e196a2e0c015126e233415c85330e7e12dc50285190ef6038c7bc879f0f2613dc2ec81610b811f162d891468f4f419c45045f192da2aba1a9c3530be10bfe38e803b218219ac40990b725260bfc7c5875c8ef30b7c04e47298a02031c29d80910e825032130c015275d002616e935f001209822f8c7f923390f4e2a087df0e62103ca3f878724e226dc81088450be20f4a393d2a52546114c9c885b31e6e1b14391897b02191c860eb813288ff222c48a80b3001611fa33fc44f0936119a14ac2b30f4a0dcc901867f0da24e3439d82948d130acc1bf929524691a1628480c68c83208c1aa928e8c731f042c646338fd61f044b14621865a18768c683151f4250622fbc25d0f7226b446f8bf28bdf0d1c8c245cf802a1e5c3d187a7126600b22e3c7c306b20e122bbc1550265159ea1393268a4f0b4418b452185e60be41258276868700541a14479802a409221bc747292e10b6154948e87bb0054025909a878b034427980b6874716cc953802909290cae3d9861321d25212155c85702f10a160f281f71c7501ce3f98996807b1f0c7ab403b8e7620fa01cc3ef232d005e3d986332ae9005600b801514d500de1a3843e802b005441283a2802f00544298284802b005480b803714be10dc2a08015078a00dc4f791571406005c542825d0f76105c1428039007600f41f78afb223243f488f89d702e228541a28999082638342b78ebe802f10dc00a9157006e280c3dd8017050a00ec01e87bf0d121ae4546807314be15041f78afb21fa447c4eb8a15068a18dc8b84073a02e005201bc01507e2149a00aca1d002a005c1d68a0a802b005c1558037002a01cc4f7928913d501ce21b80730f6e19841ee82850fbe00e401d82c10a4e280c1f0825d2ab610b42b38e0a80e7005c039832b0f7a40245414015806e005c2018015152501be2a08f5c806f0aac03780370e1a1c44290406f8556278c1ee8285069a103c21b8017102e00ec01e852714061eec1f0926900de23cc47888d111be11e41b68a850ace1efc34486b922be2a32293c01707fb1ef485143dd876e005a01bc2850e9e00dc1fe83dc806f0f7c1428731081e0aac1a687df086e005c40b803b007a00dc29082c1206623cc4789021137e21143158403150a280c3df86890d161ae43dd86f3151a457c2f7853d2a66297a290c9ef065627a201bc3df13c610dc3db8661050a103c3ef82c12066556c479854111a211e4501803713f911e616090d10eae3ef2216c9ef140640cc2168f4088ef103c1f28b2e88df458484e8f40888b1c9c864443794860a1483f83a307bb0f7453b43a3802e005638e80148607105c176c3ef089901ce01e8a850d0a2a4a00bc017050a20941d140718fbe556a01bc727006e00f425d861d09d1005e222801702f101be01b803b007a3aec7738dad08821f3200bc017050a01c4039806f07821dd442a8a1080df11bc00b8437149e281c142845114320fc488f88550f2240245264017886e25b418189f905da27748928a1907c20cac524825d00e601c40378017070e0a1401c8037007610742018eb91d7a382c20889c923da0904ab98e4488d7100c9ff4445952e10dc4c2828486d70d1c1b54437850a0e8c3e38071007200f421b854b0bc6189c2c54437807200f43138590850b0a1421b8a7a887f198483743c587da0f1221bc6251ede00e401e87890f2a164221ace69236a38fa142c2851ee229ea204d2b50bed0d7e3f3940685570ffc1e2428592da290a117c7171601005e117807b05560d7c117807b087e111400b8a410c5e28fa00bc22f00f60a141af8437087e111400b862b08120a5c25b884c8813031421a8017007618ac8488315057a1c1c16382d1064221347f692ad242650a435183a7280627fc235840913c511ae8e38a54888b18ac86c8a42887f0a1421b80c5086a18ac2354437845e01ec23c843f0c5608bc03d8017050a10d42908143086e00ec01e8fab0926532c222879108ee3b32290c479045e01ec518863914a111e611782ab00f510fe21f8a5888ef484c37987070d16521c19a86d088d7050c23b435f86be0a140a184350c5611ac0628477848208b2235c2850abe0d7c3158437075a1792222c80f242510fe3198a30886f1fe40a185c12a461e8ca65435f845e01ec315843714a20d7c53d8037007a5004222435f845e01ec1af8a510c5610dc21f8a7b088b18e4518443f850a08bc03d80170c5612dc4269213075a1b42204cba507c23fda1afc22f00f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e4584811d0eae0d9c6338c5f01aa03e408d889710fe4c943bc82dd191e0dec3ad8efc823b1d5c08e81bb037a31bc47c8321161204a41b3855f18be03e408d8891113241a447e83250eb63c7c77e8e5f105e172c1f443258eb60d9c2af812918de317c47c8321161203e408d889911fa04740dd81bd1e3e3bf441783e9064a23ea2e5c16b05b63b0c15993710092172c6fe48fb809631bc08e81bb1dfa0d9c2af81291c5e23e474380f902362244834816b05b63b0c159844318ca3c3c2a8854b015e051c1028dfc91f304746378129034e06940d1875706ce157c6338c5f0eb6035477e8f1f105e0b7c1f488f911f6225443f91fd0235047663781290abe1d5c7588367023a317a647c75b1d8531be1fd8c6e99170b74050467385ba19ca644c0cf01aa35ea22cd10d092211642c84c6f8c4a31ba643c1e703be399263dc1df03ca3972637c32102521d3c6378c7b18fa433c3a780ef0a760744190803d81de05ac12083b70766449c9cb801900f654d40cf801d007a3f9c13a4c7d825231ec0e880ef02d6497c89e92250b161e8c2a8854b070a27e429d90cf09a60acc9c4801900f6012400e82751fce0be40cf820323bd31ee09487c318f6135486780ad0b221e8c1c291cf056600749e34c7b825231ea637c12903a603ac63e816f18de1e8c86780ad070a473c159801d00f531f609481d318f713542c54c79820a0522637c1290f86074c26a859098db077c535411d81b2055c08e4c678eb636e2632c1bd278e44f2630c17910ae2d3a4d5c74f117a26aa62fc75b1c5d316e38e94d498b31efc7aa4c57925a0cd49554b2f965e2ca262ac5e30bca16542af8c4f932646e49034c4d8dde1bfc2724c4b8f860de43d24c49a43a19fa05cc44f0171311e8ac802c988725b45d74a558fea170a4cbc417223e265c94e8a54987f1d5c71c4c3d8eae375a61dce371cd2077c6e94c39987207c40ed81ed1b8530e621a81d903ae372261bc889275510e63158438986b11b40164c338e96212249ac543126a46ca0bdc17702f530ae0b580ef04c1309616386690e4a1c22610c61329ca3e9c87343778f860dda526c0491499307e2278901120e48642404c1b893a4e7a175c2eb182f092c13945898f221e8c2c44c1389e64df49258480981f013c4524c0d82b64192605c68126ce1e942a5845498130394024816f04c1301608294709803036c0f189cd115e22c444e906123ce4e2a5ffc0f727152fe6248910d0a9e163a5f9c16d0bbd2f8e2a684c10c36181a5eecdd11cce077c71a4b798e9a2de2582c349069a2c125eacf4320652cc65988aea9787089411480c50cad2e5e1a48b96976312a42e94ba99752362406a8e149753035c06e8d829747196c32c874928c12c965928ac117a618c45f0427b8d0209ea473c34d0fbe239c8a54b97868e2cda5c3c04d055e01ea5bcc0c521e10f4e1a683d296c30edc5854b53849a09e25a6c21b0cb52c862888b20966318bc5744b2f963a18bc58d4b2b8f6e1eec5964b25964a54bc55a4b258c6e5532589c2e10ce719cc5764b0f8fd65422584cb090eb61d5c7434b099ce61d5473b4b07818a4aaa580c7571dc12bfe503844c95e72bcc5a88ac1081a2dda579caf3081e104c5514af3966e10445504adf8dea1bb45ff4adda0fa41ea569c673094e1ad23e6cb39068e2c3a3e3c30d0a021c222e0c5c10f9a1dea3b7c7c70edd2b1e26284c700592b163d99570958705c49984abd8f4a162422e800495670d241f0892487af1a945d2419786c6065c1eb43fd876e2ca21f8c3f107fa2af455991410c4e2ed255ec55f228229ca559d14107e24dd45394aad875a2d4221fc349087d2aae2ea817888ab115423a4103a6621834081812a954f0adc15982f2952f00bc06a8ffe95271d6c06e85308dc305542e890970aed1b7637086dd1e452a3607d81eb02fd2a1633487bf0f492a0e3929436950300c40ab80d910c929fe0b485810bbd29ee07d859b0e4129de27a80b694d7032c97c47f78fbe1fac2ea854b0c661a8c1c8812d1f85144639a8510851f0a3c35e87f68d2f1a5c7b94a5f883642fa52cc41b22d24a1a52ac363097d29467ca948c949f20542a090fb217525864b08f40875318ac497409d81aa0a7c842809c802b00541d446a9802a1aa2193c015064d293600a903c833700540cd4a4b802a3002363c0150d8d24e600a893894930054aa34095802a0252521c0152035290600a902e947f0054a5842d7802a0b5a518c015297d1a5600a8694891b00542464a2f802a51aa516c01520ad287600a8fb486af00541ab4a19802a3cba50ac0152561284600a94148bff00542ff4a0b802a4982504c0152019281e00a90da866f005419b4341802a0d02502c0151f6112fe00a84be940700547e349ff802a3f624fec0151f8127ee00a8f2693f300547c049f7802a3e1a4f7c0151ef100b600a802c80f7005403d49eb802a3daa05ac49b016927a63cf914f0009278e3d88ff893bb207ca9c49d9827608b22d1c79f0f2a1e6c3c785a293af005481142f782aa167427982f68a5f12a429749cf8fd6539a1ecc81907b1002615180088acf034c2b344778e2e11da4e6c0d31239272e0c18ccc937b45944de427187c609c21e3c7dd078d1e063d187808c6b1ecc31a49c983062ab24e3c7cb297927063da945293331eccaba49979046) (ReplayFast.packedGroup 6 0x3ce07985d51a4503ce21d80f3117a29ca079c0f3009202ec4f540f381e6175410dc4031a2503ce22480f3035e10f468c40f3843603cc0b789f9087a0c5210dc16f0e9e1794403880d0436133491581af0ca2346411385ab0b6604fc381879c843705bc2f2880d101e201c10d843d045a42640a183bd1931086e0e5874f0ca2486c10d85ad02de1794406880f100e35261d68c989a8f036406d8ede8f3b012c10e879d0a461bdc3d24d4587f62942381c6f90e06148a6a0c6f10e0613a2695d3fb010d348e83f8d129a3b291c53c861314b5346611285b10455344e21d89aa9a2305e44e48a729a1f0dc46d38de90ee63a62686c0e50a75326618a911121e23e947d08c9900565102445c8a3111624ca546c0831519200e40185e09a0b3c5c3ab8ed691ab235453e4b019f522c047904d03957e33fe4298ac09073196c32f84c126611a5641c869499fb12ac3594b3196622bda67dc7cb24b133d65e491c717dd0c4e22e800506260c34a4c46ed8dda1bd418b479d8e9a477c3ce82510631329e0c481950cb52b1e5639330950709bc54147118e1a1c445764c8781de14ea61fceb51bc213e4757437b86f61d5c64394aa987330e46534c1b987e38d2498cb0910fe24c2278c4f1183532260b785de8ef313440e9437b8ef20dea1b8cc8906e11de63bc949d1c9533ae4f88e3c99d30de415a92048cfb138c391867d29ee543a63bcc771c9133961ff81d299bf1f9c6194ccf887a21225c7cb8f1fa9322606c8c88999b1cac17c4cb3815608fc0e74c998dda400a633cf710bb923f66f08e6d03d6390a368c67b1612075c368875b8eb623f2368c67b0da21d5c659489991321d5c6334c778eae397a498c67b12620c92289c5130611317e63b867a864b0c943ab8c5e98ef31dc3ab8c989997332c3ad8ccc996732cc5844ccd8eaa3b8a665cedf0eae3c7a660c2b5221d2f765ee8cc103b2075c6e24cc19bb207ac71d4cb981c60d0a659c1d71cbd0ec696583b10eae344a33dceb10cf5326664c8e8103ae397264fc54d2a490bae3918687299e0baca4c4c87990e327c6e64cb189c6009425e9130995313840e18c4c813312f404c44e18dde1bfc2704c7d940630d463e4c47a53a065c623410f8f421e7c0874ca79c863ad40f78e6c867303f419c4ca580d6177a64fc1e31c0132760b18c7893e327c40f181d71ce9326e0b783c09933076c0f08e38992f12dca3242fb8dde1c0417d4c958de64532178c6ed2ac90ba617482f0991f0b049814279849609e200cd3970032067a63ec02d13fe116a63dd4891dc931960188035005e361a1cac3951aa21e9243fc87f18c931de63b81db03ae391a63bce6f03c238d2637cc7b1bfd21fe06c887e98cb21fc06e80d51b2d30ee01294a6987330e40eb81dd1cc930e671c81e31d1930b660a900715d92fe600282f3185a342c68e8b1319bd27a66f08e4303ee3aa221ac78d13d100f601e8434975315442a69542821f043c4fe4b538cda42d221ac4351872373c0fb8e3293e338d40ee8e4a939b075c0f081e31cfd24c607c8f9891f7078c4e648f991f23b6c24d8edc91f3129c2508ed891db2d4c13c866f0f49225e16d8aec9107114c8db45fb8a8617ea368ce971ce6075c724401d8c4a0072202c2ab14f1099e84789aa82370aac55f408d809a01ea01ecc39187607940f08dc0803b0234094855f0e9e046c00e8f59080a1b4489e80ad0f46152c0e981d1070a234c12082670896110c01e8c7d064a220c44c489582de037a01ec04911da27fa00ec01d007a038412180490b470ecc03d42f783de353201ec01d023604a43a7889707f6074417b844b18fa112c122812907f614ec867803c85ef0074120812907f60e9444b811b011a1f0c2af844b112a44f42a585a311f6110c17b8fe31105225609483fb03a209041d2811b011a157c9aa88fb1fc60c94221888391f2225476f8ecf1daa392441781f7157d0bde498855f1c2e38546de82f709524f8c5fc888309da5242498c0cb01ae379a44ad3e310fa225490388fd8eaa393247dc08d113123e66f387551bd922666d487551b49225e00e824301ce112c22189f9062921fe43f80d301b6369243fcd9501ae3a5a3cec4bf03390dc61b88dd9019636522f4c5e90c291de60ef81e31bd5037e02480df00f5007600e86d19fc60ed41db89ab1ede1fc42f1467b9d2e1d5474e43259c361d5470a401d8766046c1da83fb227a1e8c09481d3003a0c922e5ce191b7a13e4709437b9bb238ec0fc8e9a85ef385c70a8ba91c0636f417b8e1286e3034c0668d7c803b007486791ce864b02ac03d41bb8fca24c208dc3b70e9e0fec1da81bb24c60fec0dd920f02521f0c92c408d876e02342a593bd02350476387871113e1046e312811b0e9e0fec0dd408d811a1d3c08d816b057609147f1811d1355023608d8fe30e9e023490b816f0bc61fd47b789aa811b046c15d81290e9e456c89e8c770d9e46843a3867b06f61e741b88325011a54fa1bdc11b0e9e3f8c1bd89aa87d31bc438184e686f71f0c15d8f770d9d0d5e05f80f2864b0c94364837b0d9d0c963a38324811b1e5c3ce86d10d9e11c43a383e9011a0d5a1f4c74729ad0dee036847106ad0c963cb94d706ae114c23891050d41024e1698093063106ee094913d0b161e8c9008384823b1b3c43b807a82370c84094855f18de)) (q (ReplayFast.packedGroup 6 0x2e3a192c0b506460ec40b1801524650c8e3a780b50cd6485a09ac49d02690ba624e8c12816b03cc05a82e90c4e1e12174c0b5261509e604188d88437113c24d8482816b203c0798625043602d4133c0f30e9e29d484786291355086e079821b0afa099c0df81c703aa157c0d9893084cf03cc10d80b5036606fc3138266843702d4079821b038e07140ea81b3037e05e40c18930843703cc0df80f3016a086a133c6d10235086e33e85f0816b03cc0df85d90fd603cc2ca82670b5616c42d980b50cf6136426b84cb09a23164755821b04f2365474e8e9b1d2a3a4c6ec84f9183e0ac643e93e284f31d6c3ab8eaf1d5a378461f82b1120222248ba421b8cf61d3c6868a4d0a1e13b410d8cc51d3a3a547498503089e0ac4488890528ce3a3c1bb82e904f1086e3ad87571d5e3ab4158891120c22a0c1598e90816b03cc19284d904ce16c40e2861109ae134422481d5016a0c8c1be821a8647039402589ea816b075463285b30b6217643fd874f07be165406c87570ea611fc2e780b50b96126c22786af0ee60c8c14f82a3231221f44408901120e262c241846308ca1edc33b895d12b225944d6899f106221623b9c49b008e03647ff8721916a4252357cdbb03ce36022e5cf1903ce37e205acd0d149a143c276829b016a172a2e7c157190a086a2e5c1d51aae3c643e381e91e0911fe0ea8d631e3a079c0f48dfb11323c2a224c74f01e60c9426c82670b6616c40e2847f0e4211246d480d3139a31ec8eb8dec889303cc0e282670b6216cc19284d908fe1c8426888f909ae132c2ca85cf06e211240ab8d831c22172c6de8c1f186d11260238c650d5e3684227844904751abe11a88af1162243c830890527c61abc6f245cf8b6623e463285b10bb21fac3a78d0d149a13b414d88fd0ee6055c63885ce91fb368460f88b3046d1dce023923c8e43368c709815727b606cc738447f89a21d3c26c85b30b6217642ca80d90eae23f44e6847f00c2055c6c58e2b1b7e38c422784f9249a4eaa23fc75701b231943908dbb1b6a360424d84f908fe4292390c0470eae1dcc584849b0e4236fc27c8e308e4329bc39089f111612c2678c84f91bf11dce3ab80d90ee60ac405a891113e30c8c84447739c561dcc6fc49cd89a2132c26b84d90b6217643f58d0d149a13b414d89cd02ae32142e7c503101a273c048924f04a6173a4e6cc65016a27346da40b5808e02d24e6d3db03663a0a47ece2d1b6e055c9ed81b31d092266686850f0f8d1c8606c8c188d5f113c90c8482864b03cc192867d83661b42192c0f3038a071c192815711324f6c0d98b088893129c45888b3120a21c4357846484cf03cc0d980f3038a1d3c2ca82670cf619f439088fd0eae2f742248cea91fb30e422488fc8e431d3c33d84d90e4236547338e071326227c4519061122a4ee406483710a76134427685091d260ac474a47218e421d5c73647218eb60354390475b8eae366a390c7571b3638244c9889f20c24ee233ece430eae38ea133c0f30e9e099c05c81d50e4219f40eb81e303be30f468684490a1e273465d84d70f8d19f63a78721183607643ab867c8e432f7422489f08cfb30e42248dcc81731d3c079826709b2165433e80c901a603641b8853b0eb63644276850909a203ec6d180b91b4119f607981c504ce13642ca87210cfa054c580c23510ff22bc458889d20c2479c099426781e6099c0e3887e84cf099c2ca93b116111c863ad872127623642390c7210eae364a3adcd8d0eae363a390c15301f6418c390467d98364f6c0ab8e030eae3812133c75b18ed08b607d872081e703cc002845d09c203cc673874f045a099c002845d2456021a1f4c3e9244219f2079c0f308061e16a2889aa88931434686443d939605e21bdc5531ea103ce407843d01e6086c410837a887b0fbc1ff83fb045a10f422285d50fd603cc1d68449101a0ef41bd88210aa61e145a9910f28822c040d784e29603332c62f8c6e86f72034224822d199611142ea87eb01e60a1436881af06f51b4633d8b090da207742d88b0098df0a149fb8d0298a30334a1548d981b623620ccc49d03311dce0ab8772947f189451f4b059b8e376a050c0d701412a0e06a8c8a82f7103c0bd4a7b82b62ec23e6cb050f9929de0688a76943b056c53d472182a61c824e3c821138d2826155915c93d30a74a1c47c98e7e1f22497c6c515051eb63d18a088333035c0cc46d38f6a1b4a3b9c0d30ee51e763838a1c86f70fbc1f48cb11a8a52940e5422d8fd617543a7822d06f63d2c84788e10f3e1e64334878d088a0fec1ff88ed0f3a33bc4298bed0f5a2c9a3cec74f06f6111468e87038a6a27aa1bdd22b1a5508b6116804b0f3a03cc1bd822d0b6616c4381821a845b08b4024879d81ca27aa116c44901e611141bd908f1a061e74407843d04591e761bd85350f39201e4298bb28f3b3d2c2ea8445099b34744f5437b8e9e3434915921b06f624bc40685ad0fd61754407843d1a91083e1078b5086f73dc43a78d0d06f61be4382843d06350df66628c5103ce346a1bdc0f30cba1d3c6868c87088a203c10d837b1a050a1655f8ab50c262aba116cd05045a1d5c1428de8845b31bc4f4421b901a17644e783972a0106de8cf950081e7086c07981c1036e06ac1be8807101e20342ea801b045a10f44f580e51a3108b61d883e914a1) (ReplayFast.packedGroup 6 0x65e22680e9066a08ca0c0ceeb1e223a9472c8df31632056c11b80cd06ce22c4a69889300fe045c6d981a91c51040e000865b083e113419a8a7480171b04000c0250bce286400081cd032e040c19c82710c96002c7a7811f0fd9002e0ea8b191cf23bfc74f8e5102b608dc07d88af11622274454890526c204c40c08a8d02fe3bd41a68def001644341118ef11dd61294207846518062bdc4e08b2884e300040e6810304e1065e1fc8001039a065c138ca191159000650c80250316197c28583e91fb6000492f8b0c80032bcc2768b1904e23bfc74f8e511dd6524c0ad94330a2e0c1c1878d471df23bd47688ec5047a12a42ce829f000222d21f4c3e914e9142e0cb850b065a23e450c850b015227ac6884197865a065a285c18f015a074c4e68125066d0fa658481cd1f964ffc50c86090ab6142c3f64197883a1132044c4511689009604481cd07d2208c50c865b0832504c62381970f2e1e8c0128603940a0e0a1f4c089039a180c1f483390eb620362118bc28eb702241f4875b039a34444068f5087d3180c04488fd0cae142c53a81cd024a32cc42c83e892bb0eb40bc48fd8112040e25d81cd07560e94081475b81123f2a301c0890cb61dcc30486030ab634443ad81cc915b1dcc6888609101b156c3ad46038ee6142e1d68ad28113022465381d301fe142c30187ed9a221d6e1db94f48e7f2da45ba861316bd180e1d294f48a1702240e981250a162d3457f450b994e2084301873f0a162c3447e87ed15a5142e39f80890a151d4e269951a8e7f02240c5865f0c06544439f895d13211cfea888991101a1d4c50a848909a60d5c4f546c18cb6441c32b450b83a603fca7a40898112329c0d4850b0eb6196c32b8b4d0432061439f8ad7074a007489e879b0f4627fc1db838502f2092ca0786c08e7f441c58c8c1f0e7e26f44568c2d0f9e2b1a616d2a3086e3f3a39fc4b70e7e316c28e92a323b63f3a60fc58b08da00b445682cf1f9e0a4c8484c13876e25b23adc75b1612304c4de4c1b95822afc4298aba97bb2c9c594885316452c665ee8b1907ce4232609c0ab13d52f765938b0b07ca2b2258ccaf507c22dd2586c3b71a211f3e3e785690ad6387a4deca7312da26f2584c18b215a197a56bc3b7074a344223fc96d08fe2d7c1f28ae295a705e44b685ce8eb706a44c289910352162c23687c71429142e28586570a662264563870312d9142e410818b0a1613543ad82cf09b52b1e5da8807175d29d61d6899090b304941a043e998b61b2c1f44371842a196a119c9eb132102de05b8d991d320b7c74f40b7816e056c0a98e60816f0dc46878233115e41a442c80b705be35fa47cc1d301fe23e24f8c3b500f527363958c951fca13a416682c91869262619e871f13120be455382c904ed267e5d4858c8a17142c32f49858a9a18e24aec95d0c71259656b83e7161925760928a069263305c18c48fd8f8649aa3adc18b145e197c2608a2f142a180c3ad48f983a648d417948ed876e264246cc7b30f621ed458c489989aa06a42c5437d8e2e0df2440c293063121666d789331bdd0a261678288887f206c21f46098c1a1824260865e901b1f0488947c7859e552a1ddc85102f10ee61dd83b88a7314e403d46b5854e1ad2152c2a515a51e16164802c8ee7153441c86088eb7141422d47538f8244e2261c82109851ca69568b7689cf139c5ba41f79bbe07dc72043098e7e14cc18488cc8da32fbc5b68451168d1b1e25a885109cf139c60146c197fa2dc42288b4a8d5f1064114467d800a117405680868cef23c446f867711e519ee4dc88df137619de853825d0c4f3d04a57836e8be3039439443518e820d443b34271957e2a7c5518a9d0e2e0b0413845cf930a2ed22e5c73f0a4515f60b485810bc90a2614483188a1f0014253849b1ac1139e2288b4e88ff25b45d94095888a025423f880f207d11fe1f7847f012a02d4536861f259911fe2ea8095016a2dc45d78bfb0f660f7c5ed86130cd22fa43898831135a237c33483ff07f644fc2928b2286130c2428e409588fe0cd404a44d78092013c28d447f816a02542ec8a6d140d118e7a1851088931bcc37d876a81e71c7436086c70a7202ac07943e98e3a54521dcc3b900f502567b8809486fb1c4c576409588920254407876c83e70eb45a5409588920fbc1ff83fb088a175405a83df08fe2dc45918baf17f629b457887b5069207cca9a8bdb0c2611dc1178b4b0822025455d41f3816a2bc438b85d5175e2dc43f583df171a005c5ed912d03e6187c92b8abb0c5616b40b881af0822118c35183e906f9132e2928257286d11fe05a8bfc8893112438e880f1259112640783ef07fe17543f580b507be11242a9953503e6187c891921b1a1a48ac31585ad02e22ff4231840b101a3522231cb7115e20b041e79021137e14448888bf0889302d42ea83fb07fe0fbc5fe83ad08922dc45ed8b23175e2bc45a587b50c2611da224c44517f50df65b88b2315e243445f44377a1620c2205ac403016903ce07984e6864b012465c43238c362b1a079c4b9297502d6a2880b51356235407942679726214c5c841f38aa612eca9940f38bb2281a05cc1f31bb902d607981b3064a02d419183b101e602e43128266817303cc05a92d90cd20c8c1d884d9037e1e7c3cc83ff0f1a1e4c1fd88ed185a176405c83bd149a))) (q (q (ReplayFast.packedGroup 6 0x29943538a688fdb01b427b47cf8dee1bbc7bf876681233f5c92380912a79191689386448f9327fc2c643f1917a0fc213bc2f105e632547c482768f3f1c64a3c476b893612946ad46cd8ed61db439d86cc86e311d41b8478f883a34423bdc659281219723add2311935163e3c4858e8e7f0bcc5e582f88e53046c55d4715891e2952376c40f11cd1b9e4958a928d87235453646c18dea42aa2b0c56102f116462a585908d7f152c2e145bd9aa616f2357c00518fe32dc9828d6c8a631d6429845d98bb201ea354c6b918b119ee0bc8b2916061144585464b856a09ca2e8c4a90ba119162a6858c8a431cac29042e784ba1c54173463b8582206ca6246398f7219ea09ec13d002118b61df83368c2f012402785ca806f1f9401b460f8f8227fc8cf4609887e23c2303c2cf1101163e3ca858e8c070a3435f9494814f1cac05345ff8a7e10fa2e9c4271fbd16a62a187d70c5a11f419d8935129625ac3ff92728a8b19942a2906c89331d14a4a442f893217f20cdc19b085e2ef413f8a408b2f1c5412e8937119a1a8c19090af1749153e2a791388ae3034479f852c8a5f26e44db952d07b114ae26384c504fe00b2285c445016d133e1a483c68933206c3734351818a2c1c1a84489866a08e4939827d0d461bb449641db8f26076a23fc7b50f622c7a23dc7e5069a41b2236c74128e5118e4298b70885711cc50543e98c5a2e32152c15705490dc625d934a867b01fc2954303867a389a17fc78d0f3e3ecc0024253800a117462642378bfe18320edc78d0f421e7c55e407580ea14ea0cfcc25058e41ca08fc6c300f504364fc810c81330b4c04c40f3855224c204bc09703b6133a04bce7f03ca3752012c80b100a1e92000c0250002001422e878d0dde20ec52580970d52073433e82e5179e27f4193811f001a2c646978cc91a4e324c23d8cac812f1e843c6879f0f321e4c55e86ef10760014592865b1a6e35d46b8867d0e7e494c2b483e5176500969668001800211142b880b726ea00060008097004a286459281890856073419c86ae804b025c7f8809700020094759818901e6105c87e8f152002398c0f08c1a81e70cd41814025812e03cc0c8818d1046009488f41979bea396c0ef8ea68303208c196911f05e632541788c2526cd03ce04b8189143200040e9818101e63c047508e250ad6065c77d80eb09aa162c1428ba1033e43f47ed419f9ca62c142ce90df0a123bda0cbc15b01b608f44588893240e301472940f3812e062450c8001032e067c0799253046e2f44601841721fa40045a784131fb908de1f38b1d0c262c5a079c0f3012d067e55f8a9d07ce2a7a0cbc0ad03a503ce7f4911e812f067c000809701e608dc0e6819707d2031456e4237964a53ac08141978456089c20f833881e7025c0cb800101e63a84780815b012e39ec12981cf039a0bfc0ea8237116624fc23183710ff63c042af8bb11df603ac4f54463839a39ec75082ff27fe26421f4d39b06e33e8ca1142ff82b634d4a378e5303ae03ec55f8ac115622a8c54e8a9f046e1ed42cb82c1115e01c497b40f384a6025c58c8f4f01e5094e04b9520833f025c0cbcf4f032d025e04b8181832e04a40e983b3015627c2079c3b708fd025e8a980f317ca05c40008b19012e1ca45978b3106920b041e888f311e240847b090a7136606044c8819f17a6300c5f0854322c21ed4a598bf704a6184c5da4253a18a236c67a419f8fc2214c7cb418196622b7462d87c908ba3f3c7a082ff19ea17145694097a2a62c640008f031e02025c0c281811e622c64563856b29ea38920c0d15316320004750809703aa08dc459893f116225440c381851e02056c78180f317ca05c42af86170c2a094c0cf818102f2421c2e982ff1de6127c7e78ef683032c6469a87a910a22f4c5bb8b931652150c3eb84b1069241b40c042538abe00047508f0102b634e44c887fb210e29ec2e98ef31df6127c236889909a63bdc01681d311064e441298578833f13b43a785330a5e3bea04bd153163200047508f011e0603cc0b88c3b06e2025c9298ad3050a1cfc160819f05fe2b1c2b58e2501fe51bca868dc6833f383c24c8ef7257a10442318866812f2c64750809716323a84780815b13221f044cf80ff28de06a4a868e531b6231b46f8409796323c040ad871d0abe34e419a87411da6025c84a819f116203d40908893023238921b8d1531632000469c8ea11e023c0c07984ed07d238941b8856b0ef62b1a1b8cb191a721dec1b843e981fe51bc0d4950d1b62371c8eb8df086e326445d4863881e7062c079925f032d03ce07983710002436456383e902062c64517850b0e461222285c4c10c0e51a423a86450f9e183a1f4d0d916322b1c7818f010ad638940c794f486e300040798371145e0b241f482690b510fa69ad954886e3435c3798707132226140d49150832f0edc56940f38002065c0798ad284671c64a2340f3aac61e3c3ca8811077e03ca0cbc00121b1040e9628bd3158218ec5c94001820600020c0c9490bf9040e222857126ea02de0bc8a7310aa310a005d06b0a590006000865b0206002c0e68339101900963cb87a30c05002e081800b0002195c276865b03aa00946538b4d06e208640c0819704e202dc19a8991076e2c6477f8e9f02b608ca138caf7159e103c56a42339d3e39446d78c6d1bdd) (ReplayFast.packedGroup 6 0x144026804f0fda003489a8a68801b014400a86690cd6201400a80510fda013c287804b001a01a4026803f00920274002803508ba1bfc6508c63021e054c0ef816509da04fc9a64165802a1fb40258ca10092318c0ef8153009a013c287800d007e001401a91d7188204fe4238c1880a3027400a800508ba014417289fd027e10d4985413f82d24f82028c09d002a19ac3cc81db0cd2202c0a38799013a076c00280350cd21bbc3358d7719b635cc02884a50ad2056c5d58a45259a2e9c544867d24a604fc60c8873124618c42ca8d61136a35e209fc6690cde0a6c12d827519e5043e04e8246812b005433586690d921e6404e81db000a35b46bb8c7f0ada0252061c0150fda013c02586690cd6210c529880516b1027604e80150f261bdc22384411536212419a8990813b030c0dc80c3002a4c84061810f038606b404e87010dde0be4334931102ca2fe4339813f002a1f3c4e28d73197a31040ad856682cb1c0437782f5000a11743348260821f0714061c0c30dde1e3441a84030187030c00a810f0c4a0bf2087c147021e1bbc37b8767089a109400a8990828f00547bf410f821e1bbc37b8767002a1e4c6678990821f005406184f70c4a3042061c0c3002a1e4c37b86ef0f1a20d404e87671322109442440c38dee1bbc04e8767038e06cc0df8015000a27146b98c83188232f466d856d0741027600a866b0cd21f3c3644095802a19a43358bb7002a19a43358bb880370f941174015802a112c00a86f70e02110c8e18316802b005404e8325002a1bdc38091c320ed0056002845d0186138404380eb0dee1c0400a90810771005604e880f02de001422e80c309c20054986808701d6025437787bd006a19ac337866d2586043c0d482e5064e003441d801b0baa048424a8c7d02ca051c28788671832054c5438a688037006c4f5410f812a027440780c3258606bc37786f70ece001422e84e1010e03ac3de8435245632247a584cc818718941db809d018605bc26c880f012a1c0437782f9101a0bfc3348bf90ce6005498681d9000a00d408781ad1f46006c41d83bd0e0629343bb8b8f0a1e30640a98c8d18460cf4622410f8186136404e880f012a1c0437782f9101a0bfc3348bf90ce605bc00a930d0dee1d9c00281c9021e129c3ab83ad089a1a4c41d8669227e074c635410f9882320c6798d0715060b7c45f825e818718940618253013a203c08780ad1019043e04a800508ba1e8465483848187001422e8ca9012a4b0c04e880f07623d9c12987fb0c3e029405581b1075a113406183bd14da1762061c66b0cda12546528833021e451c213822111c21f8406141af8e021bbc17a800508ba19a46998d171aee33bc5998896828f07540a38b8e827f0b6c16f8c28812b04fc002845d012a07040434095813a04fc04a8435194a177c0b1800508ba021c0d782e5021d074e002803500a2055c841413f813a02543128c888187001401a8cd91ace35e46408cf100a21d54152409da17204fc0618167013a23f41d3866b0cde4a8459a86f70e022b9c18c409d813a001422e86ff0dde074c2744261997e30547118aec83a7027437780c30f32076c0e087bd027e03ac80981670f261e3440882bb04c2303c1ee884314a634745b9409d8186070c0e980c326220bec38087a107b604fc0b387930dde1e34408883515ce005404e83b71631027600280351a5e32b44738c3119c6342c67c84a505ba011404e413f800a117437f86ef027e139217fc2fb000a19a442c41d3838a030a09fc0c3000a11740e184e081870bfc061843305fe030c1cc81d30cd21e4c3c688110cd643d457386ef29fa19bc19492eb0d5e23345e7813f0cfa3cd209fc3290e021e84377838505ea2c640ca8a4b07aa04fc4e18a5288671bbc002845d0dfe06bc27442ff88660e643c9878d10222b9c66180c30362309c44182ff0e021bbc0d98cc905f20b7c3b289df13d519ce00286691862338c3398d3c8d5f31d445e80f7192510ce1cc80c30f261e34408866f0cd206c457387010dde06cc17c8f350cd643d40288899000a00d422e88cd0eee20cc3b591c32106220447c41d980a2330c06a8c26827f1964219865681870e6444c87fb115a22a435781cb19ce03ac809805105fe001401a845d0cd6383c68e82e5021e27f40b08d3f04c2211c46a8bcf0186165409f930f27d60a140ec8cb491ab001401a88330ed646fc2b4904a915322a40e491c3246522b63fd88d5000922a626c8399800a11742708399000a117437f86ef036213921ccc7fb0e021e841cc8445076e111c1ed88ad065a2c622dcc5b902952036002845d0dde19bc1599180873324ac7b388a90ff61e4c3c6881105764ae45e283b7238627bc961883307322032495c05119a20374661476b8ed6001247ec0ff0f3204ac0d681da91f31fec0028035047a420c459893f210e33b414e8d0091cf33240ad8d2e91ab334c6349305194522f63fd80051a5e424c63a48ad800a34bc63a93051959203644c87fb000a00d47ff90831282334c4419086873300144068fd31a290e561cc83949153001425184a51ac907660ec8c5c91334cb499a4883800a117486e4881901a2faa433c00508ba19a43358cd7199244d460a882f180d216665f8cc9184e2c4c66d483b808a010c646480d85460a7c66e480b82f2060c5ca480582f2)) (q (ReplayFast.packedGroup 6 0x32bc0bc435d851e5132181c39327fe0d745da945106ba2ed4a9d8aaf06064a0c20083e506e62b8a200c35d176a54ec59f8ba1025e10341c984251c9d0e4e14783fb162d0d761ae828f076e2c5a1aec83d06062094569430397660a3c3ba8b16851f0a3c557850b175e0c0c2358bb2860710044128ad30a162ebc1478aaf048210045da83ad167e103c19a8741084645bc9d38ae3289e2eaa147c40109fa10045da84e1174218f4208828f15a60cd43a093a717560c0c5d685110806167c5d382fb15c50c0e2008bb509c22e841478bb30e822b4c35d90c120a60c0c13e8b3f15c60e4c826838e851f0d741478bac86bb100c1ae8ba6851f10041e184451a221c6c523828e89c310041e18a4709c22eb42858baf0a1e2ecc222871b051e3442287c50f09c22eb42858baf0e761fd42008bb5148e20945698a430d762a445d5830317022b8c2cf891a8a1f13845d6850b175e10045da87df0fa62cfc82981788a1710041fe44e18802138427ec3fd175d13862018ba708022ed43ed841105f62b8c9349021136626fc48d8b811e9618448b084e0880710045da87db0e6a07541e188f707c60f845d98ae3103a11143c7844e880351442018baf2a762cfc5d08401155e103428544019742100c5d7953b167e13f45d687e30cc60d2440d8401084e174c9808241130e19545d391a902f22e042a18ae30f5e1cdc4a7450b88062ebca9d8b3f03aa04bc1b98ae324d223c48388f71086a05e21b9c81f06e513f62018baf0fde2f02270c35d1765100e7b8874f02f2100c5b18b3f081a2abc1fc89ca880705e43d7834910363dbca2890d516c61f443f78ba1167e2eb4331872f0d561384348927304fa2e044a186550c922b8c5578ba707c200fa1fecbb50e9e142c40343f982f2109c93e84ff0876100ca2c84fd175a2e045d086110b522e9a0ddc17922821d3c4e54087810e06ea1e4c3c90bf90e5655590ea8683191c3298be10ca22e4c05b81790c5611146018341176a1ecc30990bb10d226c44ca95528683194c05b8179155a02dc3298179088a300c1a087b507f90d0605b8179076e19443298b93016e05e43238be1048211146018b2907c60d3431986a3072a2fbc35c8bf70fc6144c1a0439584820d34492834187f22bda05bc3410ca641fc3fd846b016d0d060c186530b9e0d04287865307860e543fd89910ae61b1a1cac54b0ff60f0c297856110a226443638b2715ea2fd43fc839517da1a9c559439587560cd43a0841f0f961c64496811f01760c6c18a8705072914be1e187fb10a226443638b2715ea4fcc5f694d915650d0628783410ff61944323865310362e4c6018be116520d241f189910a5e2fdc9f98bef0cc2152457b82c10bee09744ca945707a22acc2f587fd228915261ff8531815a2622297c7fb1322300c3ea851315ee0ffc9ff45138e6e198c258881b0e2e0b04647863b24e2269c2f589948a1f1fec32985f313210d0632983c30f521ebc1a084e7074a2c9a1a0c7ab0f5e194c2878341204e2c7a1a0c81d0f560f0c1a08f6d0da1143e3d7818307862c5c5da83a5139105fe0ea88ab02fd140e1fb928886e71094227413f882e04fc310837323a913de20d8ba3250113963f587c10a960712147c28f1eca0eac29c44e192d626844b788eb12ce1ebc21a947b1319136e446893289b3062c9cd44cd8e6621aa261cfcb031e547c166878488db0ab4a45444f88da10f61528501207110d63ec91a4886705dc3d9834907c620c419589a70dd25512203c54928150fb65ea851087b7039486f4005800a183a012c00500490f560028c4a876300143a943a1800a1f1a184c00506110e6600284c2836f00140db42eb800a0baa1c1c0050a250dde002925086e700144cb4093800a024a1acc00518150d4e0028a50868300141a9433d800a2ef2194c0050be10a560028294864f00144ee405b800a016a192c005080d0c66002893886230014a8042ff800a273a17ec0051fdd0bee002952a85eb0014a8e42ef800a462a172c0051ef90a96002945c84c30014188425f800a15e212dc0050a05042e002810a84a700141b94247800a0e0a11bc0050eb908be00285b683eb001492741f1800a136a0edc005133907660028f9483a700142d741c7800a1c220e2c0050f490706002854b10461f045878161036d06fe2278482837714bc7b441af82221b4a0d6c00501c60dda05cc00523ed025e05c809703ea07a40fe8dce812f02e404b8e6b03e2377a05cc1ad035e02e473441af83ba079c6e941ad812e3a9a0c0c4ab0a61059611b89a8802b189400a4147869a49e209fc3ed0301043e3a3860681871d1c301409da5561a5204ac15b0f4d021e36f86dc80a31ecc527403f881a06ea00ac3590f5900363098ac4800b1bbc37f800508ba005404e800d007e01ac02880c3007f0274002845d0dfe1bbc00a803f001a05b4028c5e50b0e10d201fc09500a2051c01f809d0f32076c0068015000a1174334866b0cda021c62d81a30926202c0028d73190632f46b0815926c902563cc809d03b60054673843c80a30274006800508ba4afa01fc03f00a2051c006816d0dee1bbc1a0876680a302740a38d77002a271201fc00d013a001422e8087036a051c04e8d6d000a31fc2b680951aee1174043879903b6005437b86690cde4fd417787ff16662eea006c0150cd6) (q (ReplayFast.packedGroup 6 0x476205811d04ff09fc56f82f4864f28cc002865509ad04762058877103e013c024806d04fe2b7c3a58c3321a650c40e387890fe21f9c31582bd058e1b3c81d8327152a2a3c5138a3914ae2a6408e86ab103611f478d8dfb09de13ea193c40b18661f9c13f804f009250c419383851446215c5124385881609fc3a5881f15be071c1638c330fce1f445b1887702f20e241c283e510ae27b21c4c85715150e163d4840b10ae284c4f6840d069a2754289830914b90c9e51a8857146d0b96027804d00920b92185c51b14650c26120818b11fd0626024804b048210640c4822485cb378c76384f31d910b5602680492ad90a3ea9d873d10ee01240368335084a43c212dc0251fc1043e2a988210fd62a1205fd1431fae0abc3fa874529ae043c7fd816300f602fc0878ffb02c6450c3fa874529ae3f5c157853500f5043e8a1854b021e47ea05fc0bf0a35043e2d585571fae1fd43a294d7021e146414984be821f27d42ab879b22863f5c3fa874529ae0a3c3af876304b6172c08784be84b70c2c12d428f8f36450c7eb8745296a12dc39185230616071a142c111111d09d6247911484971eeca2d41f58c36193426c418f815a18942398c96831b44bc056921b25661b54290413f82ee150c1a6840d07ee20ac20440878f7615043ef8347010d02660fa85b5228d00162d280051546274455f809903760e4c3d98f71158204fc5508af30fbe454c54e83e5206611dc67f90210c220a1455d89bf10420a3c1d08aa5087228ba09fc099014b0eb41c94099814a026409f8ab724ce4eca09fc625014a2b0455f8005154619843d89153153a0b041f2813f15420d34228903300e205e429e87c10cee0edc54f413f814a026438e89d127663d941d583af0a7102965b18099027e18940528a9f02521f0c04c873d13a2327c7e582e527ee063c0c98459059e31f2052c00515462a841a680990e7a20f43a7855f157e27441f187b5014a092c0c685e70c360b949fb82bd0986188c54e861512a6262c13a8ab71f26216a13aca492215092e3da800515460f8c4e886db0e2e1c4c1e58a9d156e23c431288df11ad063604c813f866a109409f90d4814b001455183e3103e102c19a8fdf089e2a7438b80a5027f23343bd40a5800a2a8c40f844f153a0b045e087ef1572198c3f88ab11036186c64f8aa50e6e12244b388ef12fa25d42578ac281332afc55d8cff1ee21ca2028c0a50131001688c89d1000a0fd40288f59027e2aec2c3818d034e046c316844c831b44640c889d1031a00141fa80511eb204fc55d8587253a00b457287a30f2e1e4493a819515762afc08d885310ae2b0427b8aab21ee40c42e1413f800a27441fa871f082a04fa002c24b000a2a8488c819500a20fbc13a8445157e0b5455d8587253a0c2467f90290c66192c7a290f48613111455f84f719fd0b561258a9f2232065455a8819032205c4028882313a2297c9338ab705aa18941848ab10cb6150c01b85c112920e2455243098ff6208c2728aab14090b5631581c1164909d61f78a9d000a2a841258a9f223206440c6805113a209d43b78309156e0c9c16a83f0864f1f2c01684710f3d0c2655f83e7068e2494351871d125909d655d83090e51001688c819100a227441f780390dea0b547998005276654ec394424b80a2007455d911704960edc89993b28497014400e8abb222e0fcc1aa8129070a0ecc88c8191031a27441db83b5064e09d412583f18dae4eca193d1170f8609ac4ff802d08e2456c2f1832727650c2622283f080a306ec1c9850306120fbc0288a5f1575140e1c98ac10a062aec22285a88a070e4c2818abf07de3fc40ca8ab502e206ec41185af14362a74610862b0b82549a2d7ca1b153a0f9c8ab8a9e80a316a45608abf072606ec20d946114b245f481491ad0e923ebc54f862b157206545528aa1068e198c3f18051156916a64298abe8b0f2afc20d8cfe8b07041489b44558d020de41ea825f08a9091e07e8149278a091a2bccc49023115ce24e8c188acf0dfc154452da49a14b217bc08105ed15260ad84ad18310bc62868328833f0bcc1788c95033d091e2d58246801703340058c5084f3055c13c45298a5253c408c4217a3ea4f8a047c08f0a123e7c342910d042e0614924848c8a5f1414886450f8e1603f4a37839f072e160c2d581c48a170aec4f744fd865a3f9a270c625066e2732235c8d910610c8e0ca8322871b03ec1c681308807079457e4401825e10d21fec1290bb90fde3f285fa83eb07d483a439382f2060c0dd437383b248d4343414d83ea05321aec1bb0613060c181c44502f10a3e299871d09764a4c2e083092aba190c7e741bb83762ed41478b5f06062ecc1fb8445223e05e43c8885520122eba181c28f16be0b441818039167d0c0e1ae8303162e0a3c5af83ef202e0dcc1f3915315c50dce0dd8bb5155e2e9c31b828f16be105c20988531dda2ebc856865c86bb0a3c7778b5e83770a3c5af8f7105a20fbc36b81bb175d0c0e147915716bd0a3e1818baf07fa0d7459f8f7102f21f641b98aaf081a0d341818baf072651447b790d517421fbc315812f175a1aac1478649174e05dc2a183f9970623941c8428f97422abc1ae8b3f051e2c5c5c0865924e6259c47790c322aa2eca1c9cf7102f20c0c1478b170f862b8c8cd89ca86e70c0c5d78f7107f2) (ReplayFast.packedGroup 6 0x245c46481b385060502086c06100be199433180e1021a3cb427585951a4a120c48b88c9033605061ce8cf6821b018402f814f0cce199433180290042050406384ed073a0e7c67b8281119624642408d250a1604320cdc6670cc60a020bec0e113ed05d635d863282e7440c7cf86be822b21ec9a241138ad6481a042c0850226045438e84b705f90456042811303662ca46018b7720b6412457b82c10b2d044e04281b3176a02140be8113022a19c45958c030e2620c41ef81730a622bda0b9d161165104566019553135a269c4a288df172652b4594817104ba066c2928b7682272ed4042817d0a8219c459585e72a4e044c11382bf162a28f45548a3b173a05dc0ba81730e262d7427e8ae107ce458412e83f708de26bc4d689a708c2117c46888df128a17d437482e71f7a556404f82a710fa21c4430811504b10afe1138bb5010a05f408981710bce549c60187131332454c88c9048844f02140d9c62929fe29ca0bec6110c2629cca7f8c02822702145da811302fa06cc539417d9652179ca93917b10d226c43388b2b18061c4c418916107c62ddc27e8af6822702145da82e30bce549c32e8e8b0c52044c1ef8acd248a089c19e41138bce549c8bd88691362278c601408586ba2ca420c8bb505de2dec042915316fe184c386854110322b64566916107ee0cac4d686a30d4a12c45b78b5d2426450c59c803716cd02165bf861316f61c345158a290a8219c459586611032454c56c8acd04ba45841fb846f135a269c35186ad0d4a117c46f8b7d16de1fa43a392130d3a2ce43e6803706de2d9c089848f16ba18d420f8085057e05f2177c4fd18061c4c1778b29176a44640b883d708522b821ebc1710c261c4c1f3916107ee0cac4d786a30962429c5cd83d71732484c59e8347138110a6258832b07ce2bda177cc03103219c45da8b2b0a822ca4aa882ef0c2645844d689af214e10a41fb86a317ee2d448a1803717a510a61eb91b116a90bbe41182ef15ed106620c8b28883f206425884cc8833454c5da835d18062bdc30984188837184c21944198692270220ac863265510261a483e30cf11016318957c87ef10c48b0414d829a451c3859224810f18dc04343f38c6e00121f8c6c107661bf2146c73b0d7a0a348b140bf891e02fa0c6c1d929e9006600c818c878f00642d143b980321382191c01906450ed600c84788767006461543a180321f221c2c0190bb10dc600c842a823f006408f4165803205921a1c019143d0cee00c8702866f00641dc400180320002193c0190a710c6600c89cc813b006404e430b80321b2a053c019014d0c2600c89d685eb00649e342b980320ae2172c01911490b5e00c831885ab006451f42cb80320b5a15ec0192a810a3e00c8a3084ff0064517422780321e72112c0190685082e00c8a188313006450a41478032284203dc0192391005600c801480e70064503406d80320cda035c019097d01a600c8a02809f00644ff404d803227ea016c0190059012e00c807a809300644f5401f83c6377200cc04d003e01cc41e804b14a6296c317804f141a00645108189000a196c0978413082e396a00cc04f141a007c5298073009a296c317854300320b941478a690cc61f742228a79107a205c024804b02f6103c1a680050a220f1c12089b9136e05c4a76906d11de089c0dd87b1071e195c532818f13cd013e1d682e4809b0b94036806900e6007c529804f000a18f400c82e5051e29a425d806b032a28842088511136e23bc0b88445059601340248147057a1d34538406980e6007c529804f000a18f400c84bb00d605c41728445051e06545108411059601a413f853a80d701cc00f8a53009e001431e801905ca0a3c534844514f24eb40dd853f0f6601ac5069171068e0edc500406b85ca111453c87b3003e294c29f8073009e001431e8019051e29a439a86630fba10a41d38a2121fe2802027c4230611007e112801f00e620f4412804f107e1582027c04f0096007c2df807310a22aac412883d0d8606ec52d8d1d0a8201ac002820b05aa26dc7e68f39067612bc30b8a3285ab01cc41e8019104a15841478a690e6a3da4036c3ad141901ae00f82410846520a00fc06d00d616941208073107a007c2b0884f05aa495c30081a304660dc216ac8e90cb908962d28a7880d701ac036c073107a01b2035c06b02e218ac039883d003216942b0828f044a06540c58a21000a454c20882cb94f229a44f382cb0a210896039883d003214cc035929105a901ae039883d044a01ac83f856080d701cc41e806b009e012c2f2886d208e1582112d257044a01cc222883d0cba23a436142258092012c112840b083e19442d2864700e60b944278d1d141a1f7c52d8a3300e63d742a081ba85cb1694039883d0ac10aae312913c851f01a4027803b051e1d1429d428f809e01348b9427f858e0cbc3a09080836753fc0d9928880e701cc53e828f20fe3dc42028a6c823b3d6c32f90d880e70e4c7b88a7c80330064442806d8b4a1b0a00cc885009e0124155830b064e28cc3a486490c9e01b413f806b03aa01a400c8073023a012c5108a5314b628340bb812f084a38da155c885023a21dc027804900da10947b88f6f05ca2b7c3678789207629b415582f5070a2a3a1c4c24100090e163468df709e63c3a17acf070eaa3c2a13fc41b04fd))))) (q (q (q (ReplayFast.packedGroup 6 0x8442ca8d3518a613e424340cf80f234b40b18007183a4a9c2d983a30212041c9054079819e01e40a5814502c2001c385804b202203ac0e4414b806200bc6398c2f02ba03ac0254145828a34ec256810d1a120a9c0ea8079019e331c06c815b1a4a114c0a5813b0096039462980410a91052e02993d718a6010460c4145819e331c0868d09000e30740a2814b19ee054c692815902b60a8c670816104921e2c34b835906ed056e02381d501b2001c02986650cc63ffc43288b5121e120c2ca833913e631ca0acc02f02af1354617415388a6141c269815282970a7c0a5414583aa043468480cf198e03640038053183a018c24f8d2508a6141c2698153028a33da0a9d3510d32093c22b81c680f3043468480cf198e01e414d81530297075406c8053028b199c3318281118e08ea03cc29b00f201dc0678cc7021a342400386670cca40440a2814b0e1632ac01080f50b2a31cc018830b13f234ec67b84ad008a055c5408c5302ab020c42e40cf821a342400380530cce19940af8a2d00b203bc14d8cab02aa46ec89b870b0b2a008407a8c7300620c2c4fc8d3b19ee12b4022815718a6033c0418fc482af199c34284851a490556003805919560a6c0868d09015f199c3318207040a347c62980cf015e2224462828102a70ab467b414f80a62282078c0f10685050e33386650292052c07a81d510ba2b42086c2b706660f72074c1d51f46157c606400780a60e7467b81610736347c0868d21000e0a6c14f8d0900f603b407180e9198e314c61781e514d5001e0a18c73006205841ce8cf7008a001c696838700a6199c33286630506232c46088c91232053c15981531a12055469484a9247221bc61780c901b603444f78cc718a6349410291d509da12020aac0f107b9054e0a782b3070e199c331839d19ee0a0c46088af028631cc018839b1a3e01140038d2d00a650fc6948a2d07ba331c07580e5185e314c0f28a6e829f0e1c3338663073a33dc14188c3117604346908161000e34b43308ce113d2053c25484ad1a5234ec0a38d0909aa0b7461740099176418433084d5001230ba0a7c3870cce198c1ce8cf7050619840a188cb12ee23246398031021a34840b08045000e34b4029886f01920c2c69d87ff0d65050e0868d21073e0e5c1ce8cf7070e307433386630cc203f412f8fa3246a0d9c670829d23c904361ce8cf7000e34b41c386670cca198c33084a5029e31cc07e810d053a338491a855f0286119a0a7c0071a5a12941ce8cf7070e199c331805b0287242c46482868283129402d410d870e199c331839d19ee0a0c4618905118201140038d2d00a619943308035094a219423385691a6206e40e18cc701a630ba02dc6650cc215b423340078282016c0038c1d053a0a840868ce11a761fe42d585b3072e0bfc14a410d854202e69dd8d3a80b7016c00381630bbd016e05c83870cce198c1ce8cf70506232c48c805b0cca16542d881430b6634d469293b5090e34a427684f918a647541ed81c881730e1c3338663073a33dc14188cb1232307433280b90b2a16c40a185b31a6a34949da84871a5213b427c832918a502e61c386670cc60e7467b828311860114003805b18e600c40b1866511a632ac07c885f010602046298c2f0bc20ebc06f40b18b6634940238053013212849e94007983a043405c8cc70abe016c6398163070e199c33186611a420e740038cf7029e0a0c4618893120a50bc33f80f509d63492003c1d50172331c2af805b18e6058c1c386670cca198c330839d19ee053c14188c3118a224c4828889270a50bc2338cab000e017410880b118a5053e02986650cc20a6c031829f08ce3424482830911624e3c69440b98abe307405c890d029d02e62af805b18e6307444d81531956234c2d581551a4215fc05c4155820a07fc2758d2511a61654332866300be126c2c9415380a647ca0a7c05f1a4204362bf85750171026633286630b2a16cc69284a10905018614f82a11a120ae469d405f8cca1984234405b983a143c1cb839f0286016c1d383fc80a73074333866300be014c663815702b6054c6398d2d192201841c38397073a0e7c02d8cf711720552030c053198e054c648815718e603f40ad8d2d00c2053c60e86650cc6198419c8247254e16542af85811a4a4f046904053821a014c02c8c9102a20684639405983fe160a02ac4f90a59014e655805918e6054464881591a5a04340a78c1d00a61f0c04c823f078d014e655805918e6056469680f900aa014c02f86670cca06cc4b888c110ba020c629817d033633da0d9c10d278634ec030805f0cc6198435986b10ff606cc64d4059821a016402a80530cce19940da8c2f01020bf464880fb05c50bf6120870a83670adc97241558cce19840d9410d80b2017c3338663070e0434696815902aa31cc64881a1073a32ac67b82831186418417e41b386ce0dfc0d942fd836a4ee4617410d821a32440a88c7300b2015402986670cca06840da8cab185e03ec177c08105c7217443c809e857f0204131c1b5185d09660418227834232aa0d9c26319c104361c3805900be199c331810d03aa07fc1028cab18a6020c1ce8cf705062234058410d870e0154029805f0cce1994331810d18a6089c07a81051956020c42f88c30365089e1c3806100be199c33286631e5a13ac2ca8d250906) (ReplayFast.packedGroup 6 0x331c486889b000632440208c7301ee15b4a174041806a240c486800f198e0104655800f198e24144588053035230bc069823c808322740018c910086014c3338665045a075c07d8a1d0b2a1674098885d1a6a34941c380830102314c617851723aa088c68f838d19ee0c147bd8d091a7603641538064801f240c01a800f008234b42b6800b18e50106022890710fa243448180350006324402180530cce19940208d29008e032407680e101ce01946848c53185e0184151937700fe33dc67082d910ba159c07b8c72808f0104694816d008a003c2af8903121e00d40018c910cca198c0238d2527de086c2408d350b2a13b40038c670cbd011e48680031922010c02989ef0536019406e82251a1101060b6890b008a003c2af89570cc61984077804b0bca0a6c3fd86b30081011625184a71a5201061d98d3a801f243444d80031922003c9038c72801f240c01a800b8006324402186670cca06d40d08c2f1956020407d885c800f000c64880430cce1994101820d1956314c07d81548007014c3328661000e000c690800f18e603f419c8595008234949538d2d094a002c2dd84668017003c63980fd000e010469292a71a5a002c0018d210ad206e469840418016001c0078c730e16081462983390b2a07540228d3500b232ac0018d210cca126c02a80cb04c5003e003800b00b232ac0018d21006a199c33280f9008e081462980410106217448181411a5a017c2af8bf3000634843328035000e002c02c8cab01f2011c1028c530082199c041885d12060504696800f1232198c2ca85b304363492023c0070016016465580f9000634840298663237616540238911043634942d98d2d0ada48a40a04047800e002c02c8cab01f2000c69080350cce199448281411a5a16cc02f8d250ade011c698885f010206f461740458016057c0018d21000e198c10485b90e1646ec3e28d2518e61654696849f037e4db402d400b808a001c0468cab042a34d40058c73067202642ca80791a49002e022808d1956085469a821118a6000c690800b1a5a1294663805300b624144588c50811b000c690800b1a5a1294663808d18e615b402d921d270902360018d21001634b4252800700a6198c19c8595011a0266663809901b2036c68480f11a51026600383390b2a000c690800b1a5a12940228cc7183a03a43e18375045d02364508d251276243c0df400b808a331c0018d21006a001c0298163011a31e4655800b1a6a087c6298041019a020c0a1400b82c6001c0468c791956331c19c8c73029203d402281d50006348402980991a4a209c276800b018a314a04cc0530cc215e42af85de811b000c69086650cc619842ca85b31a4a126c0df8911120a119203cc0031a42126c33181bf1202011466382110426314c68f84f9063901166638007008a34b49aa87c5195634d40ee8004808b001c3858c730006348402984a50ada016c482890d127a226c2e693850b2a3f6c6554003800e000c38580791a52043468486630cc201140af91bb226e041c046895b013234ec15384ab0eb21ac204ccc1d013102360018007008a44dc08391bb02be1c2c60e808d1a7602662ab802504b6171c12987f5277d02364a08003000e01148dd85950e1631cc018810d1a1201e469480dd00a60a9c0588d2d0ffe1742022c10d1a12014c6638721000601e469480070cca245402291470f8a16542d98d35276a3492022c915000e000c03c8d290cca198c69684a9008a349424185952505011603c8d291a5a12a44938045000e000c385810d1a1202342ca910d09da2692046cd2d18e632ac9ab8d3109ba0722022c00721ee000e0868d0900f234a406e800700a607540018059042208546638c531a6a534453b400383aa043468480791a5203740298cab000634d4104821f198e2be46294003995601e469480031a5a12a40ea8045040a314c27a8570808b32ac0228d2500f234a40018d2d0c5612a40ea810d1a1203740038053198e023410e8c5304f213d40418c7301660ce4444859513a5023669484a903aa342406e8053047622cc49f88a10b2a35bc886404580f234a40018d2d0952014c332943d0b32243c49d88a08007001c60e8163008a32ac00180ce808b075403c8d29000e19949b98105193a084469a92a70b2a314c69293b524960f12001c0310132331c0b181d5021a342403c8d2901ba014c07c80450006020c0408c53185e037c14d8c191f3212742af87271a49011607c8099198e00c40b181d5021a342403c8d2901ba001c02986670cca02bc62993451f3222bc2af885d008e01146928cf7104e1c9c05e808c815f01e4694805304f2100c69a82211a3d02660ea80791a52001c33386650cc601641038209040a32ac68f8d3518a60ba402080831a4a29dc953888701ea03f442f803118e501e60868d09000e01e46638a2d00b20a6c65580af00b21c2c26a84d103a101e603c8d2d000e08c404c93550e1613540e4409980f234b40b18007183a0264067cc730b02091a04cc1d5019e3494023810d1a12036403c8d2d02c6001c0298031046a22bc48788c10212157c9c18d35013231e40a18cab09aa0204617409982c6199433185950132120c2438d3b00c613e40cd8c5319ee0abc526410980a6075411a88b1112622bc4878163000e19943318f99270a03d4655814926e6)) (q (ReplayFast.packedGroup 6 0x523484a87c3000234b40078d210b0205a46948007198e036c60e88b1116a41844938a830302338469d837907aa074c4014063800e331c6178d2901b6003c69080031922014c9c788b1116a4184449892701422a0c08b818105b233841b3827b1a75011602c8007198e003c69080031922307402281e10626347a022cd29000e331c01a800f1a4201640008d2d035231cc0018c9101ee036c02993451f3222bc45a855f113a249c9788595008a3494030d10d09da537c05c4059806a001c6638d290006324462981df00c231cc07b806300fe30bc0018c9101ee001c6638c5303be34a406d800f1a4200046968053183a4d147cc88af1162157c487889d11264bc408b859506ce016469280650bb9016624e805880cb44347e792a31e6e47849f485150932137c4bd82ea80c3001c66380031922077c6948053035230bc08a93e2806b001c6638003192232ac69480db000234b40078d21006a18449d8859514fe0732022cd29000e331c02980db000234b40018c91008615cc14d8894806b001c6638d29001e34840008d2d1a6215ec0308c88800f34a40018c910086199c3328035195603ec0038c2f005e035c1774007800e06d46394007800234b40de8d310006324401a8cab01f6014c01880450abe0464448889b12aa01542ca80070bd234d2003c1bd05ea001c9188f71107101560018c910086014c33380fb0062199420a808318a60464448890f00fa198c627934f03aa34d4a9e93d5008f13b42438d24808b003c69080011a5a06f469882f5006a05b433184df17e617941bd87bd0186383a01ac055000234b401a855f000632440d08c7301ee05b4694804300a6199c33180d7042e0464629889101c22304025829b050247ac67b84ab170e34ea01ac0011a5a00d42ca8bf2806b000c648800f1a42068463980f7006234a402186670cca00d44c9889f10be069c0228d2525461c8c0d18c2f295201fc5cf8c52808b19943318134806b00d40078d210006324460e8d3503f207ec6298d1f173e0c343a6892908a64da201ac0011a5a34a4332866317e6068c2d68c2f1a4a035c24e81990906314c4878b9f12424e92000c00319220004663803501ee03ec1138c72806b0004663804700ca34a425480031922010c3338665008a01e4655803518a6053c49d885d00fe015201acd290002331c023804500f232ac01a8c7300a6068c5cf8c2f09da02340d38d30811b035c254856b0a5101e60018c9103da110c68f403580ca003c69080031922014c0d08cab03d6314c005893b006a1742032c031005e098c6394045808e000466380031922011462981eb1956069c6988053034231cc2b5821700ab068c61740478002331c694804718e6000c648805501f6089a02acd290002331c0238c7300aa314c022806503420afc6554045800632442cd80451a6901960018c910086199c3328577113e019442f40559a520004663804718e601540318065805e098a031c0d1001e34840018c910086014c333866510be017c44f84ed09e604cc692859522190156023825918e5011e0078d2100063244021803101ee015469a80470b2a16740228d2518a6443406884ed00be01fc0418c2f034632aa02fc6670cca1dfa023c003192212a402340558006324407b84a9001e34842cd89930dc2228c49393d918a600d63ff92371a75000669484a90006324406d800118e600d469a859b03c6015201ac031001e348402f8c2f006a018c2b584dd1a61018e00193a1192101560018c91008f264c02a88a6806b000c64881d503be011c629891923aa00d428b8d2480bf000c648803100be018c0ef8c53008a0152031c003192203dc018804300a6199c3328235115e227442e899300fe0114629405f80a622dc023823480ab014c10040019a5212a40018c910002075c0ef81e11956314c68f83071a1206a4617802f0dce011a022c00f1a42000c64885950b3a4d246924001800234a201ac6650cc61674241400181b612a401a80010376060c0bc8095001e34840018c91183a16542ce8d2508a64a8c79b91e127224f7c34183728003001411885c9001e34840018c910abe161460685950b3a00046928655221900d606d84a90006324469a859b0129003e3328661001e00d469684a508c900d600786650cc21194022805f1a5200d4020c0030082324201ac05518e6017c69480350006324402180530cc205bc1da8c551a121fec40780d91a761d5c25386b480c3000c64880db0b2a4ec202fc6650cc2003c251846480ab003c332866100aa34ec253846480b71d5c35840558cc21994007846500c6128c24d8d291a4a00ac022c045198d00ae0018c91005601060eb81df03c632ac62994331a6900ae0158c0918a500ae17286670cc603ac617802b19ee136c140402b81d630bc0018c9100a61a640158537242d00ae34c9435092e00ac2ca9351070e222c09b400f806a000c6488903120a41a4458800f198e010402e84a3094e126c6948d3b1a4a015463982e501ca03ac6298c2f03be24ca02ac0031922010c333866501ee27cc42e81d503be01f43428c528083003c66380411a5a015401a890d001e331c02389051162000c48e8c9080b3199433184f30901015606c80db1a120ed4694404780063244021805303be07846298d1f060e342406c8065053e0c3c67b4041801e) (q (ReplayFast.packedGroup 6 0x32612e895911be189a05fc6611372263c31c40538ff6014a028c739017d013634f8a6305261232013c18701820142010c0270042042c026401987fe0062063c05302f1030e0298303135502fe16084b1102e49a43c19021136e17e205ec41102ee133a05cc41d22dd02ce7b1918680a70e4c00e8052815f11f424b8e5480a716941c989ab10ae2c9c3d7805301662dd440d834928a210947b78b6317a22d0c814879717ea198c0578b912032259c4c6854317be186c03c40af8b4a26ac5b18c6110ae51445a18bd121aa02cc5ba881b164e1ebc27f8649023602bc5ef40b38b4a266c4d540538b4a26ac4cd85a510ae2fb48a988570b4a2c9c5ba83490d5a2c644928af4805718c43f28815027e20a405740298e5602b41ff81cf03a2090c225824500563254274804b04da09bc0148053025500a6014812108e902c6077804a815f0d342068543245e10142a19108814316944c8409f8d462aca04ec40d0801026657b8179159e114456a40978df212ca04ac52b1f7d024e03f8007800e3faa048cfc905a2522a047c2d30126098418d408da53a09da03bc07708d9020e16382f90de2067a020c22b0081020620783ec80ff11cc3918feb245613a203cc079138d01b6154806c80fb4314001407989760dc42ed90e280db124435040658cc21ed41a4881b0a7e25cc2044063903611ea030c7cb0729017e25b83b080a702b4029405d907a1b1a02dc7af06d5016605f927e80af20641e9405581220c52029c6250631011e410809c808b208c0db40438bb6012a020c097000900d61078b4a80672d3c1dd8b508063041c954402f93de1e02015c0ad00da0bca009c0ad0771003e942867880172bdc4298af4801305bc19b85e2800f14d402540038e461f2c239929b219e12dc31285c509d2401407586cf0096176ca85400180020024639800b1a5a00bc0098041198e003c698856b000630bc0d180551955000e0058d2d001231cc0078d310ad600040098041198e03bc015802f0006324407b80070086014c33386650cc6044c20a889100fa01fc4878c530d0a011c063400f8002003c2688d2080570754009c0031922002463980f7001634b40178577113e000c648800918e6224c0058d2d001e348400081130061002e00480010016004c00787791a41002e019802b18a6002c6928013185e003c6908001000632440298c1d173e0ca42688cab041a34c417b8d34806700040158c5301ca002c69280031922002463986670cca198c276850d1a6a1684243891712322324453899317fe07ec6638d1f02da0c3c025931d19ed00ae0018c91000e002463980f7002630bc02186650cce01fc43082b08017004c61780031922002463980f7000e00040078d210086199c3328453272634d400584910b2a00ac629807f03f24142015c033001e34842298013185e00049c98d35001612442ca8003192200ac0ea81ef07b632aa019c013185e00040078d2108a64e4c69a800b183a034c06a80cb198e342462984c9190e0c0411b402b801231cc0018c9100a6264c43f889f11f6418466393b9173e32aa005c0031922002463980f7000e000402184ed0a12314c065807f03f2017a004c00f1a4200040ab80090002002c1da8d08801700ac02e800f1a42002400380010006324419080331a7612846928453272634d401a887920c2002c45888fb198d00d6000800f1a42027c9f1808118a6023c655403380560174000800319220b940778cc7008200cc457891c8067000417280e518a603bc663804120d224ca015c0330012001c0078d210002000c648804300a619943318035121e011468480d510de255c02b8d3b05ca03bc663802b1a4a016424140578066198c330805a808b00241da8000806b00cc0048007001e34840018c910086014c331866112e2219406980d5198e342415c857d1a761fec3594033801e3484004858102d2000414d83091a120a9c1518d3b19c21a0434440098002003c6908d2d002630bc004803189a234c2009c001001e135469040098c2200c4000809b001233841598167246a03fc00981ce8013000400482a301e23422004c02f00a6002469d84ad006625049e84033800e000c648804300a63ffc54b80c906863422004c00f1a420004029816707660b940a38cc7019234240208235001222c2018c02f0002000c6488053006230bc0198cc70082034c5804033806230bc113802f000e00040018c9100863074333866501f6020442f889f0aee07540f781eb1a6a0bc462940318abe00bc0018c91035232ac01881b5198d00be2ca802e80634ec402e851e805f00040078d21000632442cd859d1a6a14bc6924007801e34840ac8001801e34840018c9100a6307433186611a5200046968007198e036c01a8031006600bc02b8a6718e6338461781690b0206a465581d7008a4ec49a285951166178448987fb19fa34ec404845506a501163f487f50bc100d66948007198e036c0008d2d001e34840018c9100a6199403180351a6a011463980f71f3208d42af88af116a243c44e892709e24bc4692859500c101166948007198e00d469a8045185e003c69080011a5a000c6488c0100b3165453f403580b200d410c800500c7016401a8007198e000c64881e11a3e0c1c68480011a5a003c69081e31a6a15740228c2f00a6018c639858101fe) (ReplayFast.packedGroup 6 0x3d6c00240198062034c1c3801917b602c47e581d51fb62f340978619193e49745b8840d171a00645e68f6f084a1fbc0578bf08063048c5ed80a7012600c2053c0051dde00c67b8817d17fa02c40188019179a0014069812f17b6044c0b08171076e2c8c1f186ec806301b40dd8031014e2f6a018cbdb06be02fc0588fbb02fa2ff400c80d3081e2f3409f80310dd62bc205fc24117b60ffc0c58b8480332f6c00c90f90161006603681bb24ba006203fd56f0e7200c200cc0d3024e1fac30c87c121b2190c00181db068a03cc0898815002a006403f8bfd000a2e345918af117d211fc3ef80bf22d9049e0798122802b18642a988210f8644f400a81d28247282408940f38162186c9fb40eb875a2822072c1130e26000c5f440d39696044c5b18b5a816301b40dd40a787f6186c094905c814b05dc20d83e306921b6c36c83d120565212043c7df1e9901b62af83931ee22ff40438b7100da044c3d98c1316460f8c1a480a1169611dc20787df15e23d340528441010e2dc403681130f6611dc57883ff2a0902962a08bdb07fe021c5b8811307c601b430f8eea8143157c052408b876e0e4a043c06d0786022c5fe8eef000a05bc0498bdb010e455c591409387de067a045c55f02bd01b6036855f00eb3dc41c9406d8abe0e4c1db8075084600141c58113105e2c8c308861317b6082c5b88bfd00ea102c3d9881524d240844df808b00da2f34a9a8b8d22da107401a408b8c22044c3098bdb04162dc45fe877d0a7e024a03ac1130c262f6c25d88210c22157c1c987b3102a01d45b8882f19be2ff40458af101422f343ee853f076e2c8c034806d17d200141c487bf031618143ca818d009202ac0e540a18226184c5ed84bb0c2201d45b8855f0726337c0458af105822ff441795372a6a0dec1db80b1123e05c40538b2301420f3c5f887df019600d4a018be8814f157c1c980a719be2ff2053c1130c262f6c308855f07261f6c39a80a18316001420881710226022c578897f204226fc12a809392362f34a9a8b8c811712ec88e83ff0ec2012203ac19502c901b63ee834912d101a612e8064800f1f742ff4003800e000c31280439e8a09a40538cfa8007433c00180691e8a0ad4003847300da01d437d86250b163ff402180ab09c64acc045407580060662036c00301a601a423987230d5201b2001c00700d23d1486782b508e61c8c25b86250006063c7f584e919f61d1460b879b03e1001e03a84b71e8a433c15a8625024a001a036c0a10fde1d0c036407580ea04847a282690359022e07280f280ff25941f183e5159501d67a290cf056a01a415484730c4a049403f804b0156138c0a380e502d101a63128f4504d6433c15a84730e46024c67d858b0f36154402780691fd613a4075808b0086012c7fe8f8500e9024e7a2826b219e0ad4091812700d2024a069cf45219e0ad4069882303660d5432084e50d9d06ce06988230a96433c7a287cb21d60b542ea8ffd1982460a069c54b01a506b6034818f8c4a063c03f40d38f961c8c7a290cf08e6189487582b50b2217542eb8ffd0252012c3fa80ab09d2350425e84b905ae034a059c81b0a8602ca02ec05d0209067e105819506960b2a0cdc3e715e10666312807e816300142088413033205bc19a83ad166e1d040584199907a00cc0c9c1792aa204da0b7c83d006a55440b740b18a4e0fbc1d6929d01624a820c3c3830359060e7b8817883031e543c48f910b1d05f65bb816f88c603fa0b6c0ff020a103c085413b827608a2077c3350141017602e8178812f025c077816d13f20ed42218049224e05bc05083f11fe505bea04908f190d025e04b816d08961db40b780a1077a0914025416f82de110c61987e7224d05be04b844b0eda51440b783ad014105be122816f28a2025c225876d02fa0ef4050417d870a326a0b7d451012e112c0b740978576091404b416f8eda05020b4c7071a85059e3f2898282b30b040ac4143828605e20b1c1892245058630d877282bf42f41c9415d867e4152067c661019d056e354910d22290566207868f1f59055e128854d0b1a497c0ec8323255100567e58193002905561f28512811b0fd48908aa70119054e03484e8829f0cd421180c506a21aec62b414b88462de20a4c6c504ca50da0a2cbdb07d22f3200fc1f9003d023e3a08719011d025e0b7804a806304d45c64025812e0c54018802482872ca4428810882831694476400b8b4a002a01ac5a5006904fe2d28bdc80671694019413d8b4a139a09bc5a5096904d62d2826680bb169402e41338b4a083a098c5a524a504ae2d28f3a823716945b541198b4a283a08bc5a517c904562d28bec822716945fd410d8b4a2f7a085c5a5169d04262d28b26820f16945fa41058b4a300a07fc5a516e903f62d28bd081f716945c840f98b4a2bd207bc363005903d6410855916a501b63e5806c81e3169460180ed8b4a18f45e840e981d203b46cf82db1b3903b617082df1d6d03a675c8ecb05ba36aa073c5a5163103861cd81610621037612e87b912c1036e0428b2c81b31ba41e440d7830a048409e40d5974a2d1a069c1d907020712068c7070df6131c2629481051e14ac2ad81c4819f14fc3db806281630cd41de83bf0d761134058876c80f33d14867807912123302066c18b2759032e1f08349289101b67a2946300d9)))) (q (q (ReplayFast.packedGroup 6 0x102201ec0f3017d007e004861b02ce0472004c183003e00f440f807501260014004899b01aa02cc06b8b1d16d2027447288ef22aa2bac21281da81af02cc4cd801f03da024c0028075025e035c330866316da05bc5b740d7816600244cd801f0126001403a812f16160d1c2a180d50f5200f408d81ed0fae16543c388eb028e538432c840b024d02ce06a87a9003e06344cd80090126001403a87d7007a2cdc5a28b0302ee0f8c1a485430c6210bc37486e50165035600f803d021a024c00280751336063407f812f0215002603a85950ff60022049c0750b2a1fec00f818d01a901d6a2880750ff6002458d40758ff601d42af801f007a1ebc0499451178e266c0c680d516ca2d045cb800507c61f642068177229623cc47890a711be41c44af852506da10d412b815101c63d143518bc910021c4c21f84070ce9024e00f80fd0fe206ca03bc04f01ad002603a86250252007c01e81ed00ee00240a392250125038e00f80eb03da06ba06ac075003e03ac0f68077033e090421387ef089a1d6c0c081af08e64e32049c6590245024606788f0811b03b4002408987560ffc20e82c7031e05744fc40798c862f8a03bc241084e0fec06a406b875a0eea02fc15f009101161f78afb00060012015c3ff039100a60448be0803f3dc40634003882e000a00cc85301f1000e00f844b0032446401c899b07de00ac0ca81a70342068c001929d076e024c1de808d04e603a40988eeb1c5200a4760401f803e0bb2014c369027d007e0148447253a006488c955103aa266c88f83310f460d8c0158195008a017c32e90f7003d017e168874d00d60c7c07b9351033a017c22d402981c6012400cc01905da0fbc88c9551018e0754014816b07d601dc1e0402983da00a4226403985a200e403c833303da0124063407987de102c03c840b1dde11341228091055a090c8ab83c080bf1d34168882300be147207bc02d09160a62053c12b020901fe8a182750d4601fa01dc0f700761414053412f8c6205dc2a187d7069a04bc20683f8817f02fc789403d807a01d2014c44b03c5007e00f8028807b109401e81b30fe21f9c0a6d25f001348b4004403d83661fc43f387890c3600f40c38fca807b03540d981f50fe21fcc3c4881f0c3605343f390d9032e00f40d5875b244900f600293ad02a600f20cbc1a51f95061e0d0864482a71bcc0c381038a020742068c62b164a3354081401f81a2007c6e481e71c7d00a60cb883703ed004e00983ff0c4a02b42258ccd00520b241668092802718940568ce5024a048400940438c4a02b439580431e8a11cc090826902a5073e0c28010816302c419d80c6839b2bdc1dd80f882cb04f41f1813681ab07b422640d1803e07a40fe8dc2804707b420e8022815f1cac05686250e7e3254274407f81aa2b3a011c2c71042059407981cf039a03940eb80af23aa008c068878b03c1000e03f800282fb1d3c0be41ed866a000a047c08f000507ae9f3800282bb0574001405980b2000a036c06d00050796366800283c70fc4001417582ea000a09fc74f027d0786ab0800283bf0a3400141dd8466000a0edc44f000507667f9800283af10f400141d386a2000a08fc11f000507462248002839f40dc00141cd8732000a0e5d519000507264c48002838b0c9c00141c3a15a000a0e0d3ff000506fe9f9800283733c3400141b78dfa000a01dc03b000506ce5e08002835f4fd400141ad8b8a000a0cfcbbf0005066ea2f800283333cc4001419185f6000a0c7d03500050636a9d800282f71d3c744416f86b6000a0b4d4f30005059ea88800282cb0a94001415f93b6000a0a7d0b70005019e0338002829743040014147919a000a0a2c813000505064968002824f3f7c00141239fea000a089c6b7000503de35d800281e71d0400140eb8e7a000a072c71f0005036638e800281a71c6400140bf865e000a058c533000502be3b48002814f1db40014019866a0062049c7c1034e068404b83a080ff0fbc19a8079889a0914024404586c203da015c19122b100660638003808a266c03f800303aa00642f3804500f210845a5811300562dc203fcbcd00f351440224077856e01da00ac01521b1007e0fd801e80db0eb40a740638c4a01e2010c8210041016619a90b6808b2ff40899165075a02c402c854b000607545a58413107a00642f381130282282459187eb0f8218cc2ea83bf0d46018c5b881c1008a197438a8fc317e1018e3ef80030032044c0bb83e30dda23dc0968735123e1c545f84059800607545a586250032179c41e865b0c6e044c5e68a09025e05ec3e08b7110460fbc1db814d164613f40cd8e5280630d340b340038062000c00240358ca20162009c3ff0025000e0368113048210ec50481bb0846152c07581410f8217543198035027e0ef41df83471dde45bc073800300c60c2c039802501760c5434d814b1f3d00963f585bd004a170a031d103142e18440d7403180620012001c11300060df2018c019179a01b40dd85e700062fa401884ff028a018c7948b7080c7006427f8b8d0962044c3d886610a8601b40dd80e5102a0d7c213817920521f5c5f887372af6259c7e6897d01b22632018c06d0376000c5f48bcd02262ff48b28eef16e207cc5fe80190c5e044c3d886610a86018c20788f113720e3c03f910715e100660588bdb0032) (ReplayFast.packedGroup 6 0x3ea007c009001a0f0c41080010ce2186c03c800f0fd613942ea888f0f820d14080858924be204422e86a319d212ec9d68171035206ac1d68af30e16055c1b281732532052c0738711079a23cc85386750f621ee4084400f8012186c00683c3000205e400787f9064a0054073801b16522bdc1a48053058209740f6944f28ae102c1e8817101e64eb4081804680370eec00284110002042400cd44f01f1005600480c30045003e004817900f200341e180010ce22bcc0078b51002a19ec7c98af707fe030c07780e5231e4f348ea8f9d0079003e1dd8092801b0024006839302f2497409b400d808a002407f8b7710a600240068b3716c20d1c1b3800101fe1ec440a8b770cc207b406c814703222d5c0738ad504ba00440028f5b2ad644b40dd853d001e2d92008d16d1376429c4258140801b0eb40048192800300041d6800902f2006c5f7801902f607b40b78bf70faa034c0008393074a2ca4aa88b7706921ea4006814100220eac57b811f17c2019c0aa8b92801b0ffc006401b87760062006c41d0f960e94392832d01064f340518269009e11340da8097037a1632000c009003200340bc800110a22fba000c019001a006c8ab83bb00010086004802916d100061c9801d07f6070400483fb07263d1c57b8b7707ca00045a8834d02f21f6409487a9102a00148aa8aef11e21844836853d19f5006e00c800d0726010c00483bb165201145bb817900360e4c04c8021000a031c00490f900522d441a387d90f5200240f681bf17ee05545c9842303a500860048b7705820f8c5a883470fb21f2c3d4901d15de05ec478861111be257c02d836d04ae04440f58f092275006e0048179008a19ec0b283bb00120e4c00d804315ed006e0048179008a19ec5a88bd316ee2e5c0638393102a0b6438b82c1003600140108967007206b40048bd30cae00ba01cc00903da0e4c7dd80cd172612bc38386fb00720f2c205831704fa0aa411c81eb02262fda01cc00903da23cca64816f17ed00be0048b5100360e2400287a9102a489c01480390a8623c48ca802e807300245a8801b000a0b043f287a9079644ac2058171045645fc062802917260554017c1bf17ed008646e852504ae3d1200dc09d209a4552006c019076e00848a98045001201245948af707ce00e41a387b5005e1fac0ee87bf0ff620545bb800d003649a4478804101ea018c00486111e96154ca9b810f10422bdc59487eb0f7e06ec21b872324ae058c5fb849321ee09340a491b1109a2604025856506a602d403980ab1b0901060048be10c2601840dd400d801201245bb803916520d1c3da8af7005e102c579824106823a8c774804117c200340b8925b172601445fb87e302a9014635c804c801b0b041f383470f6a25d447888f52042237c43489b3132a00341b68611050a06ea024c85303b901061208ea30f7e043c766818b012a0e0437980410276052434580bb00f500e6004813303b900be00481dd02660774429800915ee00bc01c87e90d7210b49c34039801200e40228b76807300240ee8bf70e5e198c57b802f16520f9c1a387b517a61c3c3df881507860b0403e94630376125412588f1135a21d493483d1132a2bcc2f686e317c100be391800903ba2e4c3998bd30fca2ca41f383470f6a1c3c40a815b17ee198c0228b7702aa0b045f0802f24d20f445798171007226b443a8995095e1844302860b0a7a526a01cc8df1f6e49cc35184ca805f23c412580630375008600483b7003211fc58f8bef168e1f7c1a38021005e07b401c805117ae012457680e500be053c5c58be71ebe01bc7ae89b90376150c83887f7179101260048bef00920062028c00917de00640c88aed009311dc0228b6c80730edc5a3802f00422c7c00c8045105a00e4024819115d901261db8b1f168e00bc0048021008a00645f78b6d105a00e41f1861103da03640a3814f17162f9c375808107522f2201cc00900322db41f181ed17de2f5c309814703762e2c009805115d900be0048bef10a60062010c00917de00e42078b6c8033045400c83a5076e00248ab805c8033002403b80c70112042c0848105008a03fc0b680b30882108c0028021026a45b44db88ef24d2012400c4021801202cc211800508820224022816d01fe01dc06387bf020a042c3ef8731021202a407c80e724d223dc810810d137e1304422862b011a403c3f595671e92043c01081b1077e0ef40588357005d02a6059844100ee031c024c72507fe463c05480488167002403b80c70112042408280b300321c941ff82c7125e0cb48b7861d05f2090c06f40b3801201140b680ff02160d1c08287df0e6249a4478902120e226fc42280b303aa18fc07880a72a6a04d2059c0090c5604143ef800507120e4409695690452062c08c408fa426041a044c95d0012041442a8077801202ccaa880ff011e04340828169020e1cd4044841d01e60eb40bc87d307261f2caa880d303da039c47b800500ee0c6c0ec80c101760a4414582bd14c200b40278139024a073a03bc7cb05a60b3c5308077005902ce00481dd008a0172047c08f03ba024e004839302f2497409e408f875a0e4c008c7cb1042034c0f6841d011e004438382c7059e4eb4530818880230024079854d0c3620840e3831b03b2131414882d7005a062413f81210022087c0b040759ec2)) (q (ReplayFast.packedGroup 6 0x2f645c48f4105ce5334a64400ba2a60024000800f020a1ec400581bb000e0d3400681170cc22bdc1f28015172612c400b8bd315ba00fc3f28543085e0e243c3817111c618943b885ef1651005e004800f15ee002c0dd8007070e0f0c000801708161034579838906823a8c774801916522acc3518633009a407a00cc009001e0f0c003838715ee005c579840d0712002c0dd83fb003a066200bc009001606ec2a5800f002a2e4c258810507ca0b040008713000e0d3400681170ce219841e588f3299225e45fb873303be07b406c817503ca0714a2785d705562ca200ac009001e002c0dd8007070e0f0c00080150fb21f943f1817917a62fdc1db854b228600d459486a315e6434200ac009001e04141f282c10002002c0dd8007069a00541e58f610386002400e88db027d0056004800d001e0054308810507ca0b0400087130f62002c0dd8007069a0e1c1e181170cc2102c2068af30712005c5e98543006241b485388f122ce05c42f6877110ea070c59487511749005e013874d018a496c1a08555030a258c4ec802d009601cc14440158012003c08283e500021ec4003834d001a045c330899515de26b44d3800520da3d842a191670b4e2f4a007c009000e0d341e1800d022e00043308451081e1f7c0bc83b7001e1ec400a80e710a607b400b8f5f028e0edc0008b11289e2b6a00bc9b9136e41b4477834f0bd60f3200ac00b0376001c228801302f1003e00581bb000e11440bc8013000e11440bc83b70212103c00c8000801700242a080010f6e001c1a683870786003408b8661001e04140b687df20da23c44a4800b000a029c0bb89a2801700240078007020a1f7c1c383c302da003408b8541069a00043db866120da26e47af80fb12da01b4883870d00160b0402b400f80121504000896d0abe001c3388613001e0014052894d076e036a007c0090c26150400087b712da157c003834d0786090421183b722de0214073840f010d001e007896d076e0024000801502161c4c007800d168a184c2a08b5112da157c3388b0307c6005c2358b3b135e26b48538007087e2d043ed8b4922a601fa00ac0a1001f003c0858009074a04241a4800d021a04141e1841d002a09042258389017a006c07e8107052e015200ac1090172039c00a80f88037002408287db0e6a10741d2800d021a0f0c000867111ee039c1d680c70335005600083ad124a05e435186a7011d003e007801500122ca41d28b50802b0eec03583b71605003e007801500d62d040068b4507c60d240dd801b08161104211800507e605dc1dd885322921f040a285d502ea1fac308814701c205ca00dc01500d60d9c000867100362b3c429819a803706ec007801500d62d042a5800d168a0f8c1a48367078600042fb885310a2278c0f6944901e605e45558611128e06bc3e081750a9e051c002849300490056004800f001a2f4c5a88be1002a2bdc1d6800916a2107400480c306ce0004338819a802b0f8c1a48001058209741d68179289e515c205912b230e05c40028389016e530a007c00907c60d2400087b10376003408b8661001e2d445f08543002a2bdc39687d712b9005600483ff06ce004c05680c301de072c05781b6801f06ec007806b00122b3c0098032801f1f74000800d00d62d1400785430c11003e004926907c644ac16087dd0692000438987b1001a045c3308b450a8600a44c189e3108217b44bc400d8012000400683c3001e454c00d8023002a0d9c3dc834901ce00bc160803702162d445a087dd00d206ec2a6861b0f82214c064801e806f00240008015005e0974007800d006e06ec01c8bd301fa01d41c74039801200dc0dd8001002a00bc12e800d0582454c1e1836701ce1ee433087e50a7e01940388104806f00340179153078600541b380e7069200043dc80230a9a186c3e080c911e244ac0b88fca805f00248a9800d0786006c00780f915ee09c4574885303da00bc79e814715b500be0049153001e2ba457b87dd003600341e1827113ca2784567801506ce039c1a480010f72206c2f389b9136e033c01b854511de06ec2a383cb22960b14161817110c205fc0b0401580460edc00480150376006c8a9800f001a00045818b29163604245648091071d005600480230036454c007800d0786153430d83b701ce2c0c5948b1b02122b242078159002a0e3c58881ed20423eec5f1803b137e034459040238012006c007800d07860e4c011814d0cf5008e004801b012600341e1915301320f9400081790726003c1a4944300a60f94160801f919e0b9c04d801e803700248a9800d0786000400d81ed075a0e4c1d280e700460d240e6944311e244ac0b893ad013e06e2014c349288626b2011c009075a0e940a1401b875a031a007c5532ad6003a00ac009027d003e0078393075a454c004800d07862bcc00781bb000a000400a801b0052008c5818acf01963ee2011c009001a003c0dd83c315e6005400d80290976008a014c00900022ca457b825d00ea49a2011c009001a0d341e1801b01ce00545798001001e06ec3db80050cc2008c160915515de01c481086110aca158c4df8f4b01ba45b458840238fbe00341a683c301ce001430f8553001a3d2c3068adb02e24b4c48d401b801e022a00ac00f0726042c1db800901f20414002800d000204242cf916d2a6a) (q (ReplayFast.packedGroup 3 0x7b4000801301b2051c56a801116ad00160028eef001a003c1d68007076e2c2c5cb800503da000433880f3084607040cd83df15aa249435181ae801f00240bc8005000e3bbc09b400b800e002c02280fe8017011400481bb0016184c000800d07260edc04283ad000e19845858b37172e1f7c1ec8949135a40b48b08b5700be2b52006c009000e01140be400b801a001c0228b68800f00240068007070e0f0c005802102f204345f0800f15d602b442980010ce20edc015400f8012003400383870786002c01081790002043438987b117c2045c16083e508ee0e3c429861111e607b406c83b700b2051c85388d1163a) (ReplayFast.packedGroup 1 0x28003001200040bc8007026d00060048007001a0eb40228b37076e2c2c5bb80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34266 : (runProg 6 (evenMask 217) (s34266,get4 s34266 0) p34266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h92 h96 h100 h102 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34266 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3076 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z733,(R (R Z4288 u48 48) u112 112),Z733,Z733⟩,⟨(R u96 Z1541 96),(R (R Z5851 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2325,Z7034,Z2325,Z2325⟩⟩,⟨⟨(R u1 Z180 1),Z3378,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z940 u23 23),Z4676,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1788,Z6158,Z1788,Z1788⟩,⟨Z2602,Z7368,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z421 65),Z3620,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1158 87),Z5192,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2004,Z6430,Z2004,Z2004⟩,⟨(R u117 Z2748 117),Z7760,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3806,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u92 Z1329 92),(R (R Z5710 u48 48) u112 112),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2177,Z6729,Z2177,Z2177⟩,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3148 117) 121),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,(R (R Z4396 u48 48) u112 112),Z750,Z750⟩,⟨(R u96 Z1586 96),Z5958,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u78 Z2384 78),Z7132,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3425,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u4 Z980 4),(R (R Z4959 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6226,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,Z7450,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z473 78),Z3689,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1182,(R (R Z5398 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2028,Z6537,Z2028,Z2028⟩,⟨(R u117 Z2784 117),Z7840,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3862,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1384,(R (R Z5754 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2207,Z6821,Z2207,Z2207⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3220 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4558,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6022,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R Z2423 u48 48),Z7199,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u87 Z321 87),Z3498,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u53 Z1032 53),(R (R Z5041 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z6298,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2703,Z7535,Z2703,Z2703⟩⟩,⟨⟨Z535,Z3729,Z535,Z535⟩,⟨(R u96 Z1226 96),(R (R Z5474 u48 48) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2089 57),Z6578,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R u78 Z695 78),Z3891,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u92 Z1444 92),Z5783,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2238,Z6901,Z2238,Z2238⟩,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3321,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z887,Z4646,Z887,Z887⟩,⟨Z1726,Z6090,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7283,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3568,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1093,Z5147,Z1093,Z1093⟩,⟨(R u102 Z1971 102),Z6361,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u53 Z2728 53),Z7675,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z3780,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u121 Z1279 121),Z5545,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2137,Z6646,Z2137,Z2137⟩,Z2901⟩,⟨⟨Z711,(R (R Z4161 u48 48) u112 112),Z711,Z711⟩,⟨Z1505,(R (R Z5822 u48 48) u112 112),Z1505,Z1505⟩,⟨(R Z2292 u100 100),Z6944,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3092,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z738,Z4338,Z738,Z738⟩,⟨(R u78 Z1546 78),Z5856,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2344,Z7080,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z206 65),Z3385,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z944 87),Z4692,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1802,Z6174,Z1802,Z1802⟩,⟨Z2610,Z7389,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z428 65),Z3637,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1165 87),Z5330,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2010,Z6453,Z2010,Z2010⟩,⟨(R u117 Z2752 117),Z7777,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3830,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1352,(R (R Z5725 u48 48) u112 112),Z1352,Z1352⟩,⟨Z2183,Z6742,Z2183,Z2183⟩,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3170 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z754,Z4417,Z754,Z754⟩,⟨(R u87 Z1590 87),Z5974,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u102 (R u78 Z2394 78) 102),Z7141,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩⟩,⟨⟨(R u78 Z268 78),Z3441,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z999 68),Z5011,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z6246,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2670,Z7459,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z485 78),Z3694,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5402 u48 48) u112 112),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6545,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u78 Z683 78),Z3874,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z5762,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2216,Z6827,Z2216,Z2216⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3259 u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z840 65),Z4566,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z6042,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2441,Z7232,Z2441,Z2441⟩⟩,⟨⟨Z334,Z3505,Z334,Z334⟩,⟨(R u117 Z1056 117),(R (R Z5081 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1951 102),Z6310,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2713 u100 100),Z7599,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z543,Z3737,Z543,Z543⟩,⟨(R u57 Z1242 57),(R (R Z5489 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6594,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u78 Z699 78),Z4082,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1464,(R (R Z5796 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2242,Z6908,Z2242,Z2242⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3337,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z897,(R (R Z4656 u48 48) u112 112),Z897,Z897⟩,⟨(R Z1737 u38 38),Z6110,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3578,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1107,(R (R Z5158 u48 48) u112 112),Z1107,Z1107⟩,⟨(R u102 Z1975 102),Z6374,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2735 53),Z7736,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3787,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1305,(R (R Z5559 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2147,Z6666,Z2147,Z2147⟩,Z2908⟩,⟨⟨Z715,Z4166,Z715,Z715⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5839 u48 48) u112 112),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2299,Z6978,Z2299,Z2299⟩,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3099 u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z742,Z4354,Z742,Z742⟩,⟨Z1569,Z5864,Z1569,Z1569⟩,⟨Z2348,Z7110,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z213 65),Z3412,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z954 87),Z4706,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1813 u100 100),Z6193,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2635,Z7409,Z2635,Z2635⟩⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,⟨(R u87 Z1174 87),(R (R Z5366 u48 48) u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2014,Z6466,Z2014,Z2014⟩,⟨(R u53 Z2757 53),Z7787,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3839,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1364 u28 28),(R (R Z5736 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2187,Z6767,Z2187,Z2187⟩,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3183,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z758,(R (R Z4526 u48 48) u112 112),Z758,Z758⟩,⟨(R u87 Z1594 87),Z5990,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2414,Z7170,Z2414,Z2414⟩⟩,⟨⟨(R Z302 u23 23),Z3470,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u68 Z1008 68),(R (R Z5022 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z6266,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2689,Z7477,Z2689,Z2689⟩⟩,⟨⟨Z514,Z3716,Z514,Z514⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5414,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6553,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u78 Z687 78),Z3878,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u92 Z1430 92),(R (R Z5771 u48 48) u112 112),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2222,Z6845,Z2222,Z2222⟩,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3265 64),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u65 Z851 65),(R (R Z4594 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),Z6056,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2445,Z7253,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z341 4),Z3531,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5101,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u102 Z1961 102),Z6326,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2718 u100 100),Z7648,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u4 Z548 4),Z3743,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1251 57),(R (R Z5493 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),Z6614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z2864 64)⟩,⟨⟨(R u78 Z703 78),(R (R Z4096 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1472,(R (R Z5800 u48 48) u112 112),Z1472,Z1472⟩,⟨(R Z2267 u48 48),Z6920,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z2999⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3353,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z908,(R (R Z4662 u48 48) u112 112),Z908,Z908⟩,⟨Z1746,Z6124,Z1746,Z1746⟩,⟨Z2560,Z7336,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z379 68),Z3593,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1120,(R (R Z5174 u48 48) u112 112),Z1120,Z1120⟩,⟨Z1982,Z6390,Z1982,Z1982⟩,⟨(R u117 Z2739 117),Z7744,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z599,Z3793,Z599,Z599⟩,⟨(R u92 Z1315 92),(R (R Z5568 u48 48) u112 112),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2157,Z6678,Z2157,Z2157⟩,(R u57 Z2914 57)⟩,⟨⟨Z719,Z4184,Z719,Z719⟩,⟨(R u96 Z1530 96),(R (R Z5843 u48 48) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2310,Z6998,Z2310,Z2310⟩,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3122 53) 57),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z746,Z4382,Z746,Z746⟩,⟨(R u96 Z1582 96),Z5869,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u102 Z2379 102),Z7115,(R u102 Z2379 102),(R u102 Z2379 102)⟩⟩,⟨⟨Z225,Z3418,Z225,Z225⟩,⟨Z967,Z4724,Z967,Z967⟩,⟨Z1817,Z6210,Z1817,Z1817⟩,⟨Z2649,Z7430,Z2649,Z2649⟩⟩,⟨⟨(R Z462 u14 14),Z3651,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1178 87),Z5376,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2024,Z6482,Z2024,Z2024⟩,⟨(R u117 Z2780 117),Z7815,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z638,Z3858,Z638,Z638⟩,⟨(R u92 Z1372 92),Z5746,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2194,Z6789,Z2194,Z2194⟩,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3208 u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4548,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1598,Z6006,Z1598,Z1598⟩,⟨Z2418,Z7186,Z2418,Z2418⟩⟩,⟨⟨(R u87 Z310 87),Z3488,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u68 Z1015 68),(R (R Z5037 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6282,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2694,Z7522,Z2694,Z2694⟩⟩,⟨⟨Z525,Z3722,Z525,Z525⟩,⟨Z1221,Z5430,Z1221,Z1221⟩,⟨(R u102 Z2072 102),Z6560,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u78 Z691 78),Z3883,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u92 Z1435 92),Z5775,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2233,Z6872,Z2233,Z2233⟩,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z869,(R (R Z4622 u48 48) u112 112),Z869,Z869⟩,⟨(R u65 Z1700 65),Z6074,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u112 112),Z7261,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3550,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1076,Z5114,Z1076,Z1076⟩,⟨(R u102 Z1965 102),Z6338,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2724 53),Z7660,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3757,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1271 121),Z5536,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2878⟩,⟨⟨Z707,Z4126,Z707,Z707⟩,⟨Z1497,(R (R Z5818 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2278,Z6934,Z2278,Z2278⟩,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3372,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z915,(R (R Z4668 u48 48) u112 112),Z915,Z915⟩,⟨Z1770,Z6142,Z1770,Z1770⟩,⟨Z2585,Z7358,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z392 1),Z3601,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1126,Z5182,Z1126,Z1126⟩,⟨Z1995,Z6410,Z1995,Z1995⟩,⟨(R u117 Z2743 117),Z7755,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z618,Z3800,Z618,Z618⟩,⟨Z1322,Z5572,Z1322,Z1322⟩,⟨Z2171,Z6702,Z2171,Z2171⟩,(R u57 Z2919 57)⟩,⟨⟨Z723,Z4274,Z723,Z723⟩,⟨(R u96 Z1537 96),(R (R Z5847 u48 48) u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2319,Z7014,Z2319,Z2319⟩,(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3086,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z735,Z4306,Z735,Z735⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5852 u48 48) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2334,Z7041,Z2334,Z2334⟩⟩,⟨⟨(R u1 Z186 1),Z3380,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z941,Z4678,Z941,Z941⟩,⟨Z1789,Z6162,Z1789,Z1789⟩,⟨Z2605,Z7375,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z422 65),Z3632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1160 87),(R (R Z5320 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2007,Z6434,Z2007,Z2007⟩,⟨(R u117 Z2749 117),Z7763,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3808,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u92 Z1330 92),Z5713,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2178,Z6736,Z2178,Z2178⟩,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3149 117) 121),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z751,Z4408,Z751,Z751⟩,⟨(R u96 (R u87 Z1587 87) 96),Z5962,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨(R u102 Z2391 102),Z7133,(R u102 Z2391 102),(R u102 Z2391 102)⟩⟩,⟨⟨(R u78 Z262 78),Z3427,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u4 Z982 4),(R (R Z4972 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6234,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z7456,Z2666,Z2666⟩⟩,⟨⟨Z476,Z3690,Z476,Z476⟩,⟨Z1195,(R (R Z5399 u48 48) u112 112),Z1195,Z1195⟩,⟨Z2029,Z6538,Z2029,Z2029⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7843,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3866,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1393,Z5755,Z1393,Z1393⟩,⟨Z2210,Z6822,Z2210,Z2210⟩,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3221 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R Z4562 u48 48) u112 112),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z6030,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2438,Z7200,Z2438,Z2438⟩⟩,⟨⟨Z322,Z3500,Z322,Z322⟩,⟨(R u53 Z1041 53),Z5042,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),Z6302,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2705,Z7555,Z2705,Z2705⟩⟩,⟨⟨Z538,Z3732,Z538,Z538⟩,⟨(R u96 Z1228 96),Z5479,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2095 57),Z6581,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z696 78),Z3954,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,⟨Z2239,Z6902,Z2239,Z2239⟩,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3323,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z888,(R (R Z4650 u48 48) u112 112),Z888,Z888⟩,⟨(R Z1734 u38 38),Z6094,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7287,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3570,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1098,(R (R Z5150 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u102 Z1972 102),Z6362,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u53 Z2729 53),Z7683,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3782,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1280 121),Z5547,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2141,Z6648,Z2141,Z2141⟩,Z2904⟩,⟨⟨Z712,(R (R Z4162 u48 48) u112 112),Z712,Z712⟩,⟨Z1507,Z5823,Z1507,Z1507⟩,⟨(R (R Z2293 u100 100) u112 112),Z6962,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u92 Z3093 92),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z739,(R (R Z4342 u48 48) u112 112),Z739,Z739⟩,⟨Z1553,Z5859,Z1553,Z1553⟩,⟨Z2345,Z7085,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z207 65),Z3386,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z948 87),Z4696,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1803,Z6178,Z1803,Z1803⟩,⟨Z2611,Z7392,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z430 65),Z3639,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1167 87),(R (R Z5333 u48 48) u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2011,Z6454,Z2011,Z2011⟩,⟨Z2753,Z7780,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z629 78),Z3833,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1353,(R (R Z5732 u48 48) u112 112),Z1353,Z1353⟩,⟨Z2184,Z6746,Z2184,Z2184⟩,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3171 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z755,Z4419,Z755,Z755⟩,⟨Z1591,Z5978,Z1591,Z1591⟩,⟨Z2401,Z7150,Z2401,Z2401⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3445,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u68 Z1002 68),Z5012,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z6253,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2671,Z7461,Z2671,Z2671⟩⟩,⟨⟨Z490,Z3696,Z490,Z490⟩,⟨(R (R Z1207 u23 23) u32 32),Z5403,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z2053 u38 38),Z6546,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u117 (R u102 Z2789 102) 117)⟩,⟨⟨(R u78 Z684 78),Z3875,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z5768 u48 48) u112 112),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2219,Z6839,Z2219,Z2219⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3260 u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z843 65),Z4568,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z6046,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2442,Z7235,Z2442,Z2442⟩⟩,⟨⟨(R u4 Z335 4),Z3506,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1058 117),Z5084,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1952 102),Z6314,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2715 u100 100),Z7643,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z544,Z3738,Z544,Z544⟩,⟨(R u57 Z1244 57),(R (R Z5490 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),Z6602,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u78 Z700 78),Z4088,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1469,(R (R Z5797 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2245,Z6914,Z2245,Z2245⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3341,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z899,(R (R Z4658 u48 48) u112 112),Z899,Z899⟩,⟨(R Z1738 u38 38),Z6114,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7304,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3579,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1108,(R (R Z5165 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u102 Z1976 102),Z6378,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2736 53),Z7737,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z3789,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R Z1310 u28 28),Z5564,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2149,Z6673,Z2149,Z2149⟩,(R Z2909 u128 128)⟩,⟨⟨Z716,Z4174,Z716,Z716⟩,⟨(R u96 Z1527 96),(R (R Z5840 u48 48) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2302,Z6979,Z2302,Z2302⟩,(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3105,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z743,Z4356,Z743,Z743⟩,⟨Z1572,Z5865,Z1572,Z1572⟩,⟨Z2354,Z7111,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z214 65),Z3413,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z956 87),Z4714,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1814 u100 100),Z6194,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2639,Z7426,Z2639,Z2639⟩⟩,⟨⟨Z450,Z3645,Z450,Z450⟩,⟨(R u87 Z1175 87),Z5371,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2018,Z6470,Z2018,Z2018⟩,⟨(R u53 Z2758 53),Z7788,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3840,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1367,(R (R Z5737 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2188,Z6777,Z2188,Z2188⟩,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3205 u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R Z4528 u48 48) u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1595,Z5994,Z1595,Z1595⟩,⟨Z2415,Z7173,Z2415,Z2415⟩⟩,⟨⟨Z303,Z3471,Z303,Z303⟩,⟨(R u92 (R u68 Z1010 68) 92),Z5023,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨(R u53 Z1888 53),Z6270,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2690,Z7483,Z2690,Z2690⟩⟩,⟨⟨Z515,Z3718,Z515,Z515⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5416,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u102 Z2059 102),Z6554,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u78 Z688 78),Z3879,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R (R Z5772 u48 48) u112 112),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2224,Z6852,Z2224,Z2224⟩,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 Z3266 64),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u65 Z854 65),(R (R Z4596 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6061,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z7254,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z345 4),Z3546,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5105,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u102 Z1962 102),Z6330,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2721 53),Z7649,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3747,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1265 121),Z5494,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6618,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z2874 64)⟩,⟨⟨(R u78 Z704 78),Z4104,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1473,(R (R Z5801 u48 48) u112 112),Z1473,Z1473⟩,⟨(R Z2268 u48 48),Z6923,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3355,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z911,(R (R Z4663 u48 48) u112 112),Z911,Z911⟩,⟨(R u102 Z1755 102),Z6129,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2576,Z7337,Z2576,Z2576⟩⟩,⟨⟨Z384,Z3594,Z384,Z384⟩,⟨Z1123,(R (R Z5175 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1984,Z6394,Z1984,Z1984⟩,⟨(R u117 Z2740 117),Z7745,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z612,Z3795,Z612,Z612⟩,⟨(R u92 Z1316 92),(R (R Z5569 u48 48) u112 112),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2159,Z6682,Z2159,Z2159⟩,(R u57 Z2916 57)⟩,⟨⟨Z720,Z4254,Z720,Z720⟩,⟨(R u78 Z1532 78),(R (R Z5844 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2313,Z7005,Z2313,Z2313⟩,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 (R u53 Z3123 53) 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z747,(R (R Z4393 u48 48) u112 112),Z747,Z747⟩,⟨(R u96 Z1583 96),Z5871,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2381 78),Z7116,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z228,Z3420,Z228,Z228⟩,⟨Z970,Z4732,Z970,Z970⟩,⟨(R u4 Z1822 4),Z6214,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z7431,Z2659,Z2659⟩⟩,⟨⟨(R Z465 u14 14),Z3682,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1179 87),(R (R Z5383 u48 48) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2025,Z6484,Z2025,Z2025⟩,⟨(R u117 Z2781 117),Z7821,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z639,Z3859,Z639,Z639⟩,⟨(R u92 Z1373 92),Z5749,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2196,Z6791,Z2196,Z2196⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3209,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z783 u32 32) u48 48),Z4549,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u87 Z1599 87),Z6010,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2419,Z7190,Z2419,Z2419⟩⟩,⟨⟨(R u87 Z315 87),Z3489,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z5038 u48 48) u112 112),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6284,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2697,Z7523,Z2697,Z2697⟩⟩,⟨⟨Z526,Z3725,Z526,Z526⟩,⟨(R u96 Z1222 96),(R (R Z5457 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6561,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u78 Z692 78),Z3884,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u92 Z1436 92),Z5776,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2235,Z6881,Z2235,Z2235⟩,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z877,(R (R Z4624 u48 48) u112 112),Z877,Z877⟩,⟨Z1706,Z6078,Z1706,Z1706⟩,⟨(R Z2450 u112 112),Z7262,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3563,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1087,(R (R Z5141 u48 48) u112 112),Z1087,Z1087⟩,⟨(R u102 Z1966 102),Z6342,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2725 53),Z7665,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3763,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1274 121),Z5538,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6634,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z2879 64)⟩,⟨⟨Z708,Z4134,Z708,Z708⟩,⟨Z1498,(R (R Z5819 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2284,Z6936,Z2284,Z2284⟩,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3373,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z916,(R (R Z4670 u48 48) u112 112),Z916,Z916⟩,⟨Z1773,Z6146,Z1773,Z1773⟩,⟨Z2598,Z7359,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z398 1),Z3602,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1127,Z5186,Z1127,Z1127⟩,⟨Z1998,Z6418,Z1998,Z1998⟩,⟨(R u117 Z2744 117),Z7756,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,⟨(R u92 Z1325 92),Z5583,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2173,Z6716,Z2173,Z2173⟩,(R u57 Z2920 57)⟩,⟨⟨Z724,Z4276,Z724,Z724⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5848 u48 48) u112 112),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2320,Z7020,Z2320,Z2320⟩,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z3087 92),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z736,Z4310,Z736,Z736⟩,⟨(R u78 Z1543 78),Z5854,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2336,Z7051,Z2336,Z2336⟩⟩,⟨⟨(R u1 Z192 1),Z3382,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z942 u23 23),Z4686,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1790,Z6164,Z1790,Z1790⟩,⟨Z2607,Z7381,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z424 65),Z3633,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1161 87),Z5326,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2008,Z6438,Z2008,Z2008⟩,⟨(R u117 Z2750 117),Z7774,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3809,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1339,(R (R Z5718 u48 48) u112 112),Z1339,Z1339⟩,⟨Z2180,Z6738,Z2180,Z2180⟩,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z752,Z4412,Z752,Z752⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5966,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u102 (R u78 Z2392 78) 102),Z7134,(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3428,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u4 Z986 4),(R (R Z5005 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z6238,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z7457,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z479 78),Z3691,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1198,(R (R Z5400 u48 48) u112 112),Z1198,Z1198⟩,⟨Z2030,Z6541,Z2030,Z2030⟩,(R u117 Z2786 117)⟩,⟨⟨(R u78 Z681 78),Z3868,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z5757,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2212,Z6823,Z2212,Z2212⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3237,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R Z4563 u48 48) u112 112),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1640 96),Z6034,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2439,Z7205,Z2439,Z2439⟩⟩,⟨⟨(R u87 Z327 87),Z3501,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u53 Z1043 53),Z5045,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z6304,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2707,Z7593,Z2707,Z2707⟩⟩,⟨⟨Z540,Z3733,Z540,Z540⟩,⟨Z1235,(R (R Z5481 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u57 Z2097 57),Z6582,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u78 Z697 78),Z4052,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1450,Z5786,Z1450,Z1450⟩,⟨Z2240,Z6905,Z2240,Z2240⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3327,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z894,(R (R Z4652 u48 48) u112 112),Z894,Z894⟩,⟨(R Z1735 u38 38),Z6102,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7290,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3574,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1100,Z5154,Z1100,Z1100⟩,⟨(R u102 Z1973 102),Z6366,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2731 53),Z7685,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3784,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1282,(R (R Z5552 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2143,Z6654,Z2143,Z2143⟩,(R Z2906 u128 128)⟩,⟨⟨Z713,(R (R Z4163 u48 48) u112 112),Z713,Z713⟩,⟨Z1509,Z5837,Z1509,Z1509⟩,⟨(R (R Z2294 u100 100) u112 112),Z6974,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u92 Z3094 92),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z740,(R (R Z4344 u48 48) u112 112),Z740,Z740⟩,⟨Z1565,Z5861,Z1565,Z1565⟩,⟨Z2346,Z7086,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z208 65),Z3388,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z950 87),Z4702,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1805,Z6182,Z1805,Z1805⟩,⟨Z2623,Z7395,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z431 65),Z3641,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1169 87),Z5336,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2012,Z6458,Z2012,Z2012⟩,⟨(R u53 Z2754 53),Z7782,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3835,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1358,(R (R Z5734 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2185,Z6752,Z2185,Z2185⟩,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3172 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z756,Z4520,Z756,Z756⟩,⟨Z1592,Z5982,Z1592,Z1592⟩,⟨Z2412,Z7156,Z2412,Z2412⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3446,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z5013,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨(R u4 Z1838 4),Z6254,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z7466,Z2677,Z2677⟩⟩,⟨⟨Z493,Z3707,Z493,Z493⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5407,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6549,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z2806⟩,⟨⟨(R u78 Z685 78),Z3876,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z5769 u48 48) u112 112),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2220,Z6840,Z2220,Z2220⟩,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3261 u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z845 65),Z4574,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6050,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2443,Z7236,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z339 4),Z3527,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 Z1059 117),Z5087,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1954 102),Z6318,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2716 u100 100),Z7644,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z545,Z3739,Z545,Z545⟩,⟨(R u57 Z1248 57),(R (R Z5491 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6606,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u78 Z701 78),Z4092,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1470,(R (R Z5798 u48 48) u112 112),Z1470,Z1470⟩,⟨(R Z2264 u48 48),Z6915,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3351,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z901,(R (R Z4660 u48 48) u112 112),Z901,Z901⟩,⟨(R u102 Z1743 102),Z6118,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7305,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3589,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1113,(R (R Z5172 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1977,Z6382,Z1977,Z1977⟩,⟨(R u117 Z2737 117),Z7738,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3791,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1311 u28 28),(R (R Z5566 u48 48) u112 112),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2151,Z6674,Z2151,Z2151⟩,(R Z2910 u128 128)⟩,⟨⟨Z717,Z4176,Z717,Z717⟩,⟨(R u96 Z1528 96),(R (R Z5841 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2304,Z6980,Z2304,Z2304⟩,(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u53 Z3110 53) 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z744,Z4362,Z744,Z744⟩,⟨(R u96 Z1580 96),Z5867,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),Z7112,(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3415,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z958,Z4716,Z958,Z958⟩,⟨(R Z1815 u100 100),Z6202,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z7427,Z2645,Z2645⟩⟩,⟨⟨Z456,Z3647,Z456,Z456⟩,⟨(R u87 Z1176 87),Z5372,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2020,Z6474,Z2020,Z2020⟩,⟨(R u53 Z2760 53),Z7791,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3841,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u92 Z1369 92),Z5741,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2189,Z6781,Z2189,Z2189⟩,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3206 u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z780 u14 14) u48 48),Z4540,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u87 Z1596 87),Z5998,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2416,Z7176,Z2416,Z2416⟩⟩,⟨⟨(R Z304 u23 23),Z3472,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u68 Z1012 68),(R (R Z5029 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),Z6274,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2692,Z7486,Z2692,Z2692⟩⟩,⟨⟨Z517,Z3719,Z517,Z517⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5417,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u102 Z2060 102),Z6557,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u78 Z689 78),Z3881,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R Z5773 u48 48) u112 112),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2225,Z6861,Z2225,Z2225⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u64 Z3269 64),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z859,Z4598,Z859,Z859⟩,⟨(R u65 Z1694 65),Z6066,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2447,Z7258,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z346 4),Z3547,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u117 Z1067 117),(R (R Z5108 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1963 102),Z6333,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2722 53),Z7654,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3749,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),Z5505,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6622,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z2876 64)⟩,⟨⟨Z705,Z4108,Z705,Z705⟩,⟨Z1495,Z5802,Z1495,Z1495⟩,⟨Z2271,Z6929,Z2271,Z2271⟩,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3357,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z913,(R (R Z4664 u48 48) u112 112),Z913,Z913⟩,⟨(R Z1762 u100 100),Z6130,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2581,Z7340,Z2581,Z2581⟩⟩,⟨⟨Z387,Z3595,Z387,Z387⟩,⟨Z1124,(R (R Z5176 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1986,Z6402,Z1986,Z1986⟩,⟨(R u117 Z2741 117),Z7750,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z614,Z3797,Z614,Z614⟩,⟨(R u92 Z1317 92),(R (R Z5570 u48 48) u112 112),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2164,Z6690,Z2164,Z2164⟩,(R u57 Z2917 57)⟩,⟨⟨Z721,Z4258,Z721,Z721⟩,⟨(R u78 Z1534 78),(R (R Z5845 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2316,Z7006,Z2316,Z2316⟩,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u117 Z3136 117) 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z748,(R (R Z4394 u48 48) u112 112),Z748,Z748⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5914,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u102 Z2382 102),Z7128,(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨(R Z249 u14 14),Z3422,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z973 4),(R (R Z4914 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z6218,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,Z7432,Z2660,Z2660⟩⟩,⟨⟨(R Z466 u14 14),Z3683,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1180 87),(R (R Z5390 u48 48) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2026,Z6486,Z2026,Z2026⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7830,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z640,Z3860,Z640,Z640⟩,⟨(R u92 Z1375 92),Z5752,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2198,Z6797,Z2198,Z2198⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3211,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4551,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R u92 Z1633 92) 96),Z6014,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2420,Z7192,Z2420,Z2420⟩⟩,⟨⟨Z316,Z3493,Z316,Z316⟩,⟨Z1023,(R (R Z5039 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6286,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2699,Z7528,Z2699,Z2699⟩⟩,⟨⟨Z531,Z3726,Z531,Z531⟩,⟨(R u96 Z1223 96),Z5463,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,(R u117 Z2834 117)⟩,⟨⟨(R u78 Z693 78),Z3885,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5779,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2236,Z6889,Z2236,Z2236⟩,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3317,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z882,Z4636,Z882,Z882⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R Z2451 u112 112),Z7263,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3564,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1088,Z5142,Z1088,Z1088⟩,⟨(R u102 Z1968 102),Z6350,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2726 53),Z7671,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3775,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1276 121),Z5541,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,Z6638,Z2131,Z2131⟩,Z2895⟩,⟨⟨Z709,Z4150,Z709,Z709⟩,⟨Z1499,(R (R Z5820 u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2289 u100 100) u112 112),Z6937,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z175,Z3375,Z175,Z175⟩,⟨Z917,(R (R Z4672 u48 48) u112 112),Z917,Z917⟩,⟨Z1782,Z6150,Z1782,Z1782⟩,⟨Z2600,Z7365,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z415 65),Z3603,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1128,Z5189,Z1128,Z1128⟩,⟨Z2000,Z6422,Z2000,Z2000⟩,⟨(R u117 Z2745 117),Z7757,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3803,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u92 Z1326 92),Z5585,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2175,Z6719,Z2175,Z2175⟩,(R u57 Z2921 57)⟩,⟨⟨Z725,Z4282,Z725,Z725⟩,⟨(R u96 Z1539 96),(R (R Z5849 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2321,Z7025,Z2321,Z2321⟩,(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u92 Z3088 92),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z737,Z4330,Z737,Z737⟩,⟨(R u78 Z1545 78),Z5855,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2342,Z7070,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z202 65),Z3384,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z943 u23 23),Z4690,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1791,Z6170,Z1791,Z1791⟩,⟨Z2608,Z7386,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z427 65),Z3635,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1163 87),Z5329,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2009,Z6442,Z2009,Z2009⟩,⟨(R u117 Z2751 117),Z7776,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3823,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1341,Z5719,Z1341,Z1341⟩,⟨Z2182,Z6740,Z2182,Z2182⟩,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3169 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z753,Z4416,Z753,Z753⟩,⟨(R u96 Z1589 96),Z5970,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u78 Z2393 78),Z7140,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u102 Z264 102),Z3430,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u4 Z989 4),Z5007,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6242,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z7458,Z2668,Z2668⟩⟩,⟨⟨Z482,Z3692,Z482,Z482⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5401 u48 48) u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R Z2051 u38 38) u48 48),Z6542,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,(R u117 (R u102 Z2787 102) 117)⟩,⟨⟨(R u78 Z682 78),Z3873,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u92 Z1424 92),(R (R Z5761 u48 48) u112 112),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2215,Z6825,Z2215,Z2215⟩,Z2946⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3258 u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z814 1),(R (R Z4564 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z6038,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2440,Z7229,Z2440,Z2440⟩⟩,⟨⟨Z329,Z3503,Z329,Z329⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5077,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1917 117),Z6309,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2710,Z7598,Z2710,Z2710⟩⟩,⟨⟨Z541,Z3735,Z541,Z541⟩,⟨(R u57 Z1239 57),(R (R Z5488 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),Z6590,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u78 Z698 78),Z4080,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1453,(R (R Z5789 u48 48) u112 112),Z1453,Z1453⟩,⟨Z2241,Z6907,Z2241,Z2241⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3331,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z895,(R (R Z4653 u48 48) u112 112),Z895,Z895⟩,⟨Z1736,Z6106,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7295,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3575,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1101,Z5156,Z1101,Z1101⟩,⟨(R u102 Z1974 102),Z6370,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u53 Z2732 53),Z7733,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z3786,(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1288,Z5558,Z1288,Z1288⟩,⟨Z2145,Z6662,Z2145,Z2145⟩,(R Z2907 u128 128)⟩,⟨⟨Z714,(R (R Z4164 u48 48) u112 112),Z714,Z714⟩,⟨Z1518,(R (R Z5838 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u92 Z3098 92),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z741,Z4350,Z741,Z741⟩,⟨Z1566,Z5862,Z1566,Z1566⟩,⟨Z2347,Z7108,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z212 65),Z3390,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z952,Z4704,Z952,Z952⟩,⟨Z1808,Z6186,Z1808,Z1808⟩,⟨Z2634,Z7399,Z2634,Z2634⟩⟩,⟨⟨Z436,Z3642,Z436,Z436⟩,⟨(R u87 Z1172 87),Z5339,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2013,Z6462,Z2013,Z2013⟩,⟨(R u53 Z2755 53),Z7785,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3837,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1363 u28 28),(R (R Z5735 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2186,Z6762,Z2186,Z2186⟩,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3174 64),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z757,Z4524,Z757,Z757⟩,⟨(R u87 Z1593 87),Z5989,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2413,Z7161,Z2413,Z2413⟩⟩,⟨⟨Z281,Z3469,Z281,Z281⟩,⟨(R u68 Z1006 68),(R (R Z5014 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z6262,Z1871,Z1871⟩,⟨Z2679,Z7472,Z2679,Z2679⟩⟩,⟨⟨Z512,Z3710,Z512,Z512⟩,⟨(R u87 Z1212 87),Z5411,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2055 u48 48),Z6550,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u78 Z686 78),Z3877,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u92 Z1429 92),(R (R Z5770 u48 48) u112 112),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2221,Z6844,Z2221,Z2221⟩,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3263,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z849 65),Z4578,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z6054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z7248,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z340 4),Z3530,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5095 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u102 Z1957 102),Z6322,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2717 u100 100),Z7646,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z546,Z3741,Z546,Z546⟩,⟨(R u57 Z1250 57),(R (R Z5492 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2117 121),Z6610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2859⟩,⟨⟨(R u78 Z702 78),(R (R Z4094 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1471,(R (R Z5799 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2266,Z6917,Z2266,Z2266⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3352,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z903,(R (R Z4661 u48 48) u112 112),Z903,Z903⟩,⟨(R u102 Z1744 102),Z6122,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7334,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3591,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1114,(R (R Z5173 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1981,Z6386,Z1981,Z1981⟩,⟨(R u117 Z2738 117),Z7743,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z3792,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1313,(R (R Z5567 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2154,Z6677,Z2154,Z2154⟩,(R Z2911 u128 128)⟩,⟨⟨Z718,Z4182,Z718,Z718⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5842 u48 48) u112 112),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2306,Z6997,Z2306,Z2306⟩,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u53 Z3116 53) 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z745,Z4366,Z745,Z745⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5868,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u48 48),Z7113,(R (R (R Z2374 u14 14) u38 38) u48 48),(R (R (R Z2374 u14 14) u38 38) u48 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3417,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z961 87),Z4722,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1816 u100 100),Z6206,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2648,Z7428,Z2648,Z2648⟩⟩,⟨⟨(R Z461 u14 14),Z3649,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1177 87),(R (R Z5375 u48 48) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2021,Z6478,Z2021,Z2021⟩,⟨(R u53 Z2762 53),Z7792,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z637,Z3854,Z637,Z637⟩,⟨(R u92 Z1370 92),Z5745,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2193,Z6787,Z2193,Z2193⟩,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3207 u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z4544,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u87 Z1597 87),Z6002,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2417,Z7179,Z2417,Z2417⟩⟩,⟨⟨(R Z306 u23 23),Z3475,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R Z5036 u48 48) u112 112),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6278,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2693,Z7503,Z2693,Z2693⟩⟩,⟨⟨Z518,Z3721,Z518,Z518⟩,⟨(R u96 Z1219 96),(R (R Z5424 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2066,Z6558,Z2066,Z2066⟩,(R u53 Z2818 53)⟩,⟨⟨(R u78 Z690 78),Z3882,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5774,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2230,Z6867,Z2230,Z2230⟩,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R u64 Z3275 64),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z864,Z4616,Z864,Z864⟩,⟨(R u65 Z1698 65),Z6070,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u112 112),Z7260,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3548,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u117 Z1069 117),Z5111,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1964 102),Z6334,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u53 Z2723 53),Z7656,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3756,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),(R (R Z5535 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6624,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z2877 64)⟩,⟨⟨Z706,Z4114,Z706,Z706⟩,⟨Z1496,(R (R Z5817 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2272,Z6930,Z2272,Z2272⟩,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3359,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z914,(R (R Z4666 u48 48) u112 112),Z914,Z914⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨Z2582,Z7341,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z389 1),Z3596,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1125,(R (R Z5177 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1988,Z6409,Z1988,Z1988⟩,⟨(R u117 Z2742 117),Z7751,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z615,Z3799,Z615,Z615⟩,⟨Z1319,(R (R Z5571 u48 48) u112 112),Z1319,Z1319⟩,⟨Z2166,Z6694,Z2166,Z2166⟩,(R u57 Z2918 57)⟩,⟨⟨Z722,Z4272,Z722,Z722⟩,⟨(R u78 Z1536 78),(R (R Z5846 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2318,Z7007,Z2318,Z2318⟩,(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3142 117) 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z749,(R (R Z4395 u48 48) u112 112),Z749,Z749⟩,⟨(R u96 Z1585 96),Z5954,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7129,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3424,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u4 Z976 4),(R (R Z4945 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z6222,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,Z7449,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z472 78),Z3684,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1181 87),(R (R Z5397 u48 48) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2027,Z6533,Z2027,Z2027⟩,⟨(R u117 Z2783 117),Z7838,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z651,Z3861,Z651,Z651⟩,⟨(R u92 Z1377 92),Z5753,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2202,Z6820,Z2202,Z2202⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z88,(R u64 Z3218 64),Z88,Z88⟩,⟨(R u78 Z786 78),Z4554,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u96 Z1634 96),Z6018,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2421,Z7193,Z2421,Z2421⟩⟩,⟨⟨(R u87 Z317 87),Z3495,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u53 Z1030 53),(R (R Z5040 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),Z6294,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2701,Z7531,Z2701,Z2701⟩⟩,⟨⟨Z532,Z3727,Z532,Z532⟩,⟨Z1224,(R (R Z5466 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z6570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u78 Z694 78),Z3886,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5780,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2237,Z6899,Z2237,Z2237⟩,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3319,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z885,Z4642,Z885,Z885⟩,⟨Z1720,Z6086,Z1720,Z1720⟩,⟨(R Z2452 u112 112),Z7281,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3566,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1090,Z5143,Z1090,Z1090⟩,⟨(R u102 Z1969 102),Z6354,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2727 53),Z7674,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3778,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1277 121),(R (R Z5544 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6642,Z2136,Z2136⟩,Z2897⟩,⟨⟨Z710,Z4152,Z710,Z710⟩,⟨Z1500,(R (R Z5821 u48 48) u112 112),Z1500,Z1500⟩,⟨(R (R Z2290 u100 100) u112 112),Z6943,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3376,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z938 u23 23),Z4674,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1787,Z6154,Z1787,Z1787⟩,⟨Z2601,Z7367,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z418 65),Z3613,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1156 87),Z5191,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2003,Z6426,Z2003,Z2003⟩,⟨(R u117 Z2747 117),Z7759,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3805,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u92 Z1328 92),Z5586,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2176,Z6727,Z2176,Z2176⟩,(R u57 Z2922 57)⟩,⟨⟨Z732,(R (R Z4286 u48 48) u112 112),Z732,Z732⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5850 u48 48) u112 112),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2322,Z7032,Z2322,Z2322⟩,(R u64 Z3069 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34266 ok34266)
